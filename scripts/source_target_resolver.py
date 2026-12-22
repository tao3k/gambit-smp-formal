#!/usr/bin/env python3
"""Portable 4-tier source target resolver shared across CBMC, C replay, and audits.

Matches `LeanPoo.Verification.SourceTarget` 1:1 with ZERO committed local paths:
  1. Explicit CLI override (`--source-root [name=]<dir>`)
  2. Target-declared environment variable (`sourceTargets[name].envVar`, e.g. GAMBIT_SOURCE_ROOT)
  3. User-chosen temporary/ignored JSON binding file (`--source-binding-file <tmp.json>`
     or `LEANPOO_SOURCE_BINDING_FILE`)
  4. Zero-config portable auto-discovery (workspace root, sibling `../<name>`,
     or `git worktree list --porcelain` entry matching `branch` + `markerFiles`)

Fail-closed validation checks directory existence, all `markerFiles`, and Git
branch parity (honoring `GITHUB_HEAD_REF` on detached CI checkouts unless
`--allow-branch-mismatch` is passed).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

FORMAL_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_MANIFEST = FORMAL_ROOT / "modern-design" / "code-bound-contracts" / "suite" / "manifest.json"
FORBIDDEN_LOCAL_KEYS = {"defaultRoot", "localPath", "localRoot", "worktreePath", "absolutePath"}
LOCAL_INCLUDE_RE = re.compile(r'^\s*#\s*include\s*"((?:lib|include)/[^"]+)"', re.MULTILINE)


@dataclass(frozen=True)
class ResolvedSourceTarget:
    name: str
    root_path: Path
    origin: str
    expected_branch: str
    actual_branch: str
    head_sha: str


def _run_git(cwd: Path, args: List[str]) -> Optional[str]:
    try:
        proc = subprocess.run(
            ["git", "-C", str(cwd)] + args,
            capture_output=True,
            text=True,
            timeout=10,
        )
        if proc.returncode == 0:
            return proc.stdout.strip()
    except (OSError, subprocess.SubprocessError):
        pass
    return None


def _parse_worktree_porcelain(output: str) -> List[Tuple[str, str]]:
    out: List[Tuple[str, str]] = []
    cur_path: Optional[str] = None
    cur_branch = ""
    for raw in output.splitlines():
        line = raw.strip()
        if not line:
            if cur_path is not None:
                out.append((cur_path, cur_branch))
                cur_path = None
                cur_branch = ""
        elif line.startswith("worktree "):
            if cur_path is not None:
                out.append((cur_path, cur_branch))
            cur_path = line[len("worktree ") :].strip()
            cur_branch = ""
        elif line.startswith("branch refs/heads/"):
            cur_branch = line[len("branch refs/heads/") :].strip()
        elif line.startswith("branch "):
            cur_branch = line[len("branch ") :].strip()
    if cur_path is not None:
        out.append((cur_path, cur_branch))
    return out


def _has_all_markers(directory: Path, markers: List[str]) -> bool:
    return directory.is_dir() and all((directory / m).exists() for m in markers)


def _missing_markers(directory: Path, markers: List[str]) -> List[str]:
    return [m for m in markers if not (directory / m).exists()]


def _parse_binding_file(path: Path) -> Dict[str, str]:
    if not path.is_file():
        raise RuntimeError(f"source-binding-file not found: '{path}'")
    data = json.loads(path.read_text(encoding="utf-8"))
    obj = data.get("sourceRoots", data)
    if not isinstance(obj, dict):
        raise RuntimeError("source-binding-file: root (or 'sourceRoots') must be a JSON object")
    out: Dict[str, str] = {}
    for k, v in obj.items():
        if not isinstance(v, str) or not v.strip():
            raise RuntimeError(f"source-binding-file: entry '{k}' must be a non-empty string path")
        out[k.strip()] = v.strip()
    return out


def _parse_cli_roots(raw_args: List[str]) -> Tuple[Dict[str, str], Optional[str]]:
    named: Dict[str, str] = {}
    default_root: Optional[str] = None
    for item in raw_args:
        if "=" in item:
            k, v = item.split("=", 1)
            if k.strip() and v.strip():
                named[k.strip()] = v.strip()
        elif item.strip():
            default_root = item.strip()
    return named, default_root


def _find_matching_worktree(git_repo: Path, branch: str, markers: List[str]) -> Optional[Path]:
    porcelain = _run_git(git_repo, ["worktree", "list", "--porcelain"])
    if not porcelain:
        return None
    wts = _parse_worktree_porcelain(porcelain)
    for wt_path, wt_branch in wts:
        if branch and wt_branch == branch and _has_all_markers(Path(wt_path), markers):
            return Path(wt_path).resolve()
    if not branch and markers:
        for wt_path, _ in wts:
            if _has_all_markers(Path(wt_path), markers):
                return Path(wt_path).resolve()
    return None


def _discover_submodules(git_repo: Path) -> List[Path]:
    if not (git_repo / ".gitmodules").is_file():
        return []
    out = _run_git(git_repo, ["config", "--file", ".gitmodules", "--get-regexp", r"^submodule\..*\.path$"])
    if not out:
        return []
    res: List[Path] = []
    for raw in out.splitlines():
        parts = raw.strip().split(None, 1)
        if len(parts) == 2 and parts[1].strip():
            res.append(git_repo / parts[1].strip())
    return res


def _auto_discover(search_roots: List[Path], name: str, branch: str, markers: List[str]) -> Optional[Path]:
    # 1. Direct or sibling checkouts across search roots
    for base in search_roots:
        for cand in [base, base.parent / name]:
            if markers and _has_all_markers(cand, markers):
                actual = _run_git(cand, ["rev-parse", "--abbrev-ref", "HEAD"])
                if not branch or actual == branch:
                    return cand.resolve()
    # 2. Standard `git worktree list --porcelain` + `.gitmodules` submodule worktree discovery
    for base in search_roots:
        wt = _find_matching_worktree(base, branch, markers)
        if wt is not None:
            return wt
        for sub in _discover_submodules(base):
            if not sub.exists():
                continue
            if markers and _has_all_markers(sub, markers):
                actual = _run_git(sub, ["rev-parse", "--abbrev-ref", "HEAD"])
                if not branch or actual == branch:
                    return sub.resolve()
            wt_sub = _find_matching_worktree(sub, branch, markers)
            if wt_sub is not None:
                return wt_sub
    return None


def resolve_source_target(
    manifest_path: Path = DEFAULT_MANIFEST,
    target_name: Optional[str] = None,
    cli_source_roots: Optional[List[str]] = None,
    binding_file: Optional[str] = None,
    allow_branch_mismatch: bool = False,
) -> ResolvedSourceTarget:
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    source_targets = data.get("sourceTargets", {})
    if not isinstance(source_targets, dict) or not source_targets:
        raise RuntimeError(f"Manifest '{manifest_path}' declares no 'sourceTargets'")
    chosen = target_name or data.get("premiseTarget") or next(iter(source_targets.keys()))
    if chosen not in source_targets:
        raise RuntimeError(f"Unknown source target '{chosen}' in '{manifest_path}'")
    spec = source_targets[chosen]
    if not isinstance(spec, dict):
        raise RuntimeError(f"sourceTargets.{chosen} must be a JSON object")
    for fk in FORBIDDEN_LOCAL_KEYS:
        if fk in spec:
            raise RuntimeError(f"sourceTargets.{chosen}: forbidden local-path field '{fk}'")

    branch = str(spec.get("branch", "")).strip()
    env_var = str(spec.get("envVar", "")).strip()
    markers = [str(m).strip() for m in spec.get("markerFiles", []) if str(m).strip()]

    named_cli, default_cli = _parse_cli_roots(cli_source_roots or [])
    cli_val = named_cli.get(chosen) or default_cli
    env_val = os.environ.get(env_var, "").strip() if env_var else ""
    bf_path_str = (binding_file or os.environ.get("LEANPOO_SOURCE_BINDING_FILE", "")).strip()
    file_val = ""
    if bf_path_str:
        bf_path = Path(bf_path_str)
        if not bf_path.is_absolute():
            bf_path = (Path.cwd() / bf_path).resolve()
        file_val = _parse_binding_file(bf_path).get(chosen, "")

    origin = ""
    chosen_path: Optional[Path] = None
    if cli_val:
        origin = "cli"
        chosen_path = Path(cli_val).expanduser()
    elif env_val:
        origin = "env"
        chosen_path = Path(env_val).expanduser()
    elif file_val:
        origin = "binding-file"
        chosen_path = Path(file_val).expanduser()
    else:
        search_roots = [FORMAL_ROOT, FORMAL_ROOT.parent, FORMAL_ROOT.parent.parent, Path.cwd()]
        auto = _auto_discover(search_roots, chosen, branch, markers)
        if auto is not None:
            origin = "auto-discovered"
            chosen_path = auto

    if chosen_path is None:
        env_hint = f", set {env_var}=<dir>" if env_var else ""
        branch_hint = f" (branch '{branch}')" if branch else ""
        raise RuntimeError(
            f"Unable to resolve source target '{chosen}'{branch_hint}. "
            f"Pass --source-root {chosen}=<dir>{env_hint}, or pass --source-binding-file <tmp.json>."
        )

    if not chosen_path.is_absolute():
        chosen_path = (Path.cwd() / chosen_path).resolve()
    else:
        chosen_path = chosen_path.resolve()

    if not chosen_path.is_dir():
        raise RuntimeError(f"Resolved source target '{chosen}' ({origin}) does not exist: '{chosen_path}'")

    missing = _missing_markers(chosen_path, markers)
    if missing:
        raise RuntimeError(
            f"Source target '{chosen}' at '{chosen_path}' is missing marker file(s): {', '.join(missing)}"
        )

    actual_branch = _run_git(chosen_path, ["rev-parse", "--abbrev-ref", "HEAD"]) or ""
    if actual_branch == "HEAD":
        gh_ref = os.environ.get("GITHUB_HEAD_REF", "").strip()
        if gh_ref:
            actual_branch = gh_ref
    head_sha = _run_git(chosen_path, ["rev-parse", "HEAD"]) or ""

    if branch and not allow_branch_mismatch and actual_branch != branch:
        raise RuntimeError(
            f"Source target '{chosen}' at '{chosen_path}' is on branch '{actual_branch}', "
            f"expected '{branch}' (pass --allow-branch-mismatch to override)"
        )

    return ResolvedSourceTarget(
        name=chosen,
        root_path=chosen_path,
        origin=origin,
        expected_branch=branch,
        actual_branch=actual_branch,
        head_sha=head_sha,
    )


def included_production_files_digest(cfile: Path, source_root: Path) -> str:
    """Hash all directly `#include "lib/..."` / `"include/..."` production files for cache safety."""
    txt = cfile.read_text(encoding="utf-8", errors="ignore")
    rels = sorted(set(LOCAL_INCLUDE_RE.findall(txt)))
    if not rels:
        return ""
    h = hashlib.sha256()
    for rel in rels:
        fp = source_root / rel
        h.update(rel.encode("utf-8"))
        h.update(b"\0")
        if fp.is_file():
            h.update(fp.read_bytes())
        else:
            h.update(b"MISSING")
        h.update(b"\0")
    return h.hexdigest()[:32]


def main() -> int:
    parser = argparse.ArgumentParser(description="Resolve portable source target from manifest.json")
    parser.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    parser.add_argument("--target", type=str, default=None)
    parser.add_argument("--source-root", action="append", default=[])
    parser.add_argument("--source-binding-file", type=str, default=None)
    parser.add_argument("--allow-branch-mismatch", action="store_true")
    parser.add_argument("--print-root", action="store_true", help="Print only canonical root path")
    args = parser.parse_args()
    try:
        res = resolve_source_target(
            manifest_path=args.manifest,
            target_name=args.target,
            cli_source_roots=args.source_root,
            binding_file=args.source_binding_file,
            allow_branch_mismatch=args.allow_branch_mismatch,
        )
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    if args.print_root:
        print(str(res.root_path))
    else:
        print(
            json.dumps(
                {
                    "name": res.name,
                    "rootPath": str(res.root_path),
                    "origin": res.origin,
                    "expectedBranch": res.expected_branch,
                    "actualBranch": res.actual_branch,
                    "headSha": res.head_sha,
                },
                indent=2,
            )
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
