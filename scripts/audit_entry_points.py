#!/usr/bin/env python3
"""Code-to-Model Entry-Point Completeness Auditor.

Verifies bidirectional traceability between Gambit runtime/compiler source code
and formal specifications in this repository:
  1. Manifest-to-Formal integrity: every referenced formal artifact and symbol
     (Lean theorem, Quint invariant/action, CBMC harness) exists in the repo.
  2. Source-to-Model completeness (when --gambit-src is supplied): every C, H,
     Scheme, and compiler primitive expander site touching a modeled shared
     concurrency variable or macro is explicitly accounted for in expected_sites.
     Any unmodeled reader, writer, secondary helper, compiler expander, or
     preprocessor fallback fails the gate.
  3. Red-team self-test (--self-test): injects 4 synthetic unmodeled bypasses
     (C helper, Scheme reader, compiler expander, preprocessor fallback) and
     verifies the auditor catches all 4.
"""

from __future__ import annotations

import argparse
import glob
import json
import os
import re
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Set, Tuple


C_DEFINE_RE = re.compile(r"^\s*#\s*define\s+([A-Za-z_][A-Za-z0-9_]*)")
C_EXP_FUNC_RE = re.compile(r"^\s*___EXP_FUNC\s*\([^,]+,\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)")
C_FUNC_HEAD_RE = re.compile(
    r"^(?:___HIDDEN\s+|___LOCAL\s+|static\s+|extern\s+|inline\s+)*"
    r"(?:const\s+|volatile\s+|struct\s+[A-Za-z_][A-Za-z0-9_]*\s+|unsigned\s+|signed\s+)*"
    r"[A-Za-z_][A-Za-z0-9_*\s]*?\b([A-Za-z_][A-Za-z0-9_]*)\s*(?:\(|$)"
)
C_KEYWORDS = {
    "if", "else", "for", "while", "switch", "return", "do", "case", "default",
    "sizeof", "typedef", "struct", "union", "enum", "goto", "break", "continue",
}

SCM_TOP_FORM_RE = re.compile(
    r"^\(\s*(?:define-prim|define-procedure|define-macro|define-type|define|"
    r"def-spec|prim-info-table|define-prim-cproc)\s+\(?([^\s()'\"]+)"
)
SCM_PRIM_RULE_RE = re.compile(r'^\s*"([#A-Za-z0-9_!?\-+*/<>=:]+)"\s*$')


def _strip_c_comments(line: str, in_block: bool) -> Tuple[str, bool]:
    out: List[str] = []
    i = 0
    n = len(line)
    while i < n:
        if in_block:
            end = line.find("*/", i)
            if end == -1:
                return "".join(out), True
            i = end + 2
            in_block = False
        else:
            if line.startswith("//", i):
                break
            if line.startswith("/*", i):
                in_block = True
                i += 2
            else:
                out.append(line[i])
                i += 1
    return "".join(out), in_block


def _extract_c_func_name(joined: str) -> str:
    """Extract function name from ANSI C, K&R C, or Gambit ___P/___EXP_FUNC header."""
    m_exp = C_EXP_FUNC_RE.search(joined)
    if m_exp:
        return m_exp.group(1)
    # Strip Gambit K&R parameter macro ___P((...), (...)) ... before '{'
    head = joined.split("{", 1)[0]
    p_idx = head.find("___P")
    if p_idx != -1:
        head = head[:p_idx]
    elif "(" in head:
        head = head.split("(", 1)[0]
    tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", head)
    for tok in reversed(tokens):
        if tok not in C_KEYWORDS and not tok.startswith("___PVOID"):
            return tok
    return "<file-scope>"


def _extract_c_scopes(lines: List[str]) -> List[str]:
    """Return enclosing C function or #define scope for each 0-based line."""
    scopes: List[str] = []
    current_func = "<file-scope>"
    brace_depth = 0
    pending_sig: List[str] = []
    in_block = False
    in_macro = False
    macro_name = ""

    for raw in lines:
        cleaned, in_block = _strip_c_comments(raw, in_block)
        stripped = cleaned.strip()

        if in_macro:
            scopes.append(f"macro:{macro_name}")
            if not stripped.endswith("\\"):
                in_macro = False
                macro_name = ""
            continue

        m_def = C_DEFINE_RE.match(cleaned)
        if m_def:
            macro_name = m_def.group(1)
            scopes.append(f"macro:{macro_name}")
            if stripped.endswith("\\"):
                in_macro = True
            continue

        if brace_depth == 0:
            if stripped.startswith("#"):
                scopes.append("<preprocessor>")
                continue

            if stripped:
                # In Gambit K&R style, parameter declarations inside ___P end with ';',
                # e.g. '___SCMOBJ ht;' right before '{', so keep accumulating until '{'
                # unless it's a standalone extern/typedef/struct declaration.
                if stripped.startswith(("extern ", "typedef ")) and stripped.endswith(";"):
                    pending_sig = []
                elif stripped.endswith(";") and not pending_sig:
                    pending_sig = []
                else:
                    pending_sig.append(cleaned)
                    if stripped.endswith(";") and "___P" not in " ".join(pending_sig):
                        # Standalone prototype or global variable
                        if len(pending_sig) == 1 or "(" in pending_sig[-1]:
                            pending_sig = []

            if "{" in cleaned:
                joined = " ".join(s.strip() for s in pending_sig)
                current_func = _extract_c_func_name(joined)
                pending_sig = []

        brace_depth += cleaned.count("{") - cleaned.count("}")
        if brace_depth < 0:
            brace_depth = 0
        scopes.append(current_func if (brace_depth > 0 or "{" in cleaned or "}" in cleaned) else "<file-scope>")
        if brace_depth == 0:
            current_func = "<file-scope>"

    return scopes


def _extract_scm_scopes(lines: List[str]) -> List[str]:
    """Return enclosing Scheme form scope for each 0-based line."""
    scopes: List[str] = []
    form_stack: List[Tuple[int, str]] = []
    paren_depth = 0
    in_c_code = False

    for raw in lines:
        stripped = raw.strip()
        if "#<<end-of-code" in raw or "#<<c-code-end" in raw:
            in_c_code = True
        elif in_c_code and stripped in ("end-of-code", "c-code-end"):
            in_c_code = False

        if not in_c_code:
            m_def = re.match(
                r"^\s*\(\s*(?:define-prim|define-procedure|define-macro|define-type|define|"
                r"def-spec|define-prim-cproc)\s+\(?([^\s()'\"]+)",
                raw,
            )
            if m_def and paren_depth <= 3:
                form_stack.append((paren_depth, m_def.group(1)))
            elif paren_depth == 0 and stripped.startswith("("):
                head = re.match(r"^\(\s*([^\s()'\"]+)", stripped)
                if head:
                    form_stack.append((0, head.group(1)))

            current_form = form_stack[-1][1] if form_stack else "<top-level>"

            # Update paren depth ignoring ; comments and string literals
            in_str = False
            esc = False
            for ch in raw:
                if esc:
                    esc = False
                    continue
                if ch == "\\" and in_str:
                    esc = True
                    continue
                if ch == '"':
                    in_str = not in_str
                    continue
                if not in_str:
                    if ch == ";":
                        break
                    if ch == "(":
                        paren_depth += 1
                    elif ch == ")":
                        paren_depth = max(0, paren_depth - 1)
                        while form_stack and paren_depth <= form_stack[-1][0]:
                            form_stack.pop()
            scopes.append(current_form)
        else:
            scopes.append(form_stack[-1][1] if form_stack else "<top-level>")

    return scopes


def _extract_scopes(path: Path, lines: List[str]) -> List[str]:
    if path.suffix == ".scm":
        return _extract_scm_scopes(lines)
    return _extract_c_scopes(lines)


def _strip_scm_comment(line: str) -> str:
    in_str = False
    esc = False
    for idx, ch in enumerate(line):
        if esc:
            esc = False
            continue
        if ch == "\\" and in_str:
            esc = True
            continue
        if ch == '"':
            in_str = not in_str
            continue
        if not in_str and ch == ";":
            return line[:idx]
    return line


def validate_manifest_to_formal(formal_root: Path, manifest: dict) -> List[str]:
    errors: List[str] = []
    required_dimensions = {
        "multi_hop_or_scale",
        "non_local_or_error_flow",
        "external_observers",
        "liveness_or_bounded_progress",
        "platform_macro_or_startup",
    }

    for entry in manifest.get("domains", []):
        domain = entry["domain"]
        artifacts = entry.get("formal_artifacts", [])
        if not artifacts:
            errors.append(f"[{domain}] no formal_artifacts declared")
            continue

        artifact_texts: List[str] = []
        for rel in artifacts:
            full = formal_root / rel
            if not full.is_file():
                errors.append(f"[{domain}] missing formal artifact: {rel}")
            else:
                artifact_texts.append(full.read_text(encoding="utf-8", errors="replace"))
        combined = "\n".join(artifact_texts)

        for site in entry.get("expected_sites", []):
            for sym in site.get("modeled_in", []):
                if sym not in combined:
                    errors.append(
                        f"[{domain}] modeled_in symbol '{sym}' (for {site['file']}::{site['scope']}) "
                        f"not found in formal_artifacts {artifacts}"
                    )

        dims = entry.get("dimensions", {})
        missing_dims = required_dimensions - set(dims.keys())
        if missing_dims:
            errors.append(f"[{domain}] missing adversarial dimensions: {sorted(missing_dims)}")
        for dim_name, dim_desc in dims.items():
            if not isinstance(dim_desc, str) or len(dim_desc.strip()) < 8:
                errors.append(f"[{domain}] adversarial dimension '{dim_name}' has empty/trivial rationale")

    return errors


def scan_source_completeness(gambit_src: Path, manifest: dict, dump_discovered: bool = False) -> List[str]:
    errors: List[str] = []

    for entry in manifest.get("domains", []):
        domain = entry["domain"]
        patterns = [re.compile(p) for p in entry["symbol_patterns"]]
        expected_map: Dict[Tuple[str, str], dict] = {
            (s["file"], s["scope"]): s for s in entry.get("expected_sites", [])
        }
        discovered: Set[Tuple[str, str]] = set()
        site_examples: Dict[Tuple[str, str], Tuple[int, str]] = {}

        matched_files: List[Path] = []
        for pattern in entry["scan_files"]:
            for hit in sorted(glob.glob(str(gambit_src / pattern), recursive=True)):
                p = Path(hit)
                if p.is_file():
                    matched_files.append(p)

        if not matched_files:
            errors.append(f"[{domain}] scan_files matched 0 files under {gambit_src}")
            continue

        for path in matched_files:
            rel = path.relative_to(gambit_src).as_posix()
            lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
            scopes = _extract_scopes(path, lines)
            in_block = False
            in_scm_c_code = False

            for idx, raw in enumerate(lines):
                if path.suffix == ".scm":
                    if "#<<end-of-code" in raw or "#<<c-code-end" in raw:
                        in_scm_c_code = True
                    elif in_scm_c_code and raw.strip() in ("end-of-code", "c-code-end"):
                        in_scm_c_code = False
                    if in_scm_c_code:
                        code_line, in_block = _strip_c_comments(raw, in_block)
                    else:
                        code_line = _strip_scm_comment(raw)
                else:
                    code_line, in_block = _strip_c_comments(raw, in_block)

                if any(pat.search(code_line) for pat in patterns):
                    key = (rel, scopes[idx])
                    discovered.add(key)
                    if key not in site_examples:
                        site_examples[key] = (idx + 1, raw.strip()[:100])

        if dump_discovered:
            print(f"DOMAIN {domain}:")
            for rel, scope in sorted(discovered):
                ln, snippet = site_examples[(rel, scope)]
                print(f"  {rel} :: {scope}  (L{ln}: {snippet})")

        unmodeled = sorted(discovered - set(expected_map.keys()))
        stale = sorted(set(expected_map.keys()) - discovered)

        for rel, scope in unmodeled:
            ln, snippet = site_examples[(rel, scope)]
            errors.append(
                f"[{domain}] UNMODELED ENTRY-POINT: {rel}::{scope} (L{ln}: {snippet})"
            )
        for rel, scope in stale:
            errors.append(
                f"[{domain}] STALE MANIFEST SITE (not found in source): {rel}::{scope}"
            )

    return errors


def run_self_test() -> int:
    """Red-team self-test: prove auditor catches all 4 bypass classes."""
    with tempfile.TemporaryDirectory(prefix="entry_audit_selftest_") as tmp:
        root = Path(tmp)
        formal_root = root / "formal"
        src_root = root / "gambit"
        (formal_root / "specs").mkdir(parents=True)
        (src_root / "lib").mkdir(parents=True)
        (src_root / "gsc").mkdir(parents=True)

        (formal_root / "specs" / "mock.qnt").write_text(
            "val inv_gcht = true\nval inv_sym = true\nval inv_vinc = true\nval inv_rc = true\n",
            encoding="utf-8",
        )
        (src_root / "lib" / "mem.c").write_text(
            "void gcht_rehash(void) {\n  int x = ___GCHASHTABLE_FLAGS;\n}\n",
            encoding="utf-8",
        )
        (src_root / "lib" / "_kernel.scm").write_text(
            "(define-prim (##symkey-snapshot)\n  (___symkey_table_snapshot))\n",
            encoding="utf-8",
        )
        (src_root / "gsc" / "_prims.scm").write_text(
            '(define (expand-vinc)\n  "vector-inc!")\n',
            encoding="utf-8",
        )
        (src_root / "lib" / "os_io.h").write_text(
            "#define ___device_add_ref(d) ((d)->refcount++)\n",
            encoding="utf-8",
        )

        manifest = {
            "domains": [
                {
                    "domain": "gcht",
                    "formal_artifacts": ["specs/mock.qnt"],
                    "scan_files": ["lib/mem.c"],
                    "symbol_patterns": [r"___GCHASHTABLE_FLAGS"],
                    "expected_sites": [
                        {"file": "lib/mem.c", "scope": "gcht_rehash", "role": "writer", "modeled_in": ["inv_gcht"]}
                    ],
                    "dimensions": {
                        "multi_hop_or_scale": "modeled across concurrent cursors",
                        "non_local_or_error_flow": "modeled across retry paths",
                        "external_observers": "modeled with concurrent lookup",
                        "liveness_or_bounded_progress": "modeled via bounded pin release",
                        "platform_macro_or_startup": "modeled across SMP atomic CAS",
                    },
                },
                {
                    "domain": "symkey",
                    "formal_artifacts": ["specs/mock.qnt"],
                    "scan_files": ["lib/_kernel.scm"],
                    "symbol_patterns": [r"___SYMKEY_NEXT_FIELD|___symkey_table_snapshot"],
                    "expected_sites": [
                        {"file": "lib/_kernel.scm", "scope": "##symkey-snapshot", "role": "reader", "modeled_in": ["inv_sym"]}
                    ],
                    "dimensions": {
                        "multi_hop_or_scale": "modeled across bucket chains",
                        "non_local_or_error_flow": "modeled across heap overflow retry",
                        "external_observers": "modeled with concurrent interning",
                        "liveness_or_bounded_progress": "modeled via geometric headroom",
                        "platform_macro_or_startup": "modeled across SMP global lock",
                    },
                },
                {
                    "domain": "vector_inc",
                    "formal_artifacts": ["specs/mock.qnt"],
                    "scan_files": ["gsc/_prims.scm"],
                    "symbol_patterns": [r"vector-inc!|___VECTORINC"],
                    "expected_sites": [
                        {"file": "gsc/_prims.scm", "scope": "expand-vinc", "role": "compiler_expander", "modeled_in": ["inv_vinc"]}
                    ],
                    "dimensions": {
                        "multi_hop_or_scale": "modeled across concurrent CAS retries",
                        "non_local_or_error_flow": "modeled across type exception",
                        "external_observers": "modeled with concurrent non-fixnum flipper",
                        "liveness_or_bounded_progress": "modeled via lock-free retry",
                        "platform_macro_or_startup": "modeled across safe and unsafe modes",
                    },
                },
                {
                    "domain": "device_refcount",
                    "formal_artifacts": ["specs/mock.qnt"],
                    "scan_files": ["lib/os_io.h"],
                    "symbol_patterns": [r"->refcount"],
                    "expected_sites": [
                        {"file": "lib/os_io.h", "scope": "macro:___device_add_ref", "role": "writer", "modeled_in": ["inv_rc"]}
                    ],
                    "dimensions": {
                        "multi_hop_or_scale": "modeled across multi-device borrows",
                        "non_local_or_error_flow": "modeled across close during select",
                        "external_observers": "modeled with concurrent release",
                        "liveness_or_bounded_progress": "modeled via refcount drop to zero",
                        "platform_macro_or_startup": "modeled across portable atomic macro",
                    },
                },
            ]
        }

        base_errs = validate_manifest_to_formal(formal_root, manifest) + scan_source_completeness(src_root, manifest)
        if base_errs:
            print("FAIL: self-test clean baseline failed:", base_errs, file=sys.stderr)
            return 1

        mutants = [
            ("c_secondary_helper_bypass", src_root / "lib" / "mem.c", "\nvoid gcht_rehash_bypass(void) {\n  int y = ___GCHASHTABLE_FLAGS;\n}\n"),
            ("scm_reader_bypass", src_root / "lib" / "_kernel.scm", "\n(define-prim (##symkey-bypass)\n  (___SYMKEY_NEXT_FIELD x))\n"),
            ("compiler_expander_bypass", src_root / "gsc" / "_prims.scm", "\n(define (unsafe-bypass)\n  ___VECTORINC)\n"),
            ("macro_fallback_bypass", src_root / "lib" / "os_io.h", "\n#define ___device_fallback(d) ((d)->refcount--)\n"),
        ]

        for name, target_file, injection in mutants:
            orig = target_file.read_text(encoding="utf-8")
            try:
                target_file.write_text(orig + injection, encoding="utf-8")
                errs = scan_source_completeness(src_root, manifest)
                if not any("UNMODELED ENTRY-POINT" in e for e in errs):
                    print(f"FAIL: self-test mutant '{name}' escaped!", file=sys.stderr)
                    return 1
                print(f"PASS [NEG-CAUGHT]: entry-point auditor caught {name}")
            finally:
                target_file.write_text(orig, encoding="utf-8")

    print("PASS [POS]: entry-point auditor self-test (baseline + 4/4 bypass mutants caught)")
    return 0


def load_manifest(path: Path) -> Dict:
    """Load a single manifest JSON file or compose all modular manifests under a directory.

    Supported layouts when `path` is a directory:
      - `<dir>/*.json` (e.g. `official-gambit/manifests/<domain>.json`)
      - `<dir>/*/manifest.json` (e.g. `modern-design/<domain-folder>/manifest.json`)
    Each file may contain either a single domain object `{"domain": ...}` or `{"domains": [...]}`.
    """
    if path.is_file():
        files = [path]
    elif path.is_dir():
        direct = sorted(p for p in path.glob("*.json") if p.is_file() and not p.name.startswith("_"))
        nested = sorted(p for p in path.glob("*/manifest.json") if p.is_file())
        files = direct + nested
        if not files:
            raise ValueError(f"No manifest JSON files found under directory: {path}")
    else:
        raise FileNotFoundError(f"Manifest path does not exist: {path}")

    composed: List[Dict] = []
    seen_domains: Set[str] = set()
    for f in files:
        data = json.loads(f.read_text(encoding="utf-8"))
        entries = data["domains"] if "domains" in data else [data]
        for entry in entries:
            dom = entry.get("domain")
            if not dom:
                raise ValueError(f"Manifest entry missing 'domain' key in {f}")
            if dom in seen_domains:
                raise ValueError(f"Duplicate manifest domain '{dom}' in {f}")
            seen_domains.add(dom)
            composed.append(entry)
    return {"domains": composed}


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit code-to-model entry-point completeness.")
    parser.add_argument("--formal-root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--manifest", type=Path, help="Path to manifest JSON file or directory of modular manifests")
    parser.add_argument("--gambit-src", type=Path, help="Path to Gambit source tree to audit")
    parser.add_argument("--dump-discovered", action="store_true", help="Print all discovered sites")
    parser.add_argument("--self-test", action="store_true", help="Run red-team bypass self-test")
    args = parser.parse_args()

    if args.self_test:
        rc = run_self_test()
        if rc != 0 or not args.manifest:
            return rc

    if not args.manifest:
        parser.error("--manifest is required unless running only --self-test")

    manifest = load_manifest(args.manifest)
    errors = validate_manifest_to_formal(args.formal_root, manifest)
    if args.gambit_src:
        errors.extend(scan_source_completeness(args.gambit_src, manifest, dump_discovered=args.dump_discovered))

    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        print(f"FAIL: {len(errors)} entry-point coverage violation(s).", file=sys.stderr)
        return 1

    scope = f"manifest + source ({args.gambit_src})" if args.gambit_src else "manifest-to-formal integrity"
    print(f"PASS [POS]: entry-point coverage gate succeeded ({scope}, {len(manifest.get('domains', []))} domains).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
