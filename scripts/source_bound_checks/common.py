"""Shared C function extraction and CBMC invocation helpers."""
from __future__ import annotations

import re
import subprocess
from pathlib import Path


def extract_c_function(source: str, signature_regex: str) -> str:
    """Extract a complete C function definition starting at signature_regex."""
    m = re.search(signature_regex, source, re.MULTILINE)
    if not m:
        raise ValueError(f"Could not locate C function matching: {signature_regex}")
    start = m.start()
    brace_start = source.find("{", m.end())
    if brace_start == -1:
        raise ValueError(f"Could not find opening brace for: {signature_regex}")

    depth = 0
    i = brace_start
    n = len(source)
    in_str = False
    in_char = False
    in_line_comment = False
    in_block_comment = False
    esc = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
        elif in_block_comment:
            if ch == "*" and nxt == "/":
                in_block_comment = False
                i += 1
        elif in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        elif in_char:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == "'":
                in_char = False
        else:
            if ch == "/" and nxt == "/":
                in_line_comment = True
                i += 1
            elif ch == "/" and nxt == "*":
                in_block_comment = True
                i += 1
            elif ch == '"':
                in_str = True
            elif ch == "'":
                in_char = True
            elif ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    return source[start : i + 1]
        i += 1

    raise ValueError(f"Unbalanced braces while extracting: {signature_regex}")


def run_cbmc(cbmc_bin: str, c_code: str, extra_flags: list[str], tmp_dir: Path, name: str) -> subprocess.CompletedProcess:
    c_path = tmp_dir / f"{name}.c"
    c_path.write_text(c_code, encoding="utf-8")
    cmd = [cbmc_bin] + extra_flags + [str(c_path)]
    return subprocess.run(cmd, capture_output=True, text=True)
