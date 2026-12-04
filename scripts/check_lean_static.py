#!/usr/bin/env python3
"""
Comment-stripped static hygiene audit for Pure Lean 4.36.0 (`Init`-only) project.
Verifies:
  1. lake-manifest.json has zero external dependencies ("packages": []).
  2. lean-toolchain pins leanprover/lean4:v4.36.0.
  3. Zero forbidden constructs (sorry, admit, axiom, native_decide, partial, unsafe,
     implemented_by, extern, csimp, trustCompiler, ofReduceBool, Mathlib) outside
     comments and docstrings in all .lean source files.
"""

import glob
import json
import os
import re
import sys


def strip_lean_comments_and_strings(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i] == '"':
            in_str = True
            out.append('""')
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


FORBIDDEN = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bpartial\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
    r"\bcsimp\b",
    r"\btrustCompiler\b",
    r"\bofReduceBool\b",
    r"\bMathlib\b",
    r"\bset_option\s+debug\.",
]


def main():
    lean_dir = sys.argv[1] if len(sys.argv) > 1 else "lean"

    with open(os.path.join(lean_dir, "lean-toolchain"), "r", encoding="utf-8") as f:
        tc = f.read().strip()
    assert tc == "leanprover/lean4:v4.36.0", f"Unexpected toolchain: {tc}"

    with open(os.path.join(lean_dir, "lake-manifest.json"), "r", encoding="utf-8") as f:
        man = json.load(f)
    assert man.get("packages") == [], f"Non-empty packages in lake-manifest.json: {man.get('packages')}"

    files = sorted(glob.glob(os.path.join(lean_dir, "**", "*.lean"), recursive=True))
    files = [p for p in files if "/.lake/" not in p]
    assert len(files) >= 10, f"Too few Lean files found: {len(files)}"

    hits = []
    for path in files:
        with open(path, "r", encoding="utf-8") as f:
            raw = f.read()
        clean = strip_lean_comments_and_strings(raw)
        for pat in FORBIDDEN:
            for m in re.finditer(pat, clean):
                line_no = clean.count("\n", 0, m.start()) + 1
                hits.append(f"{path}:{line_no}: forbidden token `{m.group(0)}`")

    if hits:
        print("FAIL [static Lean audit]:")
        for h in hits:
            print("  " + h)
        sys.exit(1)

    print(f"PASS [static Lean audit]: {len(files)} Lean files scanned, toolchain={tc}, packages=[], 0 forbidden tokens")


if __name__ == "__main__":
    main()
