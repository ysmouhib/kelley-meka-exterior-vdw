#!/usr/bin/env python3
"""Exhaustive static and kernel-level Lean 4.35.0 axiom auditor for KelleyMekaExteriorVdw2026."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import shutil
import subprocess

LEAN_DIR = Path(__file__).resolve().parent

FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("@[extern]", re.compile(r"@\[[^\]]*\bextern\b")),
    ("@[csimp]", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("@[implemented_by]", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("axiom", re.compile(r"(?m)^[ \t]*(?:private[ \t]+|protected[ \t]+)?axiom\b")),
]
THM_DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:private|protected|noncomputable)[ \t]+)*(theorem|lemma)[ \t]+([^\s:(]+)"
)


def strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i, n, depth, in_line, in_str = 0, len(text), 0, False, False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.extend((" ", "\n" if nxt == "\n" else " "))
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def audit_static() -> tuple[int, int, int]:
    lean_files = [LEAN_DIR / rel for rel in ['KelleyMekaExteriorVdw2026.lean']]
    allowed_prefixes = ('KelleyMekaExteriorVdw2026',)
    thm_cnt = 0
    total_lines = 0
    for p in lean_files:
        assert p.is_file(), f"Missing Lean file: {p}"
        raw_bytes = p.read_bytes()
        assert b"\r\n" not in raw_bytes, f"CRLF detected in {p.name}"
        raw = raw_bytes.decode("utf-8")
        total_lines += len(raw.splitlines())
        cleaned = strip_lean_comments_and_strings(raw)
        for imp in re.findall(r"(?m)^[ \t]*import[ \t]+([A-Za-z0-9_.']+)", cleaned):
            if not (imp.startswith("Init") or any(imp == m or imp.startswith(m + ".") for m in allowed_prefixes)):
                raise AssertionError(f"Non-Init external import `{imp}` in {p.name}")
        for label, pat in FORBIDDEN:
            m = pat.search(cleaned)
            if m:
                ln = cleaned[: m.start()].count("\n") + 1
                raise AssertionError(f"Forbidden token `{label}` in {p.name}:{ln}")
        thm_cnt += len(THM_DECL_RE.findall(cleaned))
    return len(lean_files), thm_cnt, total_lines


def find_lake() -> str:
    found = shutil.which("lake")
    if found is not None:
        return found
    for bin_name in ("lake", "lake.exe"):
        elan_lake = Path.home() / ".elan" / "bin" / bin_name
        if elan_lake.exists():
            return str(elan_lake)
    raise RuntimeError("`lake` executable not found on PATH or in ~/.elan/bin/lake(.exe).")


def audit_kernel(skip_build: bool) -> dict[str, int]:
    lake_bin = find_lake()
    if not skip_build:
        subprocess.run([lake_bin, 'build'], cwd=LEAN_DIR, check=True)

    metaprog = """import Lean
import KelleyMekaExteriorVdw2026

open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List String := ["KelleyMekaExteriorVdw2026"]
  let mut total := 0
  let mut constructive := 0
  let mut standard := 0
  let mut bad : List String := []
  for (name, cinfo) in env.constants.toList do
    match cinfo with
    | .thmInfo _ =>
      match env.getModuleIdxFor? name with
      | some idx =>
        let modName := (env.header.moduleNames[idx.toNat]!).toString
        if targets.contains modName then
          total := total + 1
          let axs ← collectAxioms name
          if axs.isEmpty then
            constructive := constructive + 1
          else if axs.all (fun a => allowed.contains a) then
            standard := standard + 1
          else
            bad := s!"{modName}.{name}: [{String.intercalate ", " (axs.toList.map toString)}]" :: bad
      | none => pure ()
    | _ => pure ()
  IO.println s!"COLLECT_AXIOMS_SUMMARY total={total} constructive={constructive} standard={standard} bad={bad.length}"
  if !bad.isEmpty then
    throwError s!"Forbidden axioms: {bad}"
"""
    proc = subprocess.run(
        [lake_bin, "env", "lean", "--stdin"],
        input=metaprog,
        text=True,
        capture_output=True,
        cwd=LEAN_DIR,
        check=True,
    )
    out = proc.stdout + "\n" + proc.stderr
    m = re.search(
        r"COLLECT_AXIOMS_SUMMARY\s+total=(\d+)\s+constructive=(\d+)\s+standard=(\d+)\s+bad=(\d+)",
        out,
    )
    if not m:
        raise RuntimeError(f"Missing COLLECT_AXIOMS_SUMMARY in output:\n{out}")
    res = {
        "total": int(m.group(1)),
        "constructive": int(m.group(2)),
        "standard": int(m.group(3)),
        "bad": int(m.group(4)),
    }
    assert res["bad"] == 0 and res["total"] == 1340, (
        f"Expected total=1340, bad=0; got {res}"
    )
    return res


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--static-only", action="store_true")
    ap.add_argument("--skip-build", action="store_true")
    args = ap.parse_args()
    n_mods, n_thms, n_lines = audit_static()
    print(
        f"[OK] Static Lean lint: {n_mods} Init-only module(s) ({n_lines} lines), {n_thms} source theorems "
        f"— ZERO Mathlib/sorry/admit/native_decide/extern/csimp/unsafe/axiom."
    )
    if args.static_only:
        return
    res = audit_kernel(skip_build=args.skip_build)
    print(
        f"[OK] Kernel Lean.collectAxioms: {res['total']} `.thmInfo` decls "
        f"({res['constructive']} `[]`, {res['standard']} standard, 0 forbidden)."
    )


if __name__ == "__main__":
    main()
