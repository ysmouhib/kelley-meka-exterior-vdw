#!/usr/bin/env python3
"""Fast AST, manifest LF/SHA-256, and 1-byte tamper-rejection tests for kelley-meka-exterior-vdw."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_kelley_meka_exterior_vdw_2026 as verifier


class TestKelleyMekaVerifier(unittest.TestCase):
    def test_ast_and_lean_static_hygiene(self) -> None:
        verifier.audit_own_ast()
        verifier.verify_tier5_lean_hygiene()

    def test_manifest_and_1byte_tamper_rejection(self) -> None:
        cnt = verifier.verify_tier0_manifest()
        self.assertGreaterEqual(cnt, 65)
        manifest = json.loads((ROOT / "manifest.json").read_text(encoding="utf-8"))
        orig = manifest["files"][0]["sha256"]
        manifest["files"][0]["sha256"] = ("0" if orig[0] != "0" else "1") + orig[1:]
        with tempfile.TemporaryDirectory() as td:
            bad_mp = Path(td) / "manifest.json"
            bad_mp.write_bytes((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))
            with self.assertRaises(AssertionError):
                verifier.verify_tier0_manifest(bad_mp)

    def test_live_tamper_rejection_suite_and_drup_1lit_tamper(self) -> None:
        master = json.loads(
            (ROOT / "CERT_KELLEY_MEKA_EXTERIOR_VDW_2026.json").read_text(encoding="utf-8"),
            parse_float=verifier.reject_json_float,
        )
        verifier.verify_tier5_tamper_rejection(master)
        nv, cls = verifier.parse_dimacs_cnf(ROOT / "W_a2_3b2_2_3_eq_7.cnf")
        drup = (ROOT / "W_a2_3b2_2_3_eq_7.drup").read_text(encoding="utf-8").splitlines()
        self.assertTrue(verifier.verify_drup_2wl(nv, cls, drup))
        # Flip first added literal on first non-deletion non-empty clause line
        idx = next(i for i, ln in enumerate(drup) if ln.strip() and not ln.strip().startswith("d") and ln.strip() != "0")
        toks = drup[idx].split()
        toks[0] = str(-int(toks[0]))
        bad_drup = drup[:idx] + [" ".join(toks)] + drup[idx + 1:]
        self.assertFalse(verifier.verify_drup_2wl(nv, cls, bad_drup))


if __name__ == "__main__":
    unittest.main()
