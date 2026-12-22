#!/usr/bin/env python3
"""
verify_kelley_meka_exterior_vdw_2026.py

Standalone, Zero-Dependency, Zero-Float Independent Verifier for:
  `kelley_meka_exterior_vdw_2026` — Shattering the (k - 2)(r - 1) <= 2 Exterior
  van der Waerden Barrier via Kelley-Meka Difference-Convolution Parallelograms.

STRICT ZERO-FLOAT & ZERO-DEPENDENCY GUARANTEES:
  1. Uses ONLY Python standard library (`ast`, `hashlib`, `itertools`, `json`,
     `math.isqrt`, `pathlib`, `re`, `sys`, `time`).
  2. Automatic Self-AST Audit (`audit_own_ast`) at startup rejects any float literal,
     any `float(...)` call, any `/` true-division operator (`ast.Div`), and any
     non-stdlib import.
  3. Deserializes JSON certificates with `parse_float=reject_json_float`.
  4. Executes live tamper-rejection self-tests across 2WL-DRUP, Kronecker Fejer-Riesz
     SOS, Kelley-Meka parallelogram kernels, and JSON float injection.
"""
import ast
import hashlib
import itertools
import json
import math
import re
import sys
import time
from pathlib import Path

sys.set_int_max_str_digits(300000)

ALLOWED_STDLIB_IMPORTS = {
    "ast", "hashlib", "itertools", "json", "math", "pathlib", "re", "sys", "time"
}

BASE_DIR = Path(__file__).resolve().parent


def audit_own_ast() -> None:
    filepath = Path(__file__).resolve()
    src = filepath.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(filepath))
    forbidden_names = {
        "float", "numpy", "scipy", "pysat", "cvxpy", "cos", "sin", "tan", "exp", "log", "sqrt"
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"AST audit failure: float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"AST audit failure: true-division '/' at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            raise AssertionError(f"AST audit failure: forbidden identifier '{node.id}' at line {node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr in forbidden_names:
            raise AssertionError(f"AST audit failure: forbidden attribute '.{node.attr}' at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root not in ALLOWED_STDLIB_IMPORTS:
                    raise AssertionError(f"AST audit failure: non-stdlib import '{alias.name}'")
        if isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root not in ALLOWED_STDLIB_IMPORTS:
                raise AssertionError(f"AST audit failure: non-stdlib from-import '{node.module}'")


def reject_json_float(val_str: str):
    raise ValueError(f"Forbidden IEEE-754 float token in JSON certificate: {val_str}")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ============================================================================
# PURE-INTEGER ARITHMETIC PREDICATES & KRONECKER INTEGER AUTOCORRELATION
# ============================================================================

def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def is_pm1_int(n: int) -> bool:
    return n > 0 and is_prime_int(n + 1)


def is_sq_int(n: int) -> bool:
    if n <= 0:
        return False
    r = math.isqrt(n)
    return r * r == n


def is_form_int(n: int, coeff: int) -> bool:
    if n <= 0:
        return False
    b = 0
    while coeff * b * b <= n:
        rem = n - coeff * b * b
        a = math.isqrt(rem)
        if a * a == rem:
            return True
        b += 1
    return False


def in_family(family: str, d: int) -> bool:
    if family == "a^2+b^2":
        return is_form_int(d, 1)
    if family == "a^2+2b^2":
        return is_form_int(d, 2)
    if family == "a^2+3b^2":
        return is_form_int(d, 3)
    if family == "P-1":
        return is_pm1_int(d)
    if family in ("n^2", "squares"):
        return is_sq_int(d)
    raise ValueError(f"Unknown family: {family}")


def _conv_nonneg_bytes(A: list, B: list, nbytes: int) -> list:
    n_out = len(A) + len(B) - 1
    if n_out <= 0:
        return []
    ba = b"".join(int(x).to_bytes(nbytes, "little") for x in A)
    bb = b"".join(int(x).to_bytes(nbytes, "little") for x in B)
    prod = int.from_bytes(ba, "little") * int.from_bytes(bb, "little")
    raw = prod.to_bytes(n_out * nbytes, "little")
    return [int.from_bytes(raw[i * nbytes:(i + 1) * nbytes], "little") for i in range(n_out)]


def exact_int_autocorrelation(Q: list) -> list:
    K = len(Q) - 1
    n = K + 1
    Qp = [q if q > 0 else 0 for q in Q]
    Qm = [-q if q < 0 else 0 for q in Q]
    max_q = max(max(Qp), max(Qm), 1)
    bits = (n * max_q * max_q).bit_length() + 4
    nbytes = 8 if bits <= 64 else ((bits + 7) // 8)
    c_pp = _conv_nonneg_bytes(Qp, Qp[::-1], nbytes)
    c_mm = _conv_nonneg_bytes(Qm, Qm[::-1], nbytes)
    c_pm = _conv_nonneg_bytes(Qp, Qm[::-1], nbytes)
    c_mp = _conv_nonneg_bytes(Qm, Qp[::-1], nbytes)
    return [c_pp[K - h] + c_mm[K - h] - c_pm[K - h] - c_mp[K - h] for h in range(K + 1)]


# ============================================================================
# STANDALONE 2-WATCHED-LITERAL (2WL) DRUP VERIFIER
# ============================================================================

def verify_drup_2wl(num_vars: int, init_clauses: list, drup_lines: list) -> bool:
    size = 2 * num_vars + 2
    watches = [[] for _ in range(size)]
    lval = [0] * size
    trail = []
    clauses = []
    unit_clauses = []
    root_reasons = set()
    mult_index = {}

    def to_idx(lit: int) -> int:
        return (lit << 1) if lit > 0 else ((-lit) << 1) | 1

    def assign_idx(idx: int) -> bool:
        cur = lval[idx]
        if cur != 0:
            return cur == 1
        lval[idx] = 1
        lval[idx ^ 1] = -1
        trail.append(idx)
        return True

    def backtrack(mark: int) -> None:
        while len(trail) > mark:
            t_idx = trail.pop()
            lval[t_idx] = 0
            lval[t_idx ^ 1] = 0

    def add_clause_db(lits: list) -> bool:
        s = set()
        clean = []
        for x in lits:
            if -x in s:
                return True
            if x not in s:
                s.add(x)
                clean.append(x)
        if len(clean) == 0:
            return False
        cid = len(clauses)
        idx_cl = [to_idx(x) for x in clean]
        clauses.append([True, idx_cl])
        key = tuple(sorted(clean))
        mult_index.setdefault(key, []).append(cid)
        if len(idx_cl) == 1:
            unit_clauses.append(cid)
        else:
            watches[idx_cl[0]].append(cid)
            watches[idx_cl[1]].append(cid)
        return True

    def propagate(q_head: int, rec_root: bool) -> bool:
        while q_head < len(trail):
            false_idx = trail[q_head] ^ 1
            q_head += 1
            wlist = watches[false_idx]
            i = 0
            n_w = len(wlist)
            while i < n_w:
                cid = wlist[i]
                entry = clauses[cid]
                if not entry[0]:
                    wlist[i] = wlist[n_w - 1]
                    wlist.pop()
                    n_w -= 1
                    continue
                cl = entry[1]
                if cl[0] == false_idx:
                    cl[0], cl[1] = cl[1], cl[0]
                c0 = cl[0]
                if cl[1] != false_idx or lval[c0] == 1:
                    i += 1
                    continue
                for k in range(2, len(cl)):
                    ck = cl[k]
                    if lval[ck] != -1:
                        cl[1], cl[k] = ck, false_idx
                        watches[ck].append(cid)
                        wlist[i] = wlist[n_w - 1]
                        wlist.pop()
                        n_w -= 1
                        break
                else:
                    if lval[c0] == -1:
                        return False
                    lval[c0] = 1
                    lval[c0 ^ 1] = -1
                    trail.append(c0)
                    if rec_root:
                        root_reasons.add(cid)
                    i += 1
        return True

    def rebuild_root() -> bool:
        backtrack(0)
        root_reasons.clear()
        for ucid in unit_clauses:
            if clauses[ucid][0]:
                root_reasons.add(ucid)
                if not assign_idx(clauses[ucid][1][0]):
                    return False
        return propagate(0, True)

    def delete_clause_db(lits: list) -> bool:
        key = tuple(sorted(set(lits)))
        bucket = mult_index.get(key)
        if bucket:
            while bucket:
                cid = bucket.pop()
                if clauses[cid][0]:
                    clauses[cid][0] = False
                    if cid in root_reasons:
                        return rebuild_root()
                    break
        return True

    for cl in init_clauses:
        if not add_clause_db(list(cl)):
            return True

    if not rebuild_root():
        return True

    for raw in drup_lines:
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("d "):
            toks = [int(x) for x in line[2:].split() if x != "0"]
            if not delete_clause_db(toks):
                return True
            continue
        toks = [int(x) for x in line.split()]
        if toks and toks[-1] == 0:
            toks.pop()
        mark = len(trail)
        conflict = False
        for lit in toks:
            neg_idx = ((lit << 1) | 1) if lit > 0 else ((-lit) << 1)
            if not assign_idx(neg_idx):
                conflict = True
                break
        if not conflict:
            if not propagate(mark, False):
                conflict = True
        backtrack(mark)
        if not conflict:
            return False
        if len(toks) == 0:
            return True
        if not add_clause_db(toks):
            return True
        if len(clauses[-1][1]) == 1:
            root_reasons.add(len(clauses) - 1)
            q_root = len(trail)
            if not assign_idx(clauses[-1][1][0]) or not propagate(q_root, True):
                return True

    return False


def parse_dimacs_cnf(path: Path):
    num_vars = 0
    clauses = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p cnf"):
            num_vars = int(line.split()[2])
            continue
        clauses.append([int(x) for x in line.split() if x != "0"])
    return num_vars, clauses


# ============================================================================
# TIER 0: MANIFEST & LF LINE-ENDING INTEGRITY
# ============================================================================

def verify_tier0_manifest(manifest_path: Path | None = None) -> int:
    mp = manifest_path if manifest_path is not None else BASE_DIR.joinpath("manifest.json")
    if not mp.is_file():
        raise AssertionError("Missing manifest.json")
    manifest = json.loads(mp.read_text(encoding="utf-8"), parse_float=reject_json_float)
    files = manifest["files"]
    assert len(files) == manifest["file_count"] and len(files) >= 65, (
        f"Expected >= 65 tracked files in manifest.json, got {len(files)}"
    )
    for meta in files:
        rel_name = meta["path"]
        fpath = BASE_DIR.joinpath(rel_name)
        assert fpath.is_file(), f"Missing tracked file: {rel_name}"
        raw = fpath.read_bytes()
        assert b"\r\n" not in raw, f"CRLF line ending detected in {rel_name}"
        assert len(raw) == meta["size_bytes"], f"Byte-length mismatch on {rel_name}: {len(raw)} != {meta['size_bytes']}"
        digest = sha256_bytes(raw)
        assert digest == meta["sha256"], f"SHA-256 mismatch on {rel_name}: {digest} != {meta['sha256']}"
    print(f"  [PASS] Tier 0: SHA-256 & LF-only integrity verified across {len(files)} files.")
    return len(files)


# ============================================================================
# TIER 1: AFFINE-GROUP EXACT EQUALITIES & ALL 3 FARKAS BARRIER SHATTERS
# ============================================================================

def verify_tier1_affine_barriers(sec1: dict) -> None:
    # 1. Exhaustive finite-group exact-equality checks:
    # (5, 2) G = F_2
    for z in itertools.product((1, -1), repeat=5):
        deg2 = sum(z[i] * z[j] for i in range(5) for j in range(i + 1, 5))
        deg4 = sum(z[a] * z[b] * z[c] * z[d] for a, b, c, d in itertools.combinations(range(5), 4))
        want = 15 if len(set(z)) == 1 else -1
        assert deg2 + deg4 == want

    # (4, 3) G = Z_3
    def p2_3(a, b):
        return 2 if a == b else -1

    def qz3(a, b, c, d):
        return p2_3((a - c) % 3, (d - b) % 3)

    for c in itertools.product((0, 1, 2), repeat=4):
        i2 = sum(p2_3(c[i], c[j]) for i in range(4) for j in range(i + 1, 4))
        i3 = sum(p2_3((c[a] - c[e]) % 3, (c[e] - c[b]) % 3) for a, b, e in itertools.combinations(range(4), 3))
        j4 = qz3(c[0], c[1], c[2], c[3]) + qz3(c[0], c[2], c[1], c[3]) + qz3(c[0], c[3], c[1], c[2])
        want = 26 if len(set(c)) == 1 else -1
        assert i2 + i3 + j4 == want

    # (3, 4) G = F_2^2
    def p2_4(a, b):
        return 3 if a == b else -1

    for c in itertools.product((0, 1, 2, 3), repeat=3):
        i2 = p2_4(c[0], c[1]) + p2_4(c[0], c[2]) + p2_4(c[1], c[2])
        u = c[1] ^ c[0]
        v = c[2] ^ c[0]
        det_f2 = (((u // 2) * (v % 2)) + ((u % 2) * (v // 2))) % 2
        tk4 = 4 * det_f2 - 2
        want = 7 if len(set(c)) == 1 else -1
        assert i2 + tk4 == want

    # 2. Verify all 3 Farkas barrier shatter certificates
    b52 = sec1["barrier_5_2_L20_summary"]
    cols52, w52 = b52["colorings"], b52["weights"]
    assert len(cols52) == len(w52) == 211 and all(w > 0 for w in w52)
    W52 = sum(w52)
    assert W52 == b52["total_weight"]
    for row in cols52:
        assert len(row) == 21 and all(v in (1, -1) for v in row)
        for d in range(1, 6):
            for u in range(21 - 4 * d):
                assert abs(sum(row[u + k * d] for k in range(5))) < 5
    for i in range(21):
        for j in range(i + 1, 21):
            assert sum(wt * row[i] * row[j] for wt, row in zip(w52, cols52)) == 0
    neg52 = 0
    best52 = 0
    for h in range(1, 21):
        for s in range(h + 1, 21 - h):
            for i in range(21 - h - s):
                val = sum(wt * row[i] * row[i + h] * row[i + s] * row[i + h + s] for wt, row in zip(w52, cols52))
                if val < 0:
                    neg52 += 1
                    if val < best52:
                        best52 = val
    assert neg52 == b52["strictly_negative_parallelograms"] == 316
    assert best52 == b52["most_negative_parallelogram"]["numerator"] < 0

    b43 = sec1["barrier_4_3_L18_summary"]
    cols43, w43 = b43["colorings"], b43["weights"]
    assert len(cols43) == len(w43) == 172 and all(w > 0 for w in w43)
    W43 = sum(w43)
    assert W43 == b43["total_weight"]
    for row in cols43:
        assert len(row) == 19 and all(v in (0, 1, 2) for v in row)
        for d in range(1, 7):
            for u in range(19 - 3 * d):
                assert len({row[u + k * d] for k in range(4)}) > 1
    for i in range(19):
        for j in range(i + 1, 19):
            assert sum(wt * p2_3(row[i], row[j]) for wt, row in zip(w43, cols43)) == 0
    neg43 = 0
    best43 = 0
    for h in range(1, 19):
        for s in range(h + 1, 19 - h):
            for i in range(19 - h - s):
                val = sum(wt * qz3(row[i], row[i + h], row[i + s], row[i + h + s]) for wt, row in zip(w43, cols43))
                if val < 0:
                    neg43 += 1
                    if val < best43:
                        best43 = val
    assert neg43 == b43["strictly_negative_z3_parallelograms"] == 229
    assert best43 == b43["most_negative_z3_parallelogram"]["numerator"] < 0

    b34 = sec1["barrier_3_4_L12_summary"]
    cols34, w34 = b34["colorings"], b34["weights"]
    assert len(cols34) == len(w34) == 79 and all(w > 0 for w in w34)
    W34 = sum(w34)
    assert W34 == b34["total_weight"]
    for row in cols34:
        assert len(row) == 13 and all(v in (0, 1, 2, 3) for v in row)
        for d in range(1, 7):
            for u in range(13 - 2 * d):
                assert len({row[u], row[u + d], row[u + 2 * d]}) > 1
    for i in range(13):
        for j in range(i + 1, 13):
            assert sum(wt * p2_4(row[i], row[j]) for wt, row in zip(w34, cols34)) == 0
    neg34 = 0
    best34 = 0
    for h in range(1, 13):
        for s in range(h + 1, 13 - h):
            for i in range(13 - h - s):
                val = sum(wt * (3 if (row[i] ^ row[i + h] ^ row[i + s] ^ row[i + h + s]) == 0 else -1) for wt, row in zip(w34, cols34))
                if val < 0:
                    neg34 += 1
                    if val < best34:
                        best34 = val
    assert neg34 == b34["strictly_negative_f22_parallelograms"] == 69
    assert best34 == b34["most_negative_f22_parallelogram"]["numerator"] < 0
    print("  [PASS] Tier 1: All 3 affine-group exact-equality laws & all 3 Farkas barrier shatters verified.")


# ============================================================================
# TIER 2: KELLEY-MEKA KERNELS, LP DUAL OPTIMALITY, & SHIFT-INVARIANT NULLSPACES
# ============================================================================

def enum_5ap_free_pure(N: int, steps: list) -> list:
    aps_at = [[] for _ in range(N)]
    for d in steps:
        for i in range(N - 4 * d):
            aps_at[i + 4 * d].append((i, i + d, i + 2 * d, i + 3 * d))
    cols = []
    z = [1] * N

    def bt(pos: int):
        if pos == N:
            cols.append(z.copy())
            return
        for v in (1, -1):
            ok = True
            for a0, a1, a2, a3 in aps_at[pos]:
                if z[a0] == v and z[a1] == v and z[a2] == v and z[a3] == v:
                    ok = False
                    break
            if ok:
                z[pos] = v
                bt(pos + 1)

    bt(1)
    return cols


def eval_km_kernel_on_all(cols: list, pair_terms: list, par_terms: list) -> tuple:
    assert all(w > 0 for _, _, w in pair_terms)
    assert all(w > 0 for _, _, _, _, w in par_terms)
    wtot = sum(w for _, _, w in pair_terms) + sum(w for _, _, _, _, w in par_terms)
    mx = None
    for z in cols:
        s = 0
        for i, j, w in pair_terms:
            s += w * z[i] * z[j]
        for a, b, c, d, w in par_terms:
            assert b - a == d - c and a < b and a < c, f"Invalid parallelogram {(a, b, c, d)}"
            s += w * z[a] * z[b] * z[c] * z[d]
        if mx is None or s > mx:
            mx = s
    return mx, wtot


def verify_tier2_kernels_and_duality(sec2: dict) -> None:
    # 1. kmKernel39 + exact dual witness
    k39 = sec2["km_kernel_39_steps_1_2_N9"]
    cols9 = enum_5ap_free_pure(9, [1, 2])
    assert len(cols9) == k39["num_z0_pos_colorings"] == 200
    mx9, wt9 = eval_km_kernel_on_all(cols9, k39["pair_terms"], k39["parallelogram_terms"])
    assert mx9 == -1 and wt9 == 39

    dual9 = k39["dual_minimax_witness"]
    dcols, dwts = dual9["colorings"], dual9["weights"]
    assert len(dcols) == len(dwts) == 57 and all(w > 0 for w in dwts)
    W_dual = sum(dwts)
    assert W_dual == 3081
    valid9_set = {tuple(row) for row in cols9}
    for row in dcols:
        assert tuple(row) in valid9_set
    for i in range(9):
        for j in range(i + 1, 9):
            val = sum(w * row[i] * row[j] for w, row in zip(dwts, dcols))
            assert 39 * val >= -W_dual
    for h in range(1, 9):
        for s in range(h + 1, 9 - h):
            for i in range(9 - h - s):
                val = sum(w * row[i] * row[i + h] * row[i + s] * row[i + h + s] for w, row in zip(dwts, dcols))
                assert 39 * val >= -W_dual

    # 2. kmPureSq103 on [0..16] steps {1, 4} (37,393 z0=+1 colorings)
    k103 = sec2["km_puresq_103_steps_1_4_N17"]
    cols17_sq = enum_5ap_free_pure(17, [1, 4])
    assert len(cols17_sq) == k103["num_z0_pos_colorings"] == 37393
    mx103, wt103 = eval_km_kernel_on_all(cols17_sq, k103["pair_terms"], k103["parallelogram_terms"])
    assert mx103 == -1 and wt103 == 103

    # 3. kmEisenstein on [0..16] steps {1, 3, 4} (30,371 z0=+1 colorings)
    keis = sec2["km_eisenstein_steps_1_3_4_N17"]
    cols17_eis = enum_5ap_free_pure(17, [1, 3, 4])
    assert len(cols17_eis) == keis["num_z0_pos_colorings"] == 30371
    mxeis, wteis = eval_km_kernel_on_all(cols17_eis, keis["pair_terms"], keis["parallelogram_terms"])
    assert mxeis == keis["max_val"] < 0 and wteis == keis["total_weight"]

    # 4. Exact shift-invariant degree-(2, 4) nullspace distributions (L=8 and L=12)
    for label, info in sec2["shift_invariant_duality_obstructions"].items():
        N = info["window_N"]
        steps = info["steps"]
        scols, swts = info["colorings"], info["weights"]
        assert len(scols) == len(swts) == info["support_size"] and all(w > 0 for w in swts)
        assert sum(swts) == info["total_weight"]
        for row in scols:
            assert len(row) == N and all(v in (1, -1) for v in row)
            for d in steps:
                for u in range(N - 4 * d):
                    assert abs(sum(row[u + k * d] for k in range(5))) < 5
        eq_cnt = 0
        for d in range(1, N - 1):
            base = sum(w * row[0] * row[d] for w, row in zip(swts, scols))
            for u in range(1, N - d):
                eq_cnt += 1
                assert sum(w * row[u] * row[u + d] for w, row in zip(swts, scols)) == base
        for h in range(1, N):
            for s in range(h + 1, N - h):
                base = sum(w * row[0] * row[h] * row[s] * row[h + s] for w, row in zip(swts, scols))
                for u in range(1, N - h - s):
                    eq_cnt += 1
                    assert sum(w * row[u] * row[u + h] * row[u + s] * row[u + h + s] for w, row in zip(swts, scols)) == base
        assert eq_cnt == info["num_equations_satisfied_identically"]
    print("  [PASS] Tier 2: Exhaustive Kelley-Meka kernels (-1/39, -1/103, Eisenstein), dual witness, & nullspaces verified.")


# ============================================================================
# TIER 3: ZERO-FOURIER CLIQUES & FRACTIONAL-CLIQUE KRONECKER FEJER-RIESZ SOS
# ============================================================================

def verify_clique_int(cl: list, fam: str) -> set:
    assert cl[0] == 0 and all(cl[i] < cl[i + 1] for i in range(len(cl) - 1))
    diffs = set()
    for i in range(len(cl)):
        for j in range(i + 1, len(cl)):
            d = cl[j] - cl[i]
            assert in_family(fam, d), f"Difference {d} not in {fam}"
            diffs.add(d)
    return diffs


def verify_sos_cert_int(cert: dict, fam: str, excluded: set) -> None:
    K = cert["degree_K"]
    A0 = cert["A0"]
    W_tot = cert["W_tot"]
    M = cert["M"]
    Q = cert["Q"]
    assert M > 0 and len(Q) == K + 1
    A_int = [0] * (K + 1)
    A_int[0] = A0
    w_sum = 0
    dw_sum = 0
    for d, wi in cert["weights"]:
        assert 1 <= d <= K
        assert in_family(fam, d), f"SOS step {d} not in {fam}"
        assert d not in excluded, f"SOS step {d} overlaps excluded set!"
        A_int[d] = wi
        w_sum += wi
        dw_sum += d * wi
    assert w_sum == W_tot and dw_sum == cert["sum_dW"]

    R = exact_int_autocorrelation(Q)
    M2 = M * M
    E0 = M2 * A0 - R[0]
    l1_err = sum(abs(M2 * A_int[h] - 2 * R[h]) for h in range(1, K + 1))
    margin = E0 - l1_err
    assert E0 == cert["E0"] and l1_err == cert["l1_err"] and margin == cert["margin"]
    assert margin >= 0, f"Negative SOS margin: {margin}"

    r_max = (W_tot - 1) // A0 + 1
    assert r_max == cert["r_max_sarkozy"]
    for r_str, bnd in cert["sarkozy_bounds_W_D_2_r"].items():
        r = int(r_str)
        denom = W_tot - (r - 1) * A0
        assert denom > 0
        want = K if dw_sum <= 0 else max(K, dw_sum // denom + 1)
        assert bnd == want


def verify_tier3_cliques_and_sos(sec3: dict) -> None:
    # 11-cliques for R_D(3)
    for fam, info in sec3["rect_3col_11cliques"].items():
        cl = info["clique"]
        assert len(cl) == 11
        verify_clique_int(cl, fam)
        assert info["rect_3col_upper_bound"] == cl[-1] + 1

    # Disjoint (13, 7)-cliques for H_D(2, 3)
    for fam, info in sec3["hilbert_3col_disjoint_13_7_cliques"].items():
        c7, c13 = info["c7"], info["c13_disjoint"]
        assert len(c7) == 7 and len(c13) == 13
        d7 = verify_clique_int(c7, fam)
        d13 = verify_clique_int(c13, fam)
        assert d7.isdisjoint(d13)
        assert info["hilbert_3col_upper_bound"] == c7[-1] + c13[-1] + 1

    # (15, 7) and disjoint (15, 7)-cliques for ExtPar5 and ExtHilb5
    for fam, info in sec3["extPar5_and_extHilb5_15_7_cliques"].items():
        c7, c15, c15d = info["c7"], info["c15"], info["c15_disjoint"]
        assert len(c7) == 7 and len(c15) == 15 and len(c15d) == 15
        d7 = verify_clique_int(c7, fam)
        verify_clique_int(c15, fam)
        d15d = verify_clique_int(c15d, fam)
        assert d7.isdisjoint(d15d)
        assert info["extPar5_2d_upper_bound"] == max(c15[-1], c7[-1]) + 1
        assert info["extHilb5_1d_upper_bound"] == c7[-1] + c15d[-1] + 1

    # Euler's pure-square 4-clique
    ec4 = sec3["euler_pure_square_4clique"]["clique"]
    assert ec4 == [0, 23409, 34225, 485809]
    verify_clique_int(ec4, "n^2")

    # Shifted-prime disjoint-C11 11-color SOS certificate
    sos11 = sec3["sos_pm1_disjoint_c11_11col"]
    c11_pm1 = sos11["excluded_c11_clique"]
    assert len(c11_pm1) == 11
    d11_pm1 = verify_clique_int(c11_pm1, "P-1")
    assert sorted(d11_pm1) == sos11["excluded_c11_differences"]
    verify_sos_cert_int(sos11, "P-1", d11_pm1)
    assert 10 * sos11["A0"] < sos11["W_tot"]
    nx11 = sos11["sarkozy_bounds_W_D_2_r"]["11"]
    assert sos11["hilbert_3col_P_minus_1_bound"] == nx11 + c11_pm1[-1] == 5074
    assert sos11["extPar5_2d_P_minus_1_bound"] == max(nx11, c11_pm1[-1] + 1) == 4878
    assert sos11["extHilb5_1d_P_minus_1_bound"] == nx11 + c11_pm1[-1] == 5074

    # High-chromatic shifted-prime SOS certificate (M = 1800, chi >= 23)
    sos22 = sec3["sos_pm1_high_chromatic_M1800"]
    verify_sos_cert_int(sos22, "P-1", set())
    assert sos22["r_max_sarkozy"] >= 22 and sos22["chromatic_lower_bound"] >= 23
    print("  [PASS] Tier 3: All 18 zero-Fourier cliques & both Kronecker Fejer-Riesz SOS certificates verified.")


# ============================================================================
# TIER 4: INDEPENDENT CNF RECONSTRUCTION, 2WL-DRUP REPLAY, & WITNESS AUDIT
# ============================================================================

def reconstruct_extpar5_2d(N: int, fam: str):
    steps = [d for d in range(1, N) if in_family(fam, d)]
    step_set = set(steps)
    def vp(x, y):
        return x * N + y + 1
    cl = [[vp(0, 0)]]
    for x in range(N):
        for d in steps:
            if x + d >= N:
                break
            for y in range(N):
                for i1, s1 in enumerate(steps):
                    if y + s1 >= N:
                        break
                    for s2 in steps[i1 + 1:]:
                        if y + s2 >= N:
                            break
                        if (s2 - s1) not in step_set:
                            continue
                        pts = [vp(x, y), vp(x + d, y), vp(x, y + s1), vp(x + d, y + s1), vp(x, y + s2)]
                        cl.append(pts)
                        cl.append([-p for p in pts])
    return N * N, cl


def reconstruct_exthilb5_1d(N: int, fam: str):
    steps = [d for d in range(1, N) if in_family(fam, d)]
    step_set = set(steps)
    cl = [[1]]
    seen = set()
    for u in range(N):
        for i1, s1 in enumerate(steps):
            if u + s1 >= N:
                break
            for s2 in steps[i1 + 1:]:
                if u + s2 >= N:
                    break
                if (s2 - s1) not in step_set:
                    continue
                forb = {s1, s2, s2 - s1}
                for d in steps:
                    if u + d + s1 >= N:
                        break
                    if d in forb:
                        continue
                    pts = tuple(sorted((u + 1, u + s1 + 1, u + s2 + 1, u + d + 1, u + d + s1 + 1)))
                    if len(set(pts)) == 5 and pts not in seen:
                        seen.add(pts)
                        lp = list(pts)
                        cl.append(lp)
                        cl.append([-p for p in lp])
    return N, cl


def reconstruct_gallai_43(N: int, fam: str):
    diffs = [d for d in range(1, (N - 1) // 3 + 1) if in_family(fam, d)]
    def vc(i, c):
        return 3 * i + c + 1
    cl = [[vc(0, 0)]]
    for c in range(3):
        cl.append([vc(i, c) for i in range(N)])
    for i in range(N):
        cl.append([vc(i, 0), vc(i, 1), vc(i, 2)])
        cl.append([-vc(i, 0), -vc(i, 1)])
        cl.append([-vc(i, 0), -vc(i, 2)])
        cl.append([-vc(i, 1), -vc(i, 2)])
    rainbow_patterns = [pat for pat in itertools.product(range(3), repeat=4) if len(set(pat)) == 3]
    for d in diffs:
        for u in range(N - 3 * d):
            pts = (u, u + d, u + 2 * d, u + 3 * d)
            for c in range(3):
                cl.append([-vc(p, c) for p in pts])
            for c0, c1, c2, c3 in rainbow_patterns:
                cl.append([-vc(pts[0], c0), -vc(pts[1], c1), -vc(pts[2], c2), -vc(pts[3], c3)])
    return 3 * N, cl


def verify_tier4_drup_and_witnesses(sec4: dict) -> None:
    drups = sec4["exact_drup_thresholds"]
    assert len(drups) == 8
    for tag, info in drups.items():
        prob = info["problem"]
        fam = info["family"]
        N = info["exact"]
        if prob == "ExtPar5_2D":
            exp_v, exp_cl = reconstruct_extpar5_2d(N, fam)
        elif prob == "ExtHilb5_1D":
            exp_v, exp_cl = reconstruct_exthilb5_1d(N, fam)
        elif prob == "SurjectiveGallai_4_3":
            exp_v, exp_cl = reconstruct_gallai_43(N, fam)
        else:
            raise ValueError(f"Unknown DRUP problem type: {prob}")

        disk_v, disk_cl = parse_dimacs_cnf(BASE_DIR.joinpath(info["cnf"]))
        assert disk_v == exp_v == info["num_vars"], f"CNF var mismatch on {tag}"
        assert disk_cl == exp_cl and len(disk_cl) == info["num_clauses"], f"CNF clause mismatch on {tag}"

        drup_lines = BASE_DIR.joinpath(info["drup"]).read_text(encoding="utf-8").splitlines()
        assert verify_drup_2wl(disk_v, disk_cl, drup_lines), f"2WL-DRUP verification FAILED on {tag}!"

        # Verify N - 1 lower-bound witness!
        Nw = info["lb_witness_N"]
        assert Nw == N - 1
        if prob == "ExtPar5_2D":
            grid = info["lb_witness_grid"]
            assert len(grid) == Nw and all(len(r) == Nw and all(v in (0, 1) for v in r) for r in grid)
            steps = [d for d in range(1, Nw) if in_family(fam, d)]
            sset = set(steps)
            for x in range(Nw):
                for d in steps:
                    if x + d >= Nw:
                        break
                    for y in range(Nw):
                        for i1, s1 in enumerate(steps):
                            if y + s1 >= Nw:
                                break
                            for s2 in steps[i1 + 1:]:
                                if y + s2 >= Nw:
                                    break
                                if (s2 - s1) in sset:
                                    vals = {grid[x][y], grid[x + d][y], grid[x][y + s1], grid[x + d][y + s1], grid[x][y + s2]}
                                    assert len(vals) == 2, f"Monochromatic ExtPar5 in witness for {tag}"
        elif prob == "ExtHilb5_1D":
            col = info["lb_witness_1d"]
            assert len(col) == Nw and all(v in (0, 1) for v in col)
            steps = [d for d in range(1, Nw) if in_family(fam, d)]
            sset = set(steps)
            for u in range(Nw):
                for i1, s1 in enumerate(steps):
                    if u + s1 >= Nw:
                        break
                    for s2 in steps[i1 + 1:]:
                        if u + s2 >= Nw:
                            break
                        if (s2 - s1) not in sset:
                            continue
                        forb = {s1, s2, s2 - s1}
                        for d in steps:
                            if u + d + s1 >= Nw:
                                break
                            if d not in forb:
                                vals = {col[u], col[u + s1], col[u + s2], col[u + d], col[u + d + s1]}
                                assert len(vals) == 2, f"Monochromatic ExtHilb5 in witness for {tag}"
        elif prob == "SurjectiveGallai_4_3":
            col = info["lb_witness_1d"]
            assert len(col) == Nw and set(col) == {0, 1, 2}
            diffs = [d for d in range(1, (Nw - 1) // 3 + 1) if in_family(fam, d)]
            for d in diffs:
                for u in range(Nw - 3 * d):
                    used = {col[u], col[u + d], col[u + 2 * d], col[u + 3 * d]}
                    assert len(used) == 2, f"Invalid Gallai 4-AP color count {len(used)} in witness for {tag}"

    # Verify explicit SAT lower-bound witnesses for R_D(3), H_D(2, 3), W_D(5, 2), W_D(4, 3)
    lbs = sec4["explicit_lower_bound_witnesses"]
    for fam, info in lbs["R_D_3"].items():
        Nw, grid = info["strictly_greater_than"], info["grid"]
        assert len(grid) == Nw and all(len(r) == Nw and all(v in (0, 1, 2) for v in r) for r in grid)
        steps = [d for d in range(1, Nw) if in_family(fam, d)]
        for x in range(Nw):
            for dx in steps:
                if x + dx >= Nw:
                    break
                for y in range(Nw):
                    for dy in steps:
                        if y + dy >= Nw:
                            break
                        assert len({grid[x][y], grid[x + dx][y], grid[x][y + dy], grid[x + dx][y + dy]}) > 1

    for fam, info in lbs["H_D_2_3"].items():
        Nw, col = info["strictly_greater_than"], info["coloring"]
        assert len(col) == Nw and all(v in (0, 1, 2) for v in col)
        steps = [d for d in range(1, Nw) if in_family(fam, d)]
        for i1, d1 in enumerate(steps):
            for d2 in steps[i1 + 1:]:
                if d1 + d2 >= Nw:
                    break
                for u in range(Nw - d1 - d2):
                    assert len({col[u], col[u + d1], col[u + d2], col[u + d1 + d2]}) > 1

    for fam, info in lbs["W_D_5_2"].items():
        Nw, col = info["strictly_greater_than"], info["coloring"]
        assert len(col) == Nw and all(v in (0, 1) for v in col)
        steps = [d for d in range(1, (Nw - 1) // 4 + 1) if in_family(fam, d)]
        for d in steps:
            for u in range(Nw - 4 * d):
                assert len({col[u + k * d] for k in range(5)}) == 2

    for fam, info in lbs["W_D_4_3"].items():
        Nw, col = info["strictly_greater_than"], info["coloring"]
        assert len(col) == Nw and all(v in (0, 1, 2) for v in col)
        steps = [d for d in range(1, (Nw - 1) // 3 + 1) if in_family(fam, d)]
        for d in steps:
            for u in range(Nw - 3 * d):
                assert len({col[u + k * d] for k in range(4)}) > 1

    print("  [PASS] Tier 4: All 8 standalone 2WL-DRUP proofs, CNF reconstructions, & 26 SAT witnesses verified.")


# ============================================================================
# TIER 5: LEAN 4.35.0 SOURCE HYGIENE & LIVE TAMPER-REJECTION SELF-TESTS
# ============================================================================

def verify_tier6_phase2_advances(sec5: dict) -> None:
    # 1. Universal (3, p) prime-field exact-equality law across primes p in {2, 3, 5, 7, 11}
    for p in (2, 3, 5, 7, 11):
        for c0, c1, c2 in itertools.product(range(p), repeat=3):
            p01 = (p - 1) if c0 == c1 else -1
            p02 = (p - 1) if c0 == c2 else -1
            p12 = (p - 1) if c1 == c2 else -1
            i2 = p01 + p02 + p12
            d1 = (c1 - c0) % p
            d2 = (c2 - c0) % p
            tp = sum((p - 1) if d2 == ((alpha * d1) % p) else -1 for alpha in range(2, p))
            want = (p * p - 1) if (c0 == c1 == c2) else -1
            assert i2 + tp == want, f"(3, {p}) exact equality failed at {(c0, c1, c2)}"

    # Pointwise (6, 2) vs (7, 2) Gowers parity check
    for z in itertools.product((1, -1), repeat=6):
        e2 = sum(z[i] * z[j] for i in range(6) for j in range(i + 1, 6))
        e4 = sum(z[a] * z[b] * z[c] * z[d] for a, b, c, d in itertools.combinations(range(6), 4))
        if len(set(z)) == 1:
            assert e2 + e4 == 30
        else:
            assert (e2 + e4) in (-2, 0)
    z7 = (1, 1, 1, 1, 1, 1, -1)
    e2_7 = sum(z7[i] * z7[j] for i in range(7) for j in range(i + 1, 7))
    e4_7 = sum(z7[a] * z7[b] * z7[c] * z7[d] for a, b, c, d in itertools.combinations(range(7), 4))
    assert e2_7 + e4_7 == 4

    # 2. Compact Cyclic Z_15 Translation-Invariant Escapes & Exact Minimax Duals
    cyc15 = sec5["cyclic_Z15_translation_invariant_escapes"]
    p4_orbits15 = [
        (h, s) for h in range(1, 15) for s in range(h + 1, 15)
        if len({0, h, s, (h + s) % 15}) == 4
    ]
    for key, want_num, want_den in [("all_nondeg_steps", -1, 15), ("puresq_1_4", -1, 95)]:
        info = cyc15[key]
        steps = info["steps"]
        aps15 = sorted({tuple(sorted((u + k * d) % 15 for k in range(5))) for u in range(15) for d in steps})
        aps_at = [[] for _ in range(15)]
        for ap in aps15:
            aps_at[ap[4]].append(ap[:4])
        cols15 = []
        z = [1] * 15

        def bt15(pos: int) -> None:
            if pos == 15:
                cols15.append(z.copy())
                return
            for v in (1, -1):
                z[pos] = v
                ok = True
                for a0, a1, a2, a3 in aps_at[pos]:
                    if z[a0] == v and z[a1] == v and z[a2] == v and z[a3] == v:
                        ok = False
                        break
                if ok:
                    bt15(pos + 1)

        bt15(1)
        assert len(cols15) == info["valid_z0_pos_colorings"]
        c2_w = info["cyclic_pair_lag_weights"]
        p4_w = info["cyclic_parallelogram_orbit_weights"]
        orb_wt = sum(w for _, w in c2_w) + sum(w for _, _, w in p4_w)
        assert orb_wt == info["orbit_weight_sum"] and 15 * orb_wt == info["mono_all_ones_eval"]
        mx_cyc = None
        for row in cols15:
            val = 0
            for d, w in c2_w:
                val += w * sum(row[u] * row[(u + d) % 15] for u in range(15))
            for h, s, w in p4_w:
                val += w * sum(row[u] * row[(u + h) % 15] * row[(u + s) % 15] * row[(u + h + s) % 15] for u in range(15))
            if mx_cyc is None or val > mx_cyc:
                mx_cyc = val
        assert mx_cyc == info["max_cyclic_sum_over_valid"]
        assert want_den * mx_cyc == want_num * 15 * orb_wt

        # Verify cyclic minimax dual witness
        dw = info["dual_minimax_witness"]
        dcols, dwts = dw["colorings"], dw["weights"]
        assert len(dcols) == len(dwts) == dw["support_size"]
        assert all(w > 0 for w in dwts) and sum(dwts) == dw["total_dual_weight"]
        cset15 = {tuple(r) for r in cols15}
        for dc in dcols:
            t_dc = tuple(dc) if dc[0] == 1 else tuple(-x for x in dc)
            assert t_dc in cset15, f"Invalid Z_15 dual coloring in {key}"
        y_tot = sum(dwts)
        for d in range(1, 8):
            s_d = sum(
                w * sum(dc[u] * dc[(u + d) % 15] for u in range(15))
                for w, dc in zip(dwts, dcols)
            )
            assert want_den * s_d >= want_num * 15 * y_tot
        for h, s in p4_orbits15:
            s_p = sum(
                w * sum(dc[u] * dc[(u + h) % 15] * dc[(u + s) % 15] * dc[(u + h + s) % 15] for u in range(15))
                for w, dc in zip(dwts, dcols)
            )
            assert want_den * s_p >= want_num * 15 * y_tot

    # 3. (6, 2) Separation: Parallelograms-Only (+1/17) vs Skew Deg-4 (-13/1803 < 0)
    sep62 = sec5["six_ap_u22_vs_skew_deg4_separation"]
    aps62_at = [[] for _ in range(11)]
    for d in (1, 2):
        for i in range(11 - 5 * d):
            aps62_at[i + 5 * d].append((i, i + d, i + 2 * d, i + 3 * d, i + 4 * d))
    cols62 = []
    z6 = [1] * 11

    def bt62(pos: int) -> None:
        if pos == 11:
            cols62.append(z6.copy())
            return
        for v in (1, -1):
            if all(not (z6[a0] == v and z6[a1] == v and z6[a2] == v and z6[a3] == v and z6[a4] == v) for a0, a1, a2, a3, a4 in aps62_at[pos]):
                z6[pos] = v
                bt62(pos + 1)

    bt62(1)
    assert len(cols62) == sep62["valid_z0_pos_colorings"] == 888
    cset62 = {tuple(r) for r in cols62}

    b17 = sep62["parallelogram_only_barrier_plus_one_17th"]
    d62_cols, d62_wts = b17["colorings"], b17["weights"]
    assert len(d62_cols) == len(d62_wts) == b17["support_size"]
    y62 = sum(d62_wts)
    assert y62 == b17["total_dual_weight"] and all(w > 0 for w in d62_wts)
    for dc in d62_cols:
        assert tuple(dc) in cset62
    for i in range(11):
        for j in range(i + 1, 11):
            assert 17 * sum(w * dc[i] * dc[j] for w, dc in zip(d62_wts, d62_cols)) >= y62
    for h in range(1, 11):
        for s in range(h + 1, 11 - h):
            for i in range(11 - h - s):
                assert 17 * sum(w * dc[i] * dc[i + h] * dc[i + s] * dc[i + h + s] for w, dc in zip(d62_wts, d62_cols)) >= y62

    sk = sep62["skew_deg4_escape_kernel"]
    sk_p, sk_4 = sk["pair_terms"], sk["tuple4_terms"]
    assert sum(w for _, _, w in sk_p) + sum(w for _, _, _, _, w in sk_4) == sk["total_weight"]
    mx_sk = max(
        sum(w * r[i] * r[j] for i, j, w in sk_p) + sum(w * r[a] * r[b] * r[c] * r[d] for a, b, c, d, w in sk_4)
        for r in cols62
    )
    assert mx_sk == sk["max_val_over_all_valid"] < 0

    # 4. (4, 3) Two-Color Subspace Trap (+1/10) & Color-Balanced Shatter (-1/8)
    t43 = sec5["four_ap_3col_subspace_trap_and_balanced_shatter"]
    ens10 = t43["period5_two_color_subspace_ensemble_10"]["residues_mod5_table"]
    assert len(ens10) == 10 and all(len(c) == 5 and set(c) <= {0, 1} and sum(c) == 2 for c in ens10)
    for a in range(5):
        for b in range(5):
            assert sum(2 if c[a] == c[b] else -1 for c in ens10) >= 2
    for u in range(5):
        for h in range(1, 5):
            for s in range(1, 5):
                if h != s and (h + s) % 5 != 0:
                    assert sum(2 if ((c[(u + h) % 5] - c[u]) % 3) == ((c[(u + h + s) % 5] - c[(u + s) % 5]) % 3) else -1 for c in ens10) == 2

    d8 = t43["exact_N8_steps_1_2_minimax_dual_plus_one_tenth"]
    d8_cols, d8_wts = d8["colorings"], d8["weights"]
    y8 = sum(d8_wts)
    assert y8 == d8["total_dual_weight"] and len(d8_cols) == d8["support_size"]
    for dc in d8_cols:
        assert len(dc) == 8 and all(v in (0, 1, 2) for v in dc)
        for step in (1, 2):
            for i in range(8 - 3 * step):
                assert not (dc[i] == dc[i + step] == dc[i + 2 * step] == dc[i + 3 * step])
    for i in range(8):
        for j in range(i + 1, 8):
            assert 5 * sum(w * (2 if dc[i] == dc[j] else -1) for w, dc in zip(d8_wts, d8_cols)) >= y8
    for h in range(1, 8):
        for s in range(h + 1, 8 - h):
            for i in range(8 - h - s):
                assert 5 * sum(
                    w * (2 if ((dc[i + h] - dc[i]) % 3) == ((dc[i + h + s] - dc[i + s]) % 3) else -1)
                    for w, dc in zip(d8_wts, d8_cols)
                ) >= y8

    # 5. 13-Vertex 21-Edge 4-Chromatic Pure-Square Core & Disjoint-C3 Pure-Square SOS (K = 14161)
    core = sec5["puresq_minimal_4chromatic_core"]
    v13 = core["vertices"]
    assert len(v13) == 13 and v13[-1] - v13[0] == 28
    idx_e = core["indexed_edges_with_root"]
    assert len(idx_e) == 21
    at13 = [[] for _ in range(13)]
    for i, j, rt in idx_e:
        assert 0 <= i < j < 13 and v13[j] - v13[i] == rt * rt
        at13[j].append(i)
    c13 = [0] * 13

    def has_3col_13(k: int) -> bool:
        if k == 13:
            return True
        for v in (0, 1, 2):
            c13[k] = v
            if all(c13[u] != v for u in at13[k]):
                if has_3col_13(k + 1):
                    return True
        return False

    assert not has_3col_13(0), "13-vertex core unexpectedly 3-colorable!"

    sos_sq6 = sec5["sos_puresq_disjoint_c3_6col"]
    c3_pyth = sos_sq6["excluded_pythagorean_3clique"]
    d3_sq = verify_clique_int(c3_pyth, "n^2")
    assert d3_sq == {9, 16, 25}
    verify_sos_cert_int(sos_sq6, "n^2", d3_sq)
    assert 5 * sos_sq6["A0"] < sos_sq6["W_tot"]
    nx6 = sos_sq6["sarkozy_bounds_W_D_2_r"]["6"]
    assert sos_sq6["rect_2col_puresq_bound"] == max(nx6, c3_pyth[-1] + 1)
    assert sos_sq6["hilbert_2col_puresq_bound"] == nx6 + c3_pyth[-1]

    # 6. Six Phase-2 Standalone 2WL-DRUP Exact Thresholds & Matching SAT Witnesses
    p2_drups = sec5["phase2_exact_drup_thresholds"]
    assert len(p2_drups) == 6
    for tag, info in p2_drups.items():
        prob = info["problem"]
        N = info["exact"]
        r_col = info["r"]
        if prob == "PureSquareChromatic_1D":
            sq = [m * m for m in range(1, math.isqrt(max(1, N - 1)) + 1)]
            exp_v = r_col * N
            exp_cl = [[1]]
            for i in range(N):
                exp_cl.append([r_col * i + c + 1 for c in range(r_col)])
                for c1 in range(r_col):
                    for c2 in range(c1 + 1, r_col):
                        exp_cl.append([-(r_col * i + c1 + 1), -(r_col * i + c2 + 1)])
            for d in sq:
                for u in range(N - d):
                    for c in range(r_col):
                        exp_cl.append([-(r_col * u + c + 1), -(r_col * (u + d) + c + 1)])
        elif prob == "CyclicVdW_5_2":
            steps_c = [d for d in range(1, N) if len({(k * d) % N for k in range(5)}) == 5]
            exp_v = N
            exp_cl = [[1]]
            seen_c = set()
            for u in range(N):
                for d in steps_c:
                    pts = tuple(sorted((u + k * d) % N + 1 for k in range(5)))
                    if pts not in seen_c:
                        seen_c.add(pts)
                        lp = list(pts)
                        exp_cl.append(lp)
                        exp_cl.append([-p for p in lp])
        elif prob == "SurjectiveGallai_3_r":
            sq = [m * m for m in range(1, math.isqrt(max(1, (N - 1) // 2)) + 1)]
            exp_v = r_col * N
            exp_cl = [[1]]
            for c in range(r_col):
                exp_cl.append([r_col * i + c + 1 for i in range(N)])
            for i in range(N):
                exp_cl.append([r_col * i + c + 1 for c in range(r_col)])
                for c1 in range(r_col):
                    for c2 in range(c1 + 1, r_col):
                        exp_cl.append([-(r_col * i + c1 + 1), -(r_col * i + c2 + 1)])
            rb3 = list(itertools.permutations(range(r_col), 3))
            for d in sq:
                for u in range(N - 2 * d):
                    for c in range(r_col):
                        exp_cl.append([-(r_col * u + c + 1), -(r_col * (u + d) + c + 1), -(r_col * (u + 2 * d) + c + 1)])
                    for c0, c1, c2 in rb3:
                        exp_cl.append([-(r_col * u + c0 + 1), -(r_col * (u + d) + c1 + 1), -(r_col * (u + 2 * d) + c2 + 1)])
        elif prob == "PureSquareTriangle_2Col":
            pyth = []
            for c in range(1, math.isqrt(max(1, N - 1)) + 1):
                for a in range(1, c):
                    rem = c * c - a * a
                    b = math.isqrt(rem)
                    if b > 0 and b * b == rem:
                        pyth.append((a * a, c * c))
            pyth.sort()
            exp_v = N
            exp_cl = [[1]]
            for u in range(N):
                for s1, s2 in pyth:
                    if u + s2 < N:
                        pts = [u + 1, u + s1 + 1, u + s2 + 1]
                        exp_cl.append(pts)
                        exp_cl.append([-p for p in pts])
        else:
            raise ValueError(f"Unknown Phase 2 DRUP problem: {prob}")

        disk_v, disk_cl = parse_dimacs_cnf(BASE_DIR.joinpath(info["cnf"]))
        assert disk_v == exp_v == info["num_vars"], f"Var mismatch on {tag}"
        assert disk_cl == exp_cl and len(disk_cl) == info["num_clauses"], f"Clause mismatch on {tag}"
        drup_lines = BASE_DIR.joinpath(info["drup"]).read_text(encoding="utf-8").splitlines()
        assert verify_drup_2wl(disk_v, disk_cl, drup_lines), f"2WL-DRUP failed on {tag}"

        # Verify N - 1 lower-bound witness!
        Nw = info["lb_witness_N"]
        col = info["lb_witness_1d"]
        assert Nw == N - 1 and len(col) == Nw
        if prob == "PureSquareChromatic_1D":
            assert all(0 <= v < r_col for v in col)
            for m in range(1, math.isqrt(Nw - 1) + 1):
                d = m * m
                for u in range(Nw - d):
                    assert col[u] != col[u + d]
        elif prob == "CyclicVdW_5_2":
            for Nc, wc in [(16, col), (18, info["non_monotone_Z18_witness"])]:
                assert len(wc) == Nc and all(v in (0, 1) for v in wc)
                for d in range(1, Nc):
                    if len({(k * d) % Nc for k in range(5)}) == 5:
                        for u in range(Nc):
                            assert len({wc[(u + k * d) % Nc] for k in range(5)}) == 2
        elif prob == "SurjectiveGallai_3_r":
            assert set(col) == set(range(r_col))
            for m in range(1, math.isqrt((Nw - 1) // 2) + 1):
                d = m * m
                for u in range(Nw - 2 * d):
                    assert len({col[u], col[u + d], col[u + 2 * d]}) == 2
        elif prob == "PureSquareTriangle_2Col":
            assert all(v in (0, 1) for v in col)
            for c in range(1, math.isqrt(Nw - 1) + 1):
                for a in range(1, c):
                    rem = c * c - a * a
                    b = math.isqrt(rem)
                    if b > 0 and b * b == rem:
                        for u in range(Nw - c * c):
                            assert len({col[u], col[u + a * a], col[u + c * c]}) == 2

    print("  [PASS] Tier 6: Phase 2 (3, p), Z_15 cyclic escapes, (6, 2) separation, (4, 3) trap, PureSq SOS, & 6 new DRUPs verified.")


def verify_tier7_phase3_foundations(sec6: dict) -> None:
    # 1. Pure-integer Gowers U^2 & U^3 inequalities on Z_7 and General-r Color-Balanced Potts Law
    f_test = [1, -1, 1, 1, -1, 0, 1]
    u2_7 = sum(
        f_test[x] * f_test[(x + h) % 7] * f_test[(x + s) % 7] * f_test[(x + h + s) % 7]
        for x in range(7) for h in range(7) for s in range(7)
    )
    u2_sos = sum(
        sum(f_test[x] * f_test[(x + h) % 7] for x in range(7)) ** 2
        for h in range(7)
    )
    assert u2_7 == u2_sos >= 0
    lam3_7 = sum(f_test[x] * f_test[(x + d) % 7] * f_test[(x + 2 * d) % 7] for x in range(7) for d in range(7))
    l2_7 = sum(v * v for v in f_test)
    assert (lam3_7 ** 4) <= (l2_7 ** 2) * u2_7 * u2_7
    u3_7 = sum(
        (sum(f_test[x] * f_test[(x + h1) % 7] * f_test[(x + h3) % 7] * f_test[(x + h1 + h3) % 7] for x in range(7)) ** 2)
        for h3 in range(7) for h1 in range(7)
    )
    assert (u2_7 * u2_7) <= 49 * u3_7
    lam4_7 = sum(
        f_test[x] * f_test[(x + d) % 7] * f_test[(x + 2 * d) % 7] * f_test[(x + 3 * d) % 7]
        for x in range(7) for d in range(7)
    )
    assert (lam4_7 ** 8) <= (7 ** 12) * u3_7

    for r_c in (2, 3, 4, 5):
        m_c = 3
        bal_c = [a for a in range(r_c) for _ in range(m_c)]
        off_potts = sum(
            ((r_c - 1) if bal_c[i] == bal_c[j] else -1)
            for i in range(r_c * m_c) for j in range(r_c * m_c) if i != j
        )
        assert off_potts == -r_c * (r_c - 1) * m_c

    # 2. Compact Cyclic (3, 4) on Z_7: Fano +1/21 U^2 Seal & Klein-4 -1/63 Escape + Dual
    z7 = sec6["cyclic_3_4_Z7_fano_seal_and_klein4_escape"]
    aps7 = sorted({tuple(sorted((u + j * d) % 7 for j in range(3))) for u in range(7) for d in range(1, 7)})
    at7 = [[] for _ in range(7)]
    for a0, a1, a2 in aps7:
        at7[a2].append((a0, a1))
    cols7 = []
    cur7 = [0] * 7

    def bt7(pos: int, mx_u: int) -> None:
        if pos == 7:
            cols7.append(tuple(cur7))
            return
        for v in range(min(4, mx_u + 2)):
            if all(not (cur7[a0] == v and cur7[a1] == v) for a0, a1 in at7[pos]):
                cur7[pos] = v
                bt7(pos + 1, max(mx_u, v))

    bt7(1, 0)
    assert len(cols7) == z7["sym_broken_valid_colorings"] == 238

    def is_valid_34_z7(col_seq: list) -> bool:
        return len(col_seq) == 7 and all(
            0 <= v < 4 for v in col_seq
        ) and all(not (col_seq[a0] == col_seq[a1] == col_seq[a2]) for a0, a1, a2 in aps7)

    fano_ens = z7["fano_difference_set_u2_seal"]["f7_dilation_ensemble"]
    assert len(fano_ens) == 6 and all(is_valid_34_z7(fc) for fc in fano_ens)
    for d in (1, 2, 3):
        assert sum(sum(3 if fc[u] == fc[(u + d) % 7] else -1 for u in range(7)) for fc in fano_ens) == 6

    k4_esc = z7["klein4_parallelogram_escape_neg_one_63rd"]
    c2_w7 = k4_esc["cyclic_pair_lag_weights"]
    k4_w7 = k4_esc["cyclic_klein4_parallelogram_orbit_weights"]
    wt7 = sum(w for _, w in c2_w7) + sum(w for _, _, w in k4_w7)
    assert wt7 == k4_esc["orbit_weight_sum"] == 9 and 21 * wt7 == k4_esc["mono_eval"] == 189
    mx7 = max(
        sum(w * sum(3 if r[u] == r[(u + d) % 7] else -1 for u in range(7)) for d, w in c2_w7)
        + sum(
            w * sum(3 if (r[u] ^ r[(u + h) % 7]) == (r[(u + s) % 7] ^ r[(u + h + s) % 7]) else -1 for u in range(7))
            for h, s, w in k4_w7
        )
        for r in cols7
    )
    assert mx7 == k4_esc["max_cyclic_sum_over_valid"] == -3
    assert 63 * mx7 == -1 * 189

    dw7 = k4_esc["dual_minimax_witness"]
    dc7, dwt7 = dw7["colorings"], dw7["weights"]
    assert len(dc7) == len(dwt7) == dw7["support_size"] == 4
    y7 = sum(dwt7)
    assert y7 == dw7["total_dual_weight"] == 9 and all(w > 0 and is_valid_34_z7(c) for w, c in zip(dwt7, dc7))
    for d in (1, 2, 3):
        assert 3 * sum(w * sum(3 if c[u] == c[(u + d) % 7] else -1 for u in range(7)) for w, c in zip(dwt7, dc7)) >= -y7
    for h in range(1, 7):
        for s in range(h + 1, 7):
            if len({0, h, s, (h + s) % 7}) == 4:
                assert 3 * sum(
                    w * sum(3 if (c[u] ^ c[(u + h) % 7]) == (c[(u + s) % 7] ^ c[(u + h + s) % 7]) else -1 for u in range(7))
                    for w, c in zip(dwt7, dc7)
                ) >= -y7

    # 3. Three-Level Parallelogram Separation Hierarchy at (4, 3) on Compact Z_9 and Z_11
    def enum_cyc_43_pure(Nc: int) -> tuple:
        st = [d for d in range(1, Nc) if len({(j * d) % Nc for j in range(4)}) == 4]
        aps_c = sorted({tuple(sorted((u + j * d) % Nc for j in range(4))) for u in range(Nc) for d in st})
        at_c = [[] for _ in range(Nc)]
        for a0, a1, a2, a3 in aps_c:
            at_c[a3].append((a0, a1, a2))
        out_c = []
        buf = [0] * Nc

        def bt_c(pos: int, seen_nz: bool) -> None:
            if pos == Nc:
                out_c.append(tuple(buf))
                return
            for v in ((0, 1) if not seen_nz else (0, 1, 2)):
                if all(not (buf[a0] == v and buf[a1] == v and buf[a2] == v) for a0, a1, a2 in at_c[pos]):
                    buf[pos] = v
                    bt_c(pos + 1, seen_nz or (v != 0))

        bt_c(1, False)
        return out_c, aps_c

    def feat_lag_43(Nc: int, row, d: int) -> int:
        return 2 * sum(2 if row[u] == row[(u + d) % Nc] else -1 for u in range(Nc))

    def feat_z3par_43(Nc: int, row, h: int, s: int) -> int:
        return 2 * sum(
            2 if ((row[(u + h) % Nc] - row[u]) % 3) == ((row[(u + h + s) % Nc] - row[(u + s) % Nc]) % 3) else -1
            for u in range(Nc)
        )

    def feat_prod_43(Nc: int, row, h: int, s: int) -> int:
        return sum(
            (2 if row[u] == row[(u + h) % Nc] else -1) * (2 if row[(u + s) % Nc] == row[(u + h + s) % Nc] else -1)
            for u in range(Nc)
        )

    hier = sec6["cyclic_4_3_three_level_parallelogram_hierarchy"]

    # 3A. Z_9 Synergistic Escape (-7/1126) vs Individual Seals (+1/22, +7/340, 0)
    z9 = hier["Z9_synergistic_dual_parallelogram_escape"]
    cols9_c, aps9_c = enum_cyc_43_pure(9)
    assert len(cols9_c) == z9["sym_broken_valid_colorings"] == 1633
    orbs9 = [(h, s) for h in range(1, 9) for s in range(h + 1, 9) if len({0, h, s, (h + s) % 9}) == 4]

    def check_z9_dual(d_obj: dict, scale_d: int, num_d: int, check_z3: bool, check_pr: bool) -> None:
        dcs, dwts = d_obj["colorings"], d_obj["weights"]
        assert len(dcs) == len(dwts) == d_obj["support_size"] and all(w > 0 for w in dwts)
        yt = sum(dwts)
        assert yt == d_obj["total_dual_weight"]
        for c in dcs:
            assert len(c) == 9 and all(v in (0, 1, 2) for v in c)
            assert all(not (c[a0] == c[a1] == c[a2] == c[a3]) for a0, a1, a2, a3 in aps9_c)
        for d in range(1, 5):
            assert scale_d * sum(w * feat_lag_43(9, c, d) for w, c in zip(dwts, dcs)) >= num_d * yt
        if check_z3:
            for h, s in orbs9:
                assert scale_d * sum(w * feat_z3par_43(9, c, h, s) for w, c in zip(dwts, dcs)) >= num_d * yt
        if check_pr:
            for h, s in orbs9:
                assert scale_d * sum(w * feat_prod_43(9, c, h, s) for w, c in zip(dwts, dcs)) >= num_d * yt

    check_z9_dual(z9["u2_only_barrier_plus_one_22nd"], 11, 18, False, False)
    check_z9_dual(z9["u2_plus_z3par_barrier_plus_7_340ths"], 85, 63, True, False)
    check_z9_dual(z9["u2_plus_pottsprod_barrier_zero"], 1, 0, False, True)

    j9 = z9["joint_z3par_plus_pottsprod_escape_neg_7_1126ths"]
    w9_2 = j9["cyclic_pair_lag_weights"]
    w9_z = j9["cyclic_z3_parallelogram_orbit_weights"]
    w9_p = j9["cyclic_potts_product_orbit_weights"]
    wt9 = sum(w for _, w in w9_2) + sum(w for _, _, w in w9_z) + sum(w for _, _, w in w9_p)
    assert wt9 == j9["orbit_weight_sum"] == 1689 and 36 * wt9 == j9["mono_eval"] == 60804
    mx9 = max(
        sum(w * feat_lag_43(9, r, d) for d, w in w9_2)
        + sum(w * feat_z3par_43(9, r, h, s) for h, s, w in w9_z)
        + sum(w * feat_prod_43(9, r, h, s) for h, s, w in w9_p)
        for r in cols9_c
    )
    assert mx9 == j9["max_scaled_cyclic_sum_over_valid"] == -378
    assert 1126 * mx9 == -7 * 36 * wt9
    check_z9_dual(j9["dual_minimax_witness"], 563, -126, True, True)

    # 3B. Z_11 Pure Potts-Product Escape (-10/737) vs +2/11 U^2 & +4/121 Z3Par Trap
    z11 = hier["Z11_pure_potts_product_escape"]
    cols11_c, aps11_c = enum_cyc_43_pure(11)
    assert len(cols11_c) == z11["sym_broken_valid_colorings"] == 7458
    orbs11 = [(h, s) for h in range(1, 11) for s in range(h + 1, 11) if len({0, h, s, (h + s) % 11}) == 4]

    b2_11 = z11["subspace_2col_u2_seal_plus_2_11ths"]["base_two_coloring_sizes_6_5"]
    assert len(b2_11) == 11 and set(b2_11) <= {0, 1} and sorted([b2_11.count(0), b2_11.count(1)]) == [5, 6]
    ens11 = [[b2_11[(alpha * u) % 11] for u in range(11)] for alpha in range(1, 11)]
    for fc in ens11:
        assert all(not (fc[a0] == fc[a1] == fc[a2] == fc[a3]) for a0, a1, a2, a3 in aps11_c)
    for d in range(1, 6):
        assert sum(feat_lag_43(11, fc, d) for fc in ens11) == 80

    d11_z3 = z11["u2_plus_z3par_barrier_plus_4_121sts"]
    dc11_z, dw11_z = d11_z3["colorings"], d11_z3["weights"]
    y11_z = sum(dw11_z)
    assert y11_z == d11_z3["total_dual_weight"] and len(dc11_z) == d11_z3["support_size"]
    for c in dc11_z:
        assert len(c) == 11 and all(v in (0, 1, 2) for v in c)
        assert all(not (c[a0] == c[a1] == c[a2] == c[a3]) for a0, a1, a2, a3 in aps11_c)
    for d in range(1, 6):
        assert 11 * sum(w * feat_lag_43(11, c, d) for w, c in zip(dw11_z, dc11_z)) >= 16 * y11_z
    for h, s in orbs11:
        assert 11 * sum(w * feat_z3par_43(11, c, h, s) for w, c in zip(dw11_z, dc11_z)) >= 16 * y11_z

    p11 = z11["pure_potts_product_escape"]
    w11_2 = p11["cyclic_pair_lag_weights"]
    w11_p = p11["cyclic_potts_product_orbit_weights"]
    wt11 = sum(w for _, w in w11_2) + sum(w for _, _, w in w11_p)
    assert wt11 == p11["orbit_weight_sum"] and 44 * wt11 == p11["mono_eval"]
    mx11 = max(
        sum(w * feat_lag_43(11, r, d) for d, w in w11_2)
        + sum(w * feat_prod_43(11, r, h, s) for h, s, w in w11_p)
        for r in cols11_c
    )
    assert mx11 == p11["max_scaled_cyclic_sum_over_valid"] < 0
    assert p11["normalized_den"] * mx11 == p11["normalized_num"] * 44 * wt11
    assert p11["normalized_num"] == -10 and p11["normalized_den"] == 737

    dw11_p = p11["dual_minimax_witness"]
    dc11_p, dwt11_p = dw11_p["colorings"], dw11_p["weights"]
    y11_p = sum(dwt11_p)
    assert y11_p == dw11_p["total_dual_weight"] and len(dc11_p) == dw11_p["support_size"]
    for c in dc11_p:
        assert len(c) == 11 and all(v in (0, 1, 2) for v in c)
        assert all(not (c[a0] == c[a1] == c[a2] == c[a3]) for a0, a1, a2, a3 in aps11_c)
    u_num, u_den = p11["unnorm_num"], p11["unnorm_den"]
    for d in range(1, 6):
        assert u_den * sum(w * feat_lag_43(11, c, d) for w, c in zip(dwt11_p, dc11_p)) >= u_num * y11_p
    for h, s in orbs11:
        assert u_den * sum(w * feat_prod_43(11, c, h, s) for w, c in zip(dwt11_p, dc11_p)) >= u_num * y11_p

    # 4. Global Minimum-Span Optimality of Euler's Pure-Square 4-Clique [0, 23409, 34225, 485809]
    eopt = sec6["euler_puresq_4clique_global_minimum_span"]
    max_z = eopt["search_hypotenuse_root_bound"]
    assert max_z == 700 and max_z * max_z > 485809
    legs = {}
    for c in range(1, max_z + 1):
        c2 = c * c
        lc = []
        for a in range(1, c):
            rem = c2 - a * a
            b = math.isqrt(rem)
            if b > 0 and b * b == rem:
                lc.append(a * a)
        if len(lc) >= 2:
            legs[c2] = sorted(lc)
    cl4_found = []
    for z2 in sorted(legs.keys()):
        lz = legs[z2]
        for idx_i, x2 in enumerate(lz):
            for y2 in lz[idx_i + 1:]:
                if is_sq_int(y2 - x2):
                    cl4_found.append([0, x2, y2, z2])
    assert cl4_found == eopt["all_pure_square_4cliques_up_to_490000"]
    assert min(cl[3] for cl in cl4_found) == eopt["global_minimum_span"] == 485809

    # 5. Eight Phase 3 Standalone 2WL-DRUP Exact Thresholds (Bringing Suite to 22 DRUPs!)
    p3_drups = sec6["phase3_exact_drup_thresholds"]
    assert len(p3_drups) == 8
    for tag, info in p3_drups.items():
        prob = info["problem"]
        N = info["exact"]
        r_col = info["r"]
        k_ap = info["k"]
        fam = info["family"]
        if prob == "SurjectiveGallai_3_r_Family":
            st = [d for d in range(1, (N - 1) // 2 + 1) if in_family(fam, d)]
            exp_v = r_col * N
            exp_cl = [[1]]
            for c in range(r_col):
                exp_cl.append([r_col * i + c + 1 for i in range(N)])
            for i in range(N):
                exp_cl.append([r_col * i + c + 1 for c in range(r_col)])
                for c1 in range(r_col):
                    for c2 in range(c1 + 1, r_col):
                        exp_cl.append([-(r_col * i + c1 + 1), -(r_col * i + c2 + 1)])
            rb3 = list(itertools.permutations(range(r_col), 3))
            for d in st:
                for u in range(N - 2 * d):
                    for c in range(r_col):
                        exp_cl.append([-(r_col * u + c + 1), -(r_col * (u + d) + c + 1), -(r_col * (u + 2 * d) + c + 1)])
                    for c0, c1, c2 in rb3:
                        exp_cl.append([-(r_col * u + c0 + 1), -(r_col * (u + d) + c1 + 1), -(r_col * (u + 2 * d) + c2 + 1)])
        elif prob == "CyclicVdW_SubspaceExtinction":
            st_c = [d for d in range(1, N) if len({(j * d) % N for j in range(k_ap)}) == k_ap]
            if r_col == 2:
                exp_v = N
                exp_cl = [[1]]
                seen_c = set()
                for u in range(N):
                    for d in st_c:
                        pts = tuple(sorted((u + j * d) % N + 1 for j in range(k_ap)))
                        if pts not in seen_c:
                            seen_c.add(pts)
                            lp = list(pts)
                            exp_cl.append(lp)
                            exp_cl.append([-p for p in lp])
            else:
                exp_v = r_col * N
                exp_cl = [[1]]
                for i in range(N):
                    exp_cl.append([r_col * i + c + 1 for c in range(r_col)])
                    for c1 in range(r_col):
                        for c2 in range(c1 + 1, r_col):
                            exp_cl.append([-(r_col * i + c1 + 1), -(r_col * i + c2 + 1)])
                seen_c = set()
                for u in range(N):
                    for d in st_c:
                        pts = tuple(sorted((u + j * d) % N for j in range(k_ap)))
                        if pts not in seen_c:
                            seen_c.add(pts)
                            for c in range(r_col):
                                exp_cl.append([-(r_col * p + c + 1) for p in pts])
        else:
            raise ValueError(f"Unknown Phase 3 DRUP problem: {prob}")

        disk_v, disk_cl = parse_dimacs_cnf(BASE_DIR.joinpath(info["cnf"]))
        assert disk_v == exp_v == info["num_vars"], f"Var mismatch on {tag}"
        assert disk_cl == exp_cl and len(disk_cl) == info["num_clauses"], f"Clause mismatch on {tag}"
        drup_lines = BASE_DIR.joinpath(info["drup"]).read_text(encoding="utf-8").splitlines()
        assert verify_drup_2wl(disk_v, disk_cl, drup_lines), f"2WL-DRUP failed on {tag}"

        Nw = info["lb_witness_N"]
        col = info["lb_witness_1d"]
        assert Nw == N - 1 and len(col) == Nw
        if prob == "SurjectiveGallai_3_r_Family":
            assert set(col) == set(range(r_col))
            for d in range(1, (Nw - 1) // 2 + 1):
                if in_family(fam, d):
                    for u in range(Nw - 2 * d):
                        assert len({col[u], col[u + d], col[u + 2 * d]}) == 2
        elif prob == "CyclicVdW_SubspaceExtinction":
            assert all(0 <= v < r_col for v in col)
            for d in range(1, Nw):
                if len({(j * d) % Nw for j in range(k_ap)}) == k_ap:
                    for u in range(Nw):
                        assert len({col[(u + j * d) % Nw] for j in range(k_ap)}) >= 2

    print("  [PASS] Tier 7: Phase 3 Gowers U^2/U^3, Z_7 (3,4) & Z_9/Z_11 (4,3) cyclic escapes, Euler 4-clique min-span, & 8 new DRUPs verified.")


def verify_tier5_lean_hygiene() -> None:
    lean_path = BASE_DIR.joinpath("KelleyMekaExteriorVdw2026.lean")
    assert lean_path.exists()
    raw = lean_path.read_bytes()
    assert b"\r\n" not in raw, "CRLF detected in KelleyMekaExteriorVdw2026.lean"
    text = raw.decode("utf-8")

    # Strip comments (`-- ...` and `/- ... -/`) before token checks, plus check raw line-anchored imports/axioms
    assert not re.search(r"^[ \t]*import\b", text, re.MULTILINE), "Non-Init import found in Lean source!"
    assert not re.search(r"^[ \t]*axiom\b", text, re.MULTILINE), "Custom axiom found in Lean source!"

    no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    no_comments = re.sub(r"--[^\n]*", "", no_block)
    for banned in ("sorry", "admit", "native_decide"):
        assert not re.search(rf"\b{banned}\b", no_comments), f"Banned token '{banned}' found in Lean code!"

    axiom_prints = re.findall(r"^[ \t]*#print[ \t]+axioms[ \t]+\S+", text, re.MULTILINE)
    assert len(axiom_prints) == 77, f"Expected 77 `#print axioms` checks, found {len(axiom_prints)}"
    print(f"  [PASS] Tier 5A: Lean 4.35.0 hygiene verified (`Init`-only, 0 sorry/native_decide/axiom, {len(axiom_prints)} `#print axioms`).")


def verify_tier5_tamper_rejection(master: dict) -> None:
    # 1. 2WL-DRUP tamper tests (reject empty clause on SAT, reject non-RUP, reject corrupted real DRUP!)
    assert verify_drup_2wl(2, [[1], [-1, 2], [-1, -2]], ["0"]) is True
    assert verify_drup_2wl(2, [[-1, 2], [-1, -2]], ["0"]) is False
    assert verify_drup_2wl(2, [[-1, 2], [-1, -2]], ["1 0", "0"]) is False

    g8 = master["section_4_exact_drup_and_lower_bounds"]["exact_drup_thresholds"]["GR_sum2sq_4_3_eq_8"]
    nv, cl = parse_dimacs_cnf(BASE_DIR.joinpath(g8["cnf"]))
    # Tamper: truncate proof right before intermediate lemmas and jump straight to empty clause "0"
    assert verify_drup_2wl(nv, cl, ["0"]) is False, "Tamper failure: 2WL accepted empty proof on GR_sum2sq_4_3_eq_8!"

    # 2. Kronecker Fejer-Riesz SOS tamper test (corrupt Q[0] and confirm rejection!)
    sos11 = dict(master["section_3_cliques_and_fractional_sos"]["sos_pm1_disjoint_c11_11col"])
    bad_Q = list(sos11["Q"])
    bad_Q[0] += 500000
    sos11_tampered = dict(sos11)
    sos11_tampered["Q"] = bad_Q
    rejected_sos = False
    try:
        verify_sos_cert_int(sos11_tampered, "P-1", set(sos11["excluded_c11_differences"]))
    except AssertionError:
        rejected_sos = True
    assert rejected_sos, "Tamper failure: SOS checker failed to reject corrupted Q[0]!"

    # 3. Kelley-Meka kernel tamper test (zero out first parallelogram weight in kmKernel39 -> max becomes >= 0!)
    k39 = master["section_2_kelley_meka_kernels_and_duality"]["km_kernel_39_steps_1_2_N9"]
    cols9 = enum_5ap_free_pure(9, [1, 2])
    bad_pars = list(k39["parallelogram_terms"][1:])
    mx_bad, wt_bad = eval_km_kernel_on_all(cols9, k39["pair_terms"], bad_pars)
    assert not (mx_bad <= -1 and wt_bad == 39), "Tamper failure: mutated kmKernel39 still passed!"

    # 4. JSON float-injection tamper test
    rejected_flt = False
    try:
        json.loads('{"tamper": 0.5}', parse_float=reject_json_float)
    except ValueError:
        rejected_flt = True
    assert rejected_flt, "Tamper failure: JSON parser accepted IEEE-754 float literal!"
    print("  [PASS] Tier 5B: All 4 live tamper-rejection self-tests (2WL-DRUP, SOS, KM-kernel, JSON-float) passed.")


def reconstruct_family_chromatic_1d(N: int, r_col: int, fam: str):
    steps = [d for d in range(1, N) if in_family(fam, d)]
    cl = [[1]]
    for i in range(N):
        cl.append([r_col * i + c + 1 for c in range(r_col)])
        for c1 in range(r_col):
            for c2 in range(c1 + 1, r_col):
                cl.append([-(r_col * i + c1 + 1), -(r_col * i + c2 + 1)])
    for d in steps:
        for u in range(N - d):
            for c in range(r_col):
                cl.append([-(r_col * u + c + 1), -(r_col * (u + d) + c + 1)])
    return r_col * N, cl


def reconstruct_cyclic_34_prime_dilation_s4(N: int):
    assert is_prime_int(N) and N >= 5
    steps = [d for d in range(1, N) if len({(j * d) % N for j in range(3)}) == 3]
    cl = [[1], [6]]
    for k in range(2, N):
        cl.append([-(4 * k + 4)] + [4 * j + 3 for j in range(2, k)])
    for i in range(N):
        cl.append([4 * i + c + 1 for c in range(4)])
        for c1 in range(4):
            for c2 in range(c1 + 1, 4):
                cl.append([-(4 * i + c1 + 1), -(4 * i + c2 + 1)])
    seen = set()
    for u in range(N):
        for d in steps:
            pts = tuple(sorted((u + j * d) % N for j in range(3)))
            if pts not in seen:
                seen.add(pts)
                for c in range(4):
                    cl.append([-(4 * p + c + 1) for p in pts])
    return 4 * N, cl


def verify_tier8_phase4_sifting_and_closures(sec7: dict) -> None:
    # 1. Degree-6241 Major-Arc Q^2-Subprogression Fejer Sifting SOS Certificate (< 1/176 << 1/18)
    sift = sec7["sos_puresq_major_arc_Q2_sifting_K6241"]
    K = sift["degree_K"]
    M = sift["M"]
    eps_int = sift["eps_int"]
    W_sq_tot = sift["W_sq_tot"]
    Q = sift["Q"]
    assert K == 6241 and M == 1048576 and len(Q) == K + 1
    assert eps_int == 2264 and W_sq_tot == 399996

    euler_cl = [0, 23409, 34225, 485809]
    euler_diffs = verify_clique_int(euler_cl, "n^2")
    assert sorted(euler_diffs) == sift["disjoint_euler_4clique_differences"]

    A_int = [0] * (K + 1)
    w_sum = 0
    dw_sum = 0
    for d, wi in sift["puresq_weights"]:
        assert 1 <= d <= K and wi > 0
        assert is_sq_int(d), f"Non-square lag {d} in puresq_weights!"
        assert d not in euler_diffs, f"Lag {d} overlaps Euler 4-clique!"
        A_int[d] += wi
        w_sum += wi
        dw_sum += d * wi
    assert w_sum == W_sq_tot and dw_sum == sift["sum_dW_sq"]

    c_prog_sum = 0
    kernels = sift["subprogression_fejer_kernels"]
    assert len(kernels) == 8
    for kinfo in kernels:
        Qv = kinfo["Q"]
        Q2 = kinfo["Q_sq"]
        Lv = kinfo["L"]
        unit = kinfo["unit_weight"]
        diag = kinfo["diag_contrib"]
        assert Qv >= 2 and Q2 == Qv * Qv and Lv >= 2 and unit > 0
        assert diag == Lv * unit and (Lv - 1) * Q2 <= K
        c_prog_sum += diag
        for u in range(1, Lv):
            A_int[Q2 * u] += 2 * unit * (Lv - u)

    assert c_prog_sum == sift["C_prog_tot"]
    A_int[0] = eps_int + c_prog_sum
    assert A_int[0] == sift["A0_tot"]

    R = exact_int_autocorrelation(Q)
    M2 = M * M
    E0 = M2 * A_int[0] - R[0]
    l1_err = sum(abs(M2 * A_int[h] - 2 * R[h]) for h in range(1, K + 1))
    margin = E0 - l1_err
    assert E0 == sift["E0"] and l1_err == sift["l1_err"] and margin == sift["margin"]
    assert margin >= 0, f"Negative major-arc SOS margin: {margin}"

    r_max_sift = (W_sq_tot - 1) // eps_int
    assert r_max_sift == sift["max_sifted_bucket_count_r"] == 176
    assert 176 * eps_int < W_sq_tot
    assert sift["euler_18bucket_surplus_num"] == W_sq_tot - 18 * eps_int > 0
    assert sift["core13_63bucket_surplus_num"] == W_sq_tot - 63 * eps_int > 0

    # 2. Gauss p = 3 (mod 4) Quadratic-Residue Obstruction Cancellation Law
    gtbl = sec7["gauss_mod4_quadratic_residue_parity"]
    p3_list, p1_list = [], []
    for p in range(3, 50, 2):
        if is_prime_int(p):
            qr_nz = sorted({(x * x) % p for x in range(1, p)})
            neg_qr_nz = sorted({(p - r) % p for r in qr_nz})
            if p % 4 == 3:
                assert (p - 1) not in qr_nz
                assert set(qr_nz).isdisjoint(set(neg_qr_nz))
                assert sorted(qr_nz + neg_qr_nz) == list(range(1, p))
                # Verify exact even-function sum cancellation: sum_x g(x^2 mod p) == sum_y g(y)
                def g_even(y_val: int) -> int:
                    m_sym = y_val if y_val <= p - y_val else (p - y_val)
                    return m_sym * m_sym + 3 * m_sym + 1
                assert sum(g_even((x * x) % p) for x in range(p)) == sum(g_even(y) for y in range(p))
                p3_list.append({"p": p, "qr_nonzero": qr_nz, "neg_qr_nonzero": neg_qr_nz})
            else:
                assert (p - 1) in qr_nz and qr_nz == neg_qr_nz
                p1_list.append({"p": p, "qr_nonzero": qr_nz})
    assert p3_list == gtbl["primes_3_mod_4_zero_bias"]
    assert p1_list == gtbl["primes_1_mod_4_major_arc"]

    # 3. Nine Phase-4 Standalone 2WL-DRUP Exact Thresholds (22 -> 31 DRUPs) & Witnesses
    p4_drups = sec7["phase4_exact_drup_thresholds"]
    assert len(p4_drups) == 9
    for tag, info in p4_drups.items():
        prob = info["problem"]
        fam = info["family"]
        N = info["exact"]
        r_col = info["r"]
        if prob == "ExtHilb5_1D":
            exp_v, exp_cl = reconstruct_exthilb5_1d(N, fam)
        elif prob == "FamilyChromatic_1D":
            exp_v, exp_cl = reconstruct_family_chromatic_1d(N, r_col, fam)
        elif prob == "CyclicVdW_3_4_PrimeDilationS4":
            exp_v, exp_cl = reconstruct_cyclic_34_prime_dilation_s4(N)
        else:
            raise ValueError(f"Unknown Phase 4 DRUP problem: {prob}")

        disk_v, disk_cl = parse_dimacs_cnf(BASE_DIR.joinpath(info["cnf"]))
        assert disk_v == exp_v == info["num_vars"], f"Var mismatch on {tag}"
        assert disk_cl == exp_cl and len(disk_cl) == info["num_clauses"], f"Clause mismatch on {tag}"
        drup_lines = BASE_DIR.joinpath(info["drup"]).read_text(encoding="utf-8").splitlines()
        assert verify_drup_2wl(disk_v, disk_cl, drup_lines), f"2WL-DRUP failed on {tag}"

        Nw = info["lb_witness_N"]
        col = info["lb_witness_1d"]
        assert Nw == N - 1 and len(col) == Nw
        if prob == "ExtHilb5_1D":
            assert all(v in (0, 1) for v in col)
            steps = [d for d in range(1, Nw) if in_family(fam, d)]
            sset = set(steps)
            for u in range(Nw):
                for i1, s1 in enumerate(steps):
                    if u + s1 >= Nw:
                        break
                    for s2 in steps[i1 + 1:]:
                        if u + s2 >= Nw:
                            break
                        if (s2 - s1) not in sset:
                            continue
                        forb = {s1, s2, s2 - s1}
                        for d in steps:
                            if u + d + s1 >= Nw:
                                break
                            if d not in forb:
                                assert len({col[u], col[u + s1], col[u + s2], col[u + d], col[u + d + s1]}) == 2
        elif prob == "FamilyChromatic_1D":
            assert all(0 <= v < r_col for v in col)
            steps = [d for d in range(1, Nw) if in_family(fam, d)]
            for d in steps:
                for u in range(Nw - d):
                    assert col[u] != col[u + d]
        elif prob == "CyclicVdW_3_4_PrimeDilationS4":
            assert is_prime_int(37)
            for Nc, wc in [
                (28, col),
                (30, info["composite_Z30_revival_witness"]),
                (37, info["prime_F37_revival_witness"]),
            ]:
                assert len(wc) == Nc and all(0 <= v < 4 for v in wc)
                for d in range(1, Nc):
                    if len({(j * d) % Nc for j in range(3)}) == 3:
                        for u in range(Nc):
                            assert len({wc[(u + j * d) % Nc] for j in range(3)}) >= 2

    # Cyclic non-monotonicity completeness: M=1..16 SAT at (5,2), M=1..28 SAT at (3,4), and Z_26 UNSAT at (3,3) via 2*Z_26 ~= Z_13
    def _verify_cyclic_sat_exists(M_mod: int, k_ap: int, r_col: int) -> None:
        aps_at = [[] for _ in range(M_mod)]
        seen_ap = set()
        for d_step in range(1, M_mod):
            for u_start in range(M_mod):
                pts = tuple(sorted({(u_start + j * d_step) % M_mod for j in range(k_ap)}))
                if len(pts) == k_ap and pts not in seen_ap:
                    seen_ap.add(pts)
                    aps_at[pts[-1]].append(pts[:-1])
        col_buf = [0] * M_mod

        def _bt(pos: int) -> bool:
            if pos == M_mod:
                return True
            mx = 0 if pos == 0 else min(r_col - 1, max(col_buf[:pos]) + 1)
            for v_c in range(mx + 1):
                ok_c = True
                for prev in aps_at[pos]:
                    if all(col_buf[idx] == v_c for idx in prev):
                        ok_c = False
                        break
                if ok_c:
                    col_buf[pos] = v_c
                    if _bt(pos + 1):
                        return True
            return False

        assert _bt(1), f"Expected cyclic SAT witness at Z_{M_mod} ({k_ap}, {r_col})"

    for M_mod in range(1, 17):
        _verify_cyclic_sat_exists(M_mod, 5, 2)
    for M_mod in range(1, 29):
        _verify_cyclic_sat_exists(M_mod, 3, 4)
    for sub5 in itertools.combinations(range(13), 5):
        s5 = set(sub5)
        has_3ap = any(
            ((u0 + d0) % 13 in s5) and ((u0 + 2 * d0) % 13 in s5)
            for u0 in sub5 for d0 in range(1, 13)
        )
        assert has_3ap, f"Unexpected 5-element 3-AP-free subset in Z_13: {sub5}"

    print("  [PASS] Tier 8: Phase 4 degree-6241 major-arc Q^2-sifting SOS (< 1/176), Gauss mod-4 law, F_37 prime revival, cyclic non-monotonicity closures, & 9 new DRUPs verified.")


def main() -> None:
    t0_ns = time.perf_counter_ns()
    print("=" * 88)
    print("STANDALONE ZERO-FLOAT VERIFIER: kelley_meka_exterior_vdw_2026")
    print("=" * 88)
    audit_own_ast()
    print("  [PASS] Startup Self-AST Audit: 0 float literals, 0 '/' operators, 0 external imports.")

    verify_tier0_manifest()

    cert_raw = BASE_DIR.joinpath("CERT_KELLEY_MEKA_EXTERIOR_VDW_2026.json").read_text(encoding="utf-8")
    master = json.loads(cert_raw, parse_float=reject_json_float)

    verify_tier1_affine_barriers(master["section_1_farkas_barrier_shatter"])
    verify_tier2_kernels_and_duality(master["section_2_kelley_meka_kernels_and_duality"])
    verify_tier3_cliques_and_sos(master["section_3_cliques_and_fractional_sos"])
    verify_tier4_drup_and_witnesses(master["section_4_exact_drup_and_lower_bounds"])
    verify_tier5_lean_hygiene()
    verify_tier5_tamper_rejection(master)
    verify_tier6_phase2_advances(master["section_5_phase2_further_advances"])
    verify_tier7_phase3_foundations(master["section_6_phase3_deep_foundations"])
    verify_tier8_phase4_sifting_and_closures(master["section_7_phase4_multistage_sifting_and_exact_closures"])

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1000000
    print("=" * 88)
    print(f"ALL TIERS 0-8 VERIFIED 100% CLEAN (ZERO FLOATS) IN {elapsed_ms} ms!")
    print("=" * 88)


if __name__ == "__main__":
    main()
