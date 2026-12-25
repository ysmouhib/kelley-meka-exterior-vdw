# Kelley–Meka Exterior van der Waerden Suite (`(k - 2)(r - 1) >= 3`)

[![CI](https://github.com/ysmouhib/kelley-meka-exterior-vdw/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ysmouhib/kelley-meka-exterior-vdw/actions/workflows/ci.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%28Zero%20sorry%29-blue.svg)](lean-toolchain)
[![Verifier](https://img.shields.io/badge/verifier-Python%203.11%2B%20stdlib%20zero--float-brightgreen.svg)](verify_all.py)
[![Manifest](https://img.shields.io/badge/manifest-69%20SHA--256%20files-007ec6.svg)](manifest.json)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25538918-007ec6.svg)](https://doi.org/10.5281/zenodo.25538918)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Author:** Younes Mouhib (Independent Researcher · `ysmouhib@gmail.com`)  
**Companion Interior-Regime Archive:** [`ysmouhib/poly-vdw-upper-bounds`](https://github.com/ysmouhib/poly-vdw-upper-bounds) ([`10.5281/zenodo.25449355`](https://doi.org/10.5281/zenodo.25449355)) · **Cyclic/Exact Archive:** [`ysmouhib/vdw-exact-research`](https://github.com/ysmouhib/vdw-exact-research) ([`10.5281/zenodo.24861906`](https://doi.org/10.5281/zenodo.24861906))

Self-contained, zero-float, kernel-verified formalization (`KelleyMekaExteriorVdw2026.lean`: `13,891` lines, `77` exported theorems, `1,340` `.thmInfo` declarations) and certificate suite (`31` standalone 2WL-DRUP proofs totaling `~1.29M` lines + `4` big-integer Kronecker Fejér–Riesz SOS certificates) shattering the quadratic pair-correlation barrier $(k - 2)(r - 1) \le 2$ across exterior regimes $(5, 2)$, $(6, 2)$, $(4, 3)$, $(3, 4)$, and $(3, 5)$.

![Kelley-Meka Exterior VdW Architecture](illustrations/00_overview.svg)

---

## At-a-Glance Headline Results

| Mathematical Pillar | Certified Result / Bound | Prior / Companion Baseline | Verification Tier | Pointer |
| :--- | :--- | :--- | :--- | :--- |
| **Pure-Integer Gowers $U^2 / U^3$ & All-Prime $(3, p)$** | Exact `-1` law for all primes $p \ge 2$; sharp const-1 $U^2 \implies \Lambda_3$ & $U^3 \implies \Lambda_4$ GCS; $(6,2)$ $\mathsf{U}^{2,2}$ (`+1/17`) vs skew (`-13/1803`) | Qualitative / Mathlib partial | **Tier 1** (`Init`-only Lean) + **Tier 3** | `#32, #37–#38, #48–#56` |
| **2-Color Pure Squares $\{n^2\}$** | **$R_{\{n^2\}}(2) \le 221{,}846$** (`17.3×` sharper) & **$H_{\{n^2\}}(2,2) \le 221{,}871$** (`82.9×` sharper; exact DRUP `= 129`) | `poly-vdw-upper-bounds` (`3,838,974` / `18,387,611`) | **Tier 1** + **Tier 3** (`K=14,161` SOS) | `#14, #71` + Tier 6 |
| **3-Color Pure-Square Major-Arc $Q^2$ Sifting** | **$\varepsilon / W_{\mathrm{sq}} = 566/99{,}999 < 1/176 \ll 1/18$** (`K = 6,241`, disjoint from Euler's 4-clique `485,809`) + Gauss $p \equiv 3 \pmod 4$ cancellation + $T$-round termination | Single-stage floor `~1/5 > 1/18` | **Tier 1** + **Tier 3** (`K=6,241` SOS) | `#63–#70, #72` + Tier 8 |
| **Boundary-Free Compact Cyclic Escapes** | $`\mathbb{Z}_{15}`$ `(5,2)` `-1/15` & `-1/95`; $`\mathbb{Z}_7`$ `(3,4)` `-1/63`; $`\mathbb{Z}_9`$ `(4,3)` synergistic `-7/1126`; $`\mathbb{Z}_{11}`$ `(4,3)` pure `PottsProd` `-10/737` | Pair $`U^2`$ sealed $`\ge +1/21..+2/11`$ | **Tier 1** (duals) + **Tier 3** (primals) | `#39–#42, #57–#60, #75` |
| **Cyclic Extinctions & Prime $\mathbb{F}_{37}$ Revival** | **$W_{\mathrm{cyc}}^{\min}(3,4) = 29$** (`560k` DRUP) vs **prime $\mathbb{F}_{37}$ SAT**; $W_{\mathrm{cyc}}^{\min}(5,2)=17$; $W_c(3,3)=25$ (1st DRUP + Lean); $W_c(4,2)=34$ (1st Lean) | Irawan `2509.14595` (`34`); `vdw-exact-research` (`W_c(3,4)=75`, `W_c(5,2)=177`, `W_c(3,3)=25`) | **Tier 1** + **Tier 3** (2WL-DRUP) | `#43–#44, #61–#62, #73–#74` |
| **Explicit $`(4, 3)`$ & $`(5, 2)`$ Polynomial Thresholds** | $`R_D(3) \le 101..437`$; $`H_D(2,3) \le 828..5{,}074`$; $`\mathrm{ExtHilb5}_D(2) = \{18, 24, 34, 42\}`$; $`\mathrm{ExtPar5}_D(2) = \{11, 19\}`$; $`T_{\{n^2\}}(2)=685`$ | First explicit finite bounds & exact values | **Tier 1** + **Tier 3** (2WL-DRUP) | `#15–#30` + Tiers 4, 6–8 |
| **Surjective Sparse Gallai Inversions & 1D Chromatic** | $`\mathrm{GR}_{\{n^2\}}(3,4) = 57 > 51 = \mathrm{GR}_{\{n^2\}}(3,5)`$; $`W_{\{a^2+b^2\}}(2,3..4)=10,11`$; $`W_{\{a^2+3b^2\}}=W_{\mathbb{P}-1}(2,3..4)=7,17`$ | Canakci et al. `2312.01159` ($`W_{\{n^2\}}(2,4)=58`$); Si `2610.30711` | **Tier 1** (`0 < d` guarded) + **Tier 3** | `#76–#77` + Tiers 7–8 |

> [!NOTE]
> **Notation & Scope Box:**
> - **Parameter Order `(k, r)` (Length-First, Colors-Second):** Throughout this repository and companion `poly-vdw-upper-bounds`, $W_D(k, r)$ denotes the threshold for monochromatic $k$-term arithmetic progressions with step $d \in D$ in $r$-colorings (contrasting with colors-first $W(r, k)$ in `hj-vdw-reproducibility` and `vdw-exact-research`).
> - **Cyclic Thresholds ($`W_{\mathrm{cyc}}^{\min}`$ vs. Burkert–Johnson $`W_c = W_{\mathrm{cyc}}^{\max}`$):** Because cyclic van der Waerden avoidance on $`\mathbb{Z}_M`$ is non-monotone in $`M`$, $`W_{\mathrm{cyc}}^{\min}(k, r) := \min\{M : \mathbb{Z}_M \text{ is UNSAT}\}`$ denotes the *first* UNSAT modulus, whereas $`W_c(k, r) = W_{\mathrm{cyc}}^{\max}(k, r) := \min\{M_0 : \forall M \ge M_0, \mathbb{Z}_M \text{ is UNSAT}\}`$ denotes the *eventual* threshold. Thus $`W_{\mathrm{cyc}}^{\min}(3, 4) = 29`$ with prime $`\mathbb{F}_{37}`$ revival (`37 < 75`) is 100% consistent with $`W_c(3, 4) = 75`$ (and $`W_c(5, 2) = 177`$) archived in [`vdw-exact-research`](https://github.com/ysmouhib/vdw-exact-research).
> - **Configuration Symbols:** $`R_D(r)`$ = 2D $`D`$-step rectangles; $`H_D(2, r)`$ = 1D 2-step Hilbert cubes $`\{u, u+d_1, u+d_2, u+d_1+d_2\}`$; $`\mathrm{ExtPar5}_D(2)`$ / $`\mathrm{ExtHilb5}_D(2)`$ = 2D/1D 5-point exterior configurations; $`T_{\{n^2\}}(2)`$ = 2-color pure-square triangles; $`\mathrm{GR}_D(k, r)`$ = surjective $`r`$-color Gallai threshold forbidding both monochromatic and $`\min(k, r)`$-colored rainbow $`D`$-step $`k`$-APs.
> - **Single-Stage vs. Multi-Stage Pure Squares:** $R_{\{n^2\}}(2) \le 221{,}846$ and $H_{\{n^2\}}(2, 2) \le 221{,}871$ are concrete 1-stage integer bounds (tightening `poly-vdw-upper-bounds`'s `3,838,974` and `18,387,611`, while the exact 2WL-DRUP Hilbert threshold is `129` and $R_{\{n^2\}}(2) \ge 32$). For 3-color $R_{\{n^2\}}(3)$ and $H_{\{n^2\}}(2, 3)$, this repository certifies the 18-bucket Euler reduction, the `< 1/176 << 1/18` major-arc $Q^2$-density-increment trigger (`K = 6,241`), and $T$-round termination in Lean 4 without claiming a single unrolled closed-form tower integer $N_0$.

---

## 60-Second Quickstart

```bash
git clone --depth 1 https://github.com/ysmouhib/kelley-meka-exterior-vdw.git
cd kelley-meka-exterior-vdw

# 1. Fast AST, LF/SHA-256 manifest, Lean static lint, & live tamper-rejection unit tests (~1s)
python3 -m unittest discover -s tests -v

# 2. Pure-kernel Lean 4.35.0 build & dynamic Lean.collectAxioms audit (~3 min, zero Mathlib)
python3 audit_lean_axioms.py

# 3. Full standalone zero-float replay across Tiers 0-8 & all 31 2WL-DRUP proofs (~31 min in CPython)
python3 verify_all.py
```

---

## 5-Tier Verification Architecture

| Tier | Standard | Scope in This Repository |
| :--- | :--- | :--- |
| **Tier 1** | **Pure Lean `4.35.0` Kernel (`Init`-only)** | `KelleyMekaExteriorVdw2026.lean` (`13,891` lines, `77` exported theorems, **`1,340` `.thmInfo` decls**: `244` `[]`, `1,096` standard, `0 sorryAx`, `0 native_decide`, `0` custom axioms). Includes `0 < d`-guarded exact 1D chromatic theorems `#76–#77`, Gowers $U^2/U^3$ GCS, major-arc $Q^2$ increment & $T$-round termination, Gauss $p \equiv 3 \pmod 4$ law, and cyclic dual/revival proofs. |
| **Tier 2** | Lean `native_decide` | **Unused (`0` declarations).** |
| **Tier 3** | **Zero-Float Exact Python `int` + 2WL-DRUP** | AST-self-audited stdlib verifier (`0` float literals, `0` `/`, `0` external deps) auditing `69` LF-clean SHA-256 manifest files, `CERT_KELLEY_MEKA_EXTERIOR_VDW_2026.json` (`844.1 KiB` / `864.3 KB`), `4` Kronecker SOS certificates, Euler `485,809` min-span exhaustion, cyclic non-monotonicity closures (`M=1..16`, `M=1..28`, `Z_{26}` via `2 Z_{26} \cong Z_{13}`), and all **`31` `.cnf`/`.drup` proofs** (`~1.29M` DRUP lines; largest file `< 28 MB` / `26.42 MiB`). |
| **Tier 4 / 5** | Solver-Assisted / Float-Only | **None (`0` solver-only claims, `0` floating-point artifacts).** |

See [`docs/BLUEPRINT.md`](docs/BLUEPRINT.md) for the complete dependency graph and claim-to-artifact ledger.

---

## Summary Tables

### A. Regime $(4, 3)$, Exact 1D Chromatic Thresholds, & Multi-Color Surjective Gallai

| Difference Family $D$ | 2D $R_D(3)$ | 1D $H_D(2, 3)$ | Exact 1D $W_D(2, 3)$ & $W_D(2, 4)$ | Exact $\mathrm{GR}_D(4, 3)$ | Exact $\mathrm{GR}_D(3, 4)$ vs $\mathrm{GR}_D(3, 5)$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **$\{a^2 + 2b^2\}$** | $[28,\; \mathbf{101}]$ | $[61,\; \mathbf{984}]$ | $W_D(2,3)=4,\; W_D(2,4)=8$ | **$= 8$** (`257` DRUP) | **$\mathrm{GR}_D(3, 4) = 9$** ($r=5$ empty $\forall N$) |
| **$\{a^2 + b^2\}$** | $[21,\; \mathbf{163}]$ | $[86,\; \mathbf{828}]$ | **$W_D(2,3)=10,\; W_D(2,4)=11$** (`#76` + DRUP) | **$= 8$** (`257` DRUP) | **$\mathrm{GR}_D(3, 4) = 22 > 21 = \mathrm{GR}_D(3, 5)$** |
| **$\mathbb{P} - 1$** | $[28,\; \mathbf{197}]$ | $[91,\; \mathbf{5{,}074}]$ | **$W_D(2,3)=7,\; W_D(2,4)=17$** (`#77` + DRUP) | **$= 8$** (`257` DRUP) | **$\mathrm{GR}_D(3, 4) = 24 > 21 = \mathrm{GR}_D(3, 5)$** |
| **$\{a^2 + 3b^2\}$** | $[26,\; \mathbf{437}]$ | $[71,\; \mathbf{957}]$ | **$W_D(2,3)=7,\; W_D(2,4)=17$** (`#77` + DRUP) | **$= 54$** (`35,036` DRUP) | **$\mathrm{GR}_D(3, 4) = 11$** ($r=5$ empty $\forall N$) |
| **$\{n^2\}$** | 2-col $[32, \mathbf{221{,}846}]$; 3-col 18-bkt sifted (`< 1/176`) | 2-col SOS $\le \mathbf{221{,}871}$ (exact DRUP `= 129`); Euler min-span `485,809` | **$W_D(2,3)=29,\; W_D(2,4)=58$** (DRUP) | $> 249$ ($N \ge 5$) | **$\mathrm{GR}_D(3, 4) = 57 > 51 = \mathrm{GR}_D(3, 5)$** |

### B. Regime $(5, 2)$ — Complete 1D $\mathrm{ExtHilb5}_D(2)$, 2D $\mathrm{ExtPar5}_D(2)$, & Cyclic Thresholds

| Difference Family $D$ | 2D $\mathrm{ExtPar5}_D(2)$ | 1D $\mathrm{ExtHilb5}_D(2)$ | Additional Exact 2WL-DRUP / Lean Thresholds | 1D $W_D(5, 2)$ LB |
| :--- | :---: | :---: | :---: | :---: |
| **$\{a^2 + 2b^2\}$** | **$= 11$** (Lean $\le 1{,}490$) | **$= 18$** (Lean $\le 1{,}112$) | — | $\ge 181$ |
| **$\{a^2 + b^2\}$** | **$= 19$** (Lean $\le 891$) | **$= 24$** (Lean $\le 988$) | — | $\ge 181$ |
| **$\mathbb{P} - 1$** | $\le \mathbf{4{,}878}$ | **$= 34$** (`940` DRUP; Lean $\le 5{,}074$) | $\chi(G(\mathbb{Z}, \mathbb{P}-1)) \ge \mathbf{23}$ (SOS `K = 1,800`) | $\ge 261$ |
| **$\{a^2 + 3b^2\}$** | $\le \mathbf{1{,}982}$ | **$= 42$** (`1,804` DRUP; Lean $\le 2{,}082$) | — | $\ge 261$ |
| **$`\{n^2\}`$ & Cyclic $`\mathbb{Z}_N`$** | $`\mathbb{Z}_{15}`$ cyclic `-1/95` | `[0..16]` interval `-1/103` | **$`T_{\{n^2\}}(2)=685`$**; **$`W_{\mathrm{cyc}}^{\min}(3,4)=29`$** ($`\mathbb{F}_{37}`$ SAT); **$`W_{\mathrm{cyc}}^{\min}(5,2)=17`$**; **$`W_c(3,3)=25`$**; **$`W_c(4,2)=34`$** | $`\ge 621`$ |

---

<details>
<summary><strong>Lean 4.35.0 Theorem Index (77 Exported Theorems · 1,340 .thmInfo Decls in KelleyMekaExteriorVdw2026.lean)</strong></summary>

| # | Theorem Identifiers | Scope |
| :---: | :--- | :--- |
| 1–6 | `universal_exact_equality_5_2`, `pairwise_indep_5_2_forces_neg_deg4`, `period5_seals_u2_arbitrary_N`, `universal_z3_exact_equality_4_3`, `period5_00012_seals_puresq_potts3_at_one_fifth`, `universal_klein4_exact_equality_3_4` | Exact `-1` affine-group laws at $(5,2), (4,3), (3,4)$ & period-5 seals |
| 7–14 | `kelley_meka_5ap_parallelogram_kernel_neg`, `kmKernel39_minimax_optimal_neg_one_39th`, `kelley_meka_puresq_1_4_kernel103_neg`, `sliding_window_sos_general`, `fejer_l1_dominance_any_int`, `difference_convolution_parallelogram_sos_nonneg`, `z3_difference_parallelogram_potts_sos_nonneg`, `fractional_bucket_centered_sos_bound` | `-1/39` & `-1/103` KM escapes, Gram SOS, $\ell_1$-dominance, global parallelogram SOS |
| 15–31 | `k11_11_3col_zarankiewicz`, `k13_7_3col_zarankiewicz`, `k15_7_2col_k23_zarankiewicz`, `rect_3col_*` (`4`), `hilbert_3col_*` (`3`), `extPar5_2d_*` (`3`), `extHilb5_1d_*` (`3`), `euler_pure_square_4clique_valid` | Zarankiewicz secants, 13 concrete $`(4,3)`$/$`(5,2)`$ bounds, Euler's 4-clique |
| 32–38 | `universal_prime_field_exact_equality_3_p`, `universal_f5_exact_equality_3_5`, `universal_f7_exact_equality_3_7`, `degree4_nonpos_on_nonmono_6_2`, `degree4_breaks_at_7_2_period7`, `six_ap_parallelogram_only_sealed_at_one_17th`, `six_ap_skew_deg4_kernel_neg` | Parametric $(3, p)$ law ($\forall p$ prime), Gowers parity $(6,2)$ vs $(7,2)$, `U^{2,2}` vs skew |
| 39–47 | `cyclic_Z15_*` (`4`), `cyclic_vdw_Z17_5_2_unsat`, `cyclic_vdw_Z18_5_2_sat_witness`, `subspace_2col_10ensemble_seals_4_3_u2_and_z3par4_arbitrary_N`, `balanced_4_3_shatters_potts_barrier_neg_one_eighth`, `puresq_13vert_21edge_not_3colorable` | Compact $`\mathbb{Z}_{15}`$ escapes, $`W_{\mathrm{cyc}}^{\min}(5,2)=17`$, $`\{0,1\}`$ trap, 13-vertex 4-chromatic core |
| 48–56 | `sumFinInt_cauchy_schwarz_lagrange`, `gowers_u2_*` (`2`), `gowers_u3_*` (`2`), `kelley_meka_popular_difference_dichotomy`, `puresq_Q2_subprogression_homogeneity_and_bhatia_davis_increment`, `potts_product_parallelogram_global_sos_nonneg`, `general_r_color_balanced_potts_shatter` | Constant-1 pure-integer Gowers $U^2 \implies \Lambda_3$ & $U^3 \implies \Lambda_4$ GCS, Potts-product SOS |
| 57–62 | `cyclic_3_4_Z7_*` (`2`), `cyclic_4_3_Z9_*` (`2`), `cyclic_vdw_3_3_Z11_unsat_and_Z24_max_survivor`, `cyclic_vdw_4_2_Z13_unsat_and_Z33_final_revival` | Compact $\mathbb{Z}_7$ (`-1/63`) & $\mathbb{Z}_9$ (`-7/1126`) escapes; cyclic $(3,3)$ & $(4,2)$ |
| 63–72 | `centered_indep_lag_exact_neg_deficit`, `subprogression_padded_fejer_window_exact_sos`, `bhatia_davis_shifted_mean_variance_forces_pos_max`, `major_arc_fejer_sifting_sos_forces_Q2_density_increment`, `multi_round_*` (`2`), `quadratic_gauss_even_sum_mod_3_mod_4_prime`, `puresq_5cycle_independence_cap_two_fifths`, `pythagorean_3clique_*`, `euler_4clique_*` | Major-arc $Q^2$ Fejér sifting, $T$-round termination, Gauss $3 \bmod 4$ law, 6- & 18-bucket reductions |
| 73–77 | `prime_cyclic_34_dilation_s4_canonical_reduction`, `cyclic_vdw_3_4_F37_prime_revival_witness`, `cyclic_4_3_Z11_subspace_and_z3par_traps_vs_pottsprod_dual`, `exact_1d_chromatic_sum2sq_3_eq_10_and_4_eq_11`, `exact_1d_chromatic_eisenstein_and_pm1_eq_7_and_17` | $`\mathbb{F}_p^\times \times S_4`$ reduction, prime $`\mathbb{F}_{37}`$ revival, $`\mathbb{Z}_{11}`$ `-10/737`, `0 < d`-guarded exact 1D chromatic closures |

</details>

---

## Scholarly Attribution & License

- **Kelley–Meka, Gowers Uniformity & Polynomial Szemerédi:** Builds on Gowers (1998, 2001), Wolf (2010), Saad & Wolf (2017), Prendiville (2017), Peluse (2020), Kelley & Meka (2023), Kravitz, Kuca, & Leng (`arXiv:2407.08637`), and Leng & Milićević (`arXiv:2612.23392`).
- **Classical Pure-Square 4-Clique & 1D Polynomial Chromatic Thresholds:** Euler's pure-square 4-clique `[0, 23409, 34225, 485809]` traces to Mengoli (1672) / Euler (1770; OEIS A389147). $W_{\{n^2\}}(2, 4) = 58$ was first determined via parallel SAT solving by Canakci, Christenson, Fleischman, Gasarch, McNabb, & Smolyak (`arXiv:2312.01159`; see also Kumthekar, Gasarch, Regli, & Whitehouse `arXiv:2611.14913`).
- **Cyclic & Surjective Gallai–vdW Context:** Builds on Burkert & Johnson (2011), Liber (`arXiv:2509.07926`), Irawan (`arXiv:2509.14595`, who determined $`W_c(4, 2) = 34`$), Mao, Ozeki, Robertson, & Wang (2023), Si (`arXiv:2610.30711`), and our companion archive [`vdw-exact-research`](https://github.com/ysmouhib/vdw-exact-research) (`W_c(3, 4) = 75`, `W_c(5, 2) = 177`, `W_c(3, 3) = 25`), providing here the first standalone `2WL-DRUP` proof for `Z_{25}` and pure-kernel Lean 4 proofs for `Z_{11}/Z_{24}` and `Z_{13}/Z_{33}` alongside newly determined $`W_{\mathrm{cyc}}^{\min}(3, 4) = 29`$ (with prime $`\mathbb{F}_{37}`$ revival) and $`W_{\mathrm{cyc}}^{\min}(5, 2) = 17`$.
- **License & Citation:** Released under the [MIT License](LICENSE). Zenodo Concept DOI: [`10.5281/zenodo.25538918`](https://doi.org/10.5281/zenodo.25538918) (`v1.0.0` DOI: [`10.5281/zenodo.25538919`](https://doi.org/10.5281/zenodo.25538919)). Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json).
