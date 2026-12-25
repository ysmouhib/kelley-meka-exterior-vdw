# Blueprint & Claim-to-Artifact Map (`kelley-meka-exterior-vdw`)

## 1. Proof & Verification Architecture

```mermaid
flowchart TD
    A["Quadratic Pair-Correlation Regime: (k - 2)(r - 1) <= 2"] -->|"Gowers U^2 Controls 3-APs (Thms 48-50)"| B["Exterior Regimes: (k - 2)(r - 1) >= 3"]
    B --> C["Exact Affine-Group & All-Prime (3, p) Laws (Thms 1, 4, 6, 32-34)"]
    B --> D["Pure-Integer Gowers U^3 = Sum P_f^2 & 4-AP GCS (Thms 51-52)"]
    B --> S["Major-Arc Q^2-Subprogression Fejer Sifting (Thms 63-72)"]
    C --> E["Compact Cyclic Escapes: Z_15 (-1/15, -1/95), Z_7 (-1/63), Z_9 (-7/1126), Z_11 (-10/737)"]
    D --> E
    S --> S1["Gauss p = 3 mod 4 Cancellation (Thm 69) + Degree-6,241 SOS: 566/99999 < 1/176 << 1/18"]
    S1 --> S2["6-/18-Bucket Pythagorean & Euler Reductions + C_5 Cap + T-Round Termination"]
    E --> F["Prime F_37 Cyclic (3,4) Revival above W_cyc^min(3,4) = 29 (Thms 73-74 + 2WL-DRUP)"]
    S2 --> H["77 Pure-Kernel Lean 4.35.0 Theorems (1,340 .thmInfo) + 31 2WL-DRUPs + 4 Big-Int SOS Certs"]
    F --> H
```

## 2. Claim-to-Artifact Ledger

| Mathematical Claim | Lean 4 Declaration (`KelleyMekaExteriorVdw2026.lean`) | Certificate / Verifier Tier | Provenance Tier |
| :--- | :--- | :--- | :--- |
| **Affine-group `-1` laws & all-prime `(3, p)`** | `universal_exact_equality_5_2`, `universal_z3_exact_equality_4_3`, `universal_klein4_exact_equality_3_4`, `universal_prime_field_exact_equality_3_p` (`#1, #4, #6, #32–#34`) | `verify_tier1_affine_barriers` & `verify_tier6_phase2_advances` | **Tier 1** + **Tier 3** |
| **Pure-integer Gowers $U^2 \implies \Lambda_3$ & $U^3 \implies \Lambda_4$ GCS** | `sumFinInt_cauchy_schwarz_lagrange`, `gowers_u2_*`, `gowers_u3_*`, `potts_product_parallelogram_global_sos_nonneg` (`#48–#56`) | `verify_tier7_phase3_foundations` | **Tier 1** + **Tier 3** |
| **Compact cyclic escapes & minimax duals ($`\mathbb{Z}_{15}, \mathbb{Z}_7, \mathbb{Z}_9, \mathbb{Z}_{11}`$)** | `cyclic_Z15_*`, `cyclic_3_4_Z7_*`, `cyclic_4_3_Z9_*`, `cyclic_4_3_Z11_subspace_and_z3par_traps_vs_pottsprod_dual` (`#39–#42, #57–#60, #75`) | `verify_tier6`, `verify_tier7`, `verify_tier8` (incl. `7,458`-col primal check on $`\mathbb{Z}_{11}`$) | **Tier 1** + **Tier 3** |
| **$(6, 2)$ $\mathsf{U}^{2,2}$ (`+1/17`) vs skew-degree-4 (`-13/1803`)** | `six_ap_parallelogram_only_sealed_at_one_17th`, `six_ap_skew_deg4_kernel_neg` (`#37–#38`) | `verify_tier6_phase2_advances` (`888` cols) | **Tier 1** + **Tier 3** |
| **2-Color pure squares $R_{\{n^2\}}(2) \le 221{,}846$, $H_{\{n^2\}}(2, 2) \le 221{,}871$** | `pythagorean_3clique_reduces_2col_puresq_rect_and_hilbert_to_6col`, `fractional_bucket_centered_sos_bound` (`#14, #71`) | `K = 14,161` disjoint-`{9,16,25}` Kronecker SOS (`verify_tier6`) | **Tier 1** + **Tier 3** |
| **3-Color pure-square major-arc $Q^2$ sifting (`566/99999 < 1/176 << 1/18`)** | `centered_indep_lag_exact_neg_deficit`, `subprogression_padded_fejer_window_exact_sos`, `bhatia_davis_shifted_mean_variance_forces_pos_max`, `major_arc_fejer_sifting_sos_forces_Q2_density_increment`, `multi_round_*`, `quadratic_gauss_even_sum_mod_3_mod_4_prime`, `puresq_5cycle_independence_cap_two_fifths`, `euler_4clique_reduces_3col_puresq_rect_and_hilbert_to_18col` (`#63–#70, #72`) | `K = 6,241` major-arc Kronecker SOS + Euler `485,809` min-span exhaustion (`verify_tier7`, `verify_tier8`) — *note: certifies the 18-bucket trigger and* $`T`$-round *termination without claiming an unrolled tower integer* $`N_0`$ | **Tier 1** + **Tier 3** |
| **Explicit $(4, 3)$ / $(5, 2)$ polynomial & shifted-prime bounds (`13` bounds)** | `k11_11_3col_zarankiewicz`, `rect_3col_*`, `hilbert_3col_*`, `extPar5_2d_*`, `extHilb5_1d_*` (`#15–#30`) | `K = 1,800` shifted-prime SOS (`\chi \ge 23`) + `verify_tier3` | **Tier 1** + **Tier 3** |
| **Exact 1D chromatic closures (`0 < d` guarded)** | `exact_1d_chromatic_sum2sq_3_eq_10_and_4_eq_11`, `exact_1d_chromatic_eisenstein_and_pm1_eq_7_and_17` (`#76–#77`), `puresq_13vert_21edge_not_3colorable` (`#47`) | Standalone 2WL-DRUP cross-checks (`W_*_eq_*.cnf/.drup`) | **Tier 1** + **Tier 3** |
| **Prime $`\mathbb{F}_{37}`$ revival & $`W_{\mathrm{cyc}}^{\min}(3, 4) = 29`$ + `31` 2WL-DRUP thresholds** | `prime_cyclic_34_dilation_s4_canonical_reduction`, `cyclic_vdw_3_4_F37_prime_revival_witness`, `cyclic_vdw_Z17_5_2_unsat`, `cyclic_vdw_3_3_Z11_unsat_and_Z24_max_survivor`, `cyclic_vdw_4_2_Z13_unsat_and_Z33_final_revival` (`#43–#44, #61–#62, #73–#74`) | `31` `.cnf`/`.drup` pairs (`~1.29M` lines) + cyclic non-monotonicity closures (`M=1..16`, `M=1..28`, `Z_{26}` via `2 Z_{26} \cong Z_{13}`) | **Tier 1** + **Tier 3** |
