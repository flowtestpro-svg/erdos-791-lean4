# Unified Lean 4.37.0 Integration & Finite-Dominance Verification (`n ∈ [1, 10^{13}]`)

## 1. Single-Pipeline Lean 4.37.0 Build & Trust-Boundary Audit

- **Lean Toolchain & Mathlib Revision:** `leanprover/lean4:v4.37.0` (`mathlib` commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`).
- **Root Module (`Erdos791.lean`):** Imports `Erdos791.Basic`, `Erdos791.IntervalMath`, `Erdos791.PrimalBounds`, `Erdos791.StructuralTiling`, `Erdos791.IntermediateBridge`, `Erdos791.LaplaceSdpCore`, `Erdos791.LaplaceSdpTree` (transitively importing `Erdos791.CertLeaves.Chunk00` .. `Chunk29`), and `Erdos791.MainTheorem`.
- **Zero-Orphan & Zero-Shortcut Verification (`verify_axioms.py` -> `axiom_audit_report.json`):**
  - **Total `.lean` files in `lean/Erdos791`:** `39` (`39` reachable from `Erdos791.lean`, **`0` orphan `.lean` files**).
  - **Canonical `Basic.lean` SHA-256:** `b0f0bdc2bee1a8351dd1c64bb7ec5e3cea8676769bd9c890866093add39be589` (definitions unmodified; header comments updated to `[0, n]` terminology).
  - **Comment-stripped source scan:** `0` user-authored occurrences of `sorry`, `admit`, custom `axiom`, `sorryAx`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `unsafe`, `implemented_by`, `extern`, or `csimp`.
- **Fresh project `lake build` (`run_fresh_lake_build.py` -> `fresh_lake_build_report.json`):**
  - The project began with no compiled project artifacts. The pinned dependency cache was already populated.
  - **Exit code:** `0` (`39` `.olean` targets compiled).
  - **Compiler & Linter Warnings:** **`0`**.
  - **Elapsed wall-clock time:** `259.274 s`.
- **Automated `#print axioms` Verification (`verify_axioms.py`):**
  - Verified `182` public theorems and lemmas across `MainTheorem` (`46`), `StructuralTiling` (`33`), `IntermediateBridge` (`89`), `LaplaceSdpTree` (`3`), and foundational primitives in `Basic`, `IntervalMath`, `PrimalBounds`, and `LaplaceSdpCore`.
  - Every declaration depends exclusively on a subset of `[propext, Classical.choice, Quot.sound]`.

The module census counts 3,312 Mathlib and 297 other external modules. Lake reports 7,321 jobs. The environment audit checks 207 queries resolving to 206 different declarations, with one exported alias. The default runner writes live records under `.lake/verification` and requires `--update-reference` to refresh the archive.

---

## 2. Exported Headline Theorems in `Erdos791/MainTheorem.lean` (`namespace Erdos791`)

With certified parameters `P_new = 422,777`, `Q_new = 1,000,000` (`c_new = 0.422777 < 0.43233`), `N0_cutoff = 10,000,000`, `D_large_scaled = 9,780,000` (`d_large = 489 / 50 = 9.78 < 10`), and `d_unif = 122 ≤ 242`:

1. **Large-`n` Laplace-Fourier-SDP Bounds (`n ≥ 10,000,000`):**
   - `Erdos791.basis_upper_large_n` & `Erdos791.basis_upper_large_n_real`: `1,000,000 * n ≤ 422,777 * A.card ^ 2 + 9,780,000 * A.card`.
   - `Erdos791.n2Flat_upper_large_n` & `Erdos791.n2Flat_upper_large_n_real`: `1,000,000 * n2Flat k ≤ 422,777 * k ^ 2 + 9,780,000 * k` whenever `10,000,000 ≤ n2Flat k`.
2. **Intermediate Multi-Frequency Midpoint-Convexity Fourier Bounds (`k ≥ 1`):**
   - `Erdos791.basis_upper_intermediate` & `Erdos791.basis_upper_intermediate_real`: `5,000 * (n + 1) < 2,241 * A.card ^ 2 + 8,500 * A.card` (`n + 1 < 0.4482 * k^2 + 1.7 * k`).
   - `Erdos791.n2Flat_upper_intermediate` & `Erdos791.n2Flat_upper_intermediate_real`: `5,000 * (n2Flat k + 1) < 2,241 * k ^ 2 + 8,500 * k` for all `k ≥ 1`.
3. **Unconditional Uniform All-`k` Bounds (`K_join = 4,722`, `d_unif = 122`):**
   - `Erdos791.basis_upper_uniform`, `Erdos791.basis_card_upper_all_k`, `Erdos791.n2Flat_upper_all_k`, & `Erdos791.n2Flat_upper_real`:
     `1,000,000 * n2Flat k ≤ 422,777 * k ^ 2 + 122,000,000 * k` for all `k ≥ 1`.
4. **Minimal Basis Cardinality `g(n)` Quadratic, Completed-Square, Ceiling, and Strict-Root Bounds:**
   - `Erdos791.g_lower_quadratic_all_n` & `Erdos791.g_lower_quadratic_large_n`.
   - `Erdos791.g_lower_completed_square_sq_all_n`, `Erdos791.g_lower_completed_square_all_n`, & `Erdos791.g_lower_ceil_exact_all_n` (`⌈√(n / c_new + b_unif^2) - b_unif⌉ ≤ (g n : ℤ)` for all `n : ℕ`), plus large-`n` counterparts `Erdos791.g_lower_completed_square_large_n` & `Erdos791.g_lower_ceil_exact_large_n`.
   - `Erdos791.g_lower_strict_root_all_n` (`√(n / c_new) - b_unif < g n` for all `n : ℕ`), `Erdos791.g_lower_decimal_all_n` (`1.53795746 * √n - 144.284103 < g n`), `Erdos791.g_lower_strict_root_large_n` (`√(n / c_new) - b_large < g n` for all `n ≥ 10,000,000`), & `Erdos791.g_lower_decimal_large_n` (`1.53795746 * √n - 11.566382 < g n`).
5. **Effective `(ε, K0_threshold ε, N0_threshold ε)` Thresholds & Pure-Quadratic `0.43233` Dominance:**
   - `Erdos791.n2Flat_explicit_threshold`, `Erdos791.n2Flat_div_explicit_threshold`, `Erdos791.g_sq_div_explicit_threshold`, `Erdos791.g_explicit_threshold`.
   - `Erdos791.basis_pure_043233_above_threshold`, `Erdos791.n2Flat_pure_043233_above_threshold`, & `Erdos791.g_pure_043233_above_threshold`:
     `100,000 * n ≤ 43,233 * A.card ^ 2` (zero linear term, strictly below both `0.43234` and `0.432333`) for all `n ≥ 10,000,000`.
6. **Asymptotic Extremal Constants:**
   - `Erdos791.limsup_n2Flat_div_k_sq_le` & `Erdos791.lambdaStar_le`: `lambdaStar ≤ 422,777 / 1,000,000`.
   - `Erdos791.liminf_g_sq_div_n_ge`, `Erdos791.gammaStar_ge`, & `Erdos791.gammaStar_gt_decimal`: `1,000,000 / 422,777 ≤ gammaStar` and `2.36531315 < gammaStar`.
7. **Boundary Values & Galois Equivalence (`MainTheorem.lean` Section 8):**
   - `Erdos791.g_zero_eq_one` (`g 0 = 1`), `Erdos791.n2Flat_zero_eq_zero` (`n2Flat 0 = 0`), `Erdos791.n2Flat_one_eq_zero` (`n2Flat 1 = 0`), & `Erdos791.g_le_iff_le_n2Flat` (`g n ≤ k ↔ n ≤ n2Flat k` for `1 ≤ k`).

---

## 3. Exact Integer Finite-Dominance Verification (`n ∈ [1, 10^{13}]`)

The prior inverse at $10^7$ is 4,721. For each of the ten prior caps $B$, the gap $B(k-1)-S(k)$ and its first two forward differences are strictly positive at that index. The second difference is constant, proving the comparison throughout the tail. The production join uses $K=4722$. A penalty of 121 would force $K \le 4692$, where the high join still falls short. Thus 122 is the least integer penalty for these sufficient conditions.

Generated by `finite_bridge/verify_finite_dominance.py` (`finite_dominance_table.json` & `finite_dominance_table.csv`, `680` grid points / `14,280` output slots (11,205 numeric and 3,075 inapplicable) + exhaustive `k`-block boundary scan below `10^7` + exact non-sampled quadratic forward-difference tail proof across `[10^7, 10^{13}]`):

- **Closed-Form Dominance Over Every Integer `n ∈ [1, 10^{13}]`:**
  - Our Lean-verified repository suite (`Basic.g_sq_add_g_ge` + `IntermediateBridge` + `MainTheorem` uniform + `LaplaceSdpTree` large-`n`) satisfies `NextGen(n) ≥ Prior(n)` for **every integer `n ∈ [1, 10^{13}]`** against all tabulated closed-form analytical and formal comparator families (zero losses anywhere).
  - First strict closed-form integer improvement occurs at **`n = 298`**.
  - Permanent strict integer improvement over all tabulated prior published and Lean-verified closed-form bounds (including Güntürk–Nathanson `(24/49)k^2 + k`) holds for all **`n ≥ 862`**, and permanent strict improvement even over the unformalized Referee Appendix A derivation (`n + 1 < 0.4484 k^2 + 2k`) holds for all **`n ≥ 4,001,315`**.

| Target Endpoint `n` | Counting | Güntürk–Nathanson | v1 Full Quad | Eriksson / App. A | Zaretsky (`≥ 3e12`) | Referee Best | **Next-Gen Lean** | **Gain vs. All Prior** |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `9,999,999` | `4,472` | `4,518` | `2,686` | `4,721` | — | `4,538` | **`4,722`** | **`+1`** |
| `10,000,000` | `4,472` | `4,518` | `2,686` | `4,721` | — | `4,538` | **`4,852`** | **`+131`** |
| `100,000,000` | `14,142` | `14,288` | `12,391` | `14,932` | — | `15,202` | **`15,369`** | **`+167`** |
| `1,241,000,000` | `49,820` | `50,335` | `49,895` | `52,606` | — | `53,570` | **`54,168`** | **`+598`** |
| `1,500,000,000` | `54,772` | `55,339` | `55,120` | `57,836` | — | `58,896` | **`59,554`** | **`+658`** |
| `10,000,000,000` | `141,421` | `142,886` | `146,618` | `149,335` | — | `152,080` | **`153,785`** | **`+1,705`** |
| `78,900,000,000` | `397,240` | `401,357` | `416,859` | `419,475` | — | `427,191` | **`431,988`** | **`+4,797`** |
| `100,000,000,000` | `447,214` | `451,848` | `469,652` | `472,245` | — | `480,933` | **`486,334`** | **`+5,401`** |
| `339,166,000,000` | `823,609` | `832,144` | `867,288` | `869,708` | — | `885,714` | **`895,664`** | **`+9,950`** |
| `1,000,000,000,000` | `1,414,214` | `1,428,868` | `1,491,226` | `1,493,370` | — | `1,520,859` | **`1,537,946`** | **`+17,087`** |
| `2,999,999,999,999` | `2,449,490` | `2,474,873` | `2,584,935` | `2,586,592` | — | `2,634,210` | **`2,663,809`** | **`+29,599`** |
| `3,000,000,000,000` | `2,449,490` | `2,474,873` | `2,584,935` | `2,586,592` | `2,634,195` | `2,634,210` | **`2,663,809`** | **`+29,599`** |
| `10,000,000,000,000` | `4,472,136` | `4,518,480` | `4,721,745` | `4,722,449` | `4,809,361` | `4,809,392` | **`4,863,437`** | **`+54,045`** |
