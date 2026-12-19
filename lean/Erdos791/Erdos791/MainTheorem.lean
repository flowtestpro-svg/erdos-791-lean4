import Erdos791.Basic
import Erdos791.IntermediateBridge
import Erdos791.LaplaceSdpTree

/-!
# Unconditional Explicit and Asymptotic Bounds for Finite Additive 2-Bases (Erdős Problem #791)

This module synthesizes the three formal verification pillars of the repository into the
complete suite of explicit finite-size, effective-threshold, and asymptotic extremal theorems
for finite additive 2-bases `A ⊆ {0, ..., n}` (`isAdd2Basis A n`), the minimal basis size `g n`,
and the dual maximal span `n2Flat k`:

1. **Large-`n` Laplace-Fourier-SDP Regime (`n ≥ 10,000,000`):**
   From `Erdos791.LaplaceSdpTree.basis_laplace_sdp_large_n` (748-leaf Period-6, Horizon-72
   rational Padé Laplace-tilted Fourier-SDP dual certificate with zero-pivot-safe integer
   congruence positive semidefiniteness), every basis `A` for `{0, ..., n}` with `n ≥ 10,000,000`
   satisfies
   `1,000,000 * n ≤ 422,777 * A.card ^ 2 + 9,780,000 * A.card`
   (`c_new = 422,777 / 1,000,000 = 0.422777`, `d_large = 489 / 50 = 9.78 < 10`).

2. **Intermediate Multi-Frequency Midpoint-Convexity Fourier Bridge (`k ≥ 1`):**
   From `Erdos791.IntermediateBridge.basis_intermediate_bound_lt` (20-frequency rational-`π`
   dual certificate verified at scale `10^{15}`), every basis `A` for `{0, ..., n}` satisfies
   `5,000 * (n + 1) < 2,241 * A.card ^ 2 + 8,500 * A.card`
   (`n + 1 < 0.4482 * k^2 + 1.7 * k` for all `k ≥ 1`).

3. **Unconditional All-`k` Uniform Bounds, Exact Quadratic Inversions, Pure-Quadratic Dominance,
   and Asymptotic Extremal Constants:**
   Joining the large-`n` certificate (`n ≥ 10,000,000`) with the intermediate Fourier bridge at
   `K_join = 4,722` yields the unconditional all-`k ≥ 1` bound
   `1,000,000 * n2Flat k ≤ 422,777 * k ^ 2 + 122,000,000 * k` (`d_unif = 122 ≤ 242`),
   completed-square and strict-root lower bounds on `g n`, pure-quadratic dominance
   `100,000 * n ≤ 43,233 * A.card ^ 2` for all `n ≥ 10,000,000`, effective `(ε, K_0(ε), N_0(ε))`
   thresholds, and the asymptotic bounds
   `lambdaStar ≤ 422,777 / 1,000,000` and `1,000,000 / 422,777 ≤ gammaStar`.
-/

namespace Erdos791

open Filter

/-! ### Section 1: Certified Constants and Parameter Comparisons -/

/-- Numerator `422,777` of the certified asymptotic upper constant `c_new = 422,777 / 1,000,000`. -/
abbrev P_new : ℕ := NUM_new

/-- Denominator `1,000,000` of the certified asymptotic upper constant `c_new = 422,777 / 1,000,000`. -/
abbrev Q_new : ℕ := DEN_new

/-- Unconditional all-`k` linear error coefficient `d_unif = 122`. -/
abbrev d_unif : ℕ := 122

/-- Scaled uniform linear coefficient `Q_new * d_unif = 122,000,000`. -/
abbrev D_unif_scaled : ℕ := Q_new * d_unif

/-- Threshold `N_pure = 10,000,000` above which the pure-quadratic bound `0.43233 * k^2` holds. -/
abbrev N_pure_043233 : ℕ := 10000000

/-- Real asymptotic upper-bound constant `c_new = 422,777 / 1,000,000 = 0.422777`. -/
noncomputable abbrev c_new : ℝ := (P_new : ℝ) / (Q_new : ℝ)

/-- Large-`n` linear coefficient `d_large = 489 / 50 = 9.78` (`n ≥ 10,000,000`). -/
noncomputable abbrev d_large : ℝ := (489 : ℝ) / 50

/-- Completed-square shift `b = d_unif / (2 * c_new) = 61,000,000 / 422,777` for all `n ≥ 0`. -/
noncomputable abbrev b_unif : ℝ := (d_unif : ℝ) / (2 * c_new)

/-- Completed-square shift `b_large = d_large / (2 * c_new) = 4,890,000 / 422,777` for `n ≥ N_0`. -/
noncomputable abbrev b_large : ℝ := d_large / (2 * c_new)

theorem c_new_lt_043233 : c_new < (43233 : ℝ) / 100000 := by
  norm_num [c_new, P_new, Q_new, NUM_new, DEN_new]

theorem d_large_lt_ten : d_large < 10 := by
  norm_num [d_large]

theorem d_unif_le_242 : d_unif ≤ 242 := by
  decide

/-! ### Section 2: Large-`n` Laplace-Fourier-SDP Bounds (`n ≥ 10,000,000`) -/

/-- **Large-`n` Basis Upper Bound:** For every `n ≥ 10,000,000` and every `A` satisfying
`isAdd2Basis A n`, `1,000,000 * n ≤ 422,777 * A.card ^ 2 + 9,780,000 * A.card`. -/
theorem basis_upper_large_n {A : Finset ℕ} {n : ℕ}
    (hn : N0_cutoff ≤ n) (hA : isAdd2Basis A n) :
    Q_new * n ≤ P_new * A.card ^ 2 + D_large_scaled * A.card :=
  basis_laplace_sdp_large_n hn hA

/-- Real-valued large-`n` basis upper bound `n ≤ 0.422777 * |A|^2 + 9.78 * |A|` (`n ≥ 10,000,000`). -/
theorem basis_upper_large_n_real {A : Finset ℕ} {n : ℕ}
    (hn : N0_cutoff ≤ n) (hA : isAdd2Basis A n) :
    (n : ℝ) ≤ c_new * (A.card : ℝ) ^ 2 + d_large * (A.card : ℝ) := by
  have hnat : ((Q_new * n : ℕ) : ℝ) ≤
      ((P_new * A.card ^ 2 + D_large_scaled * A.card : ℕ) : ℝ) := by
    exact_mod_cast basis_upper_large_n hn hA
  dsimp only [c_new, d_large, P_new, Q_new, NUM_new, DEN_new, D_large_scaled] at hnat ⊢
  push_cast at hnat ⊢
  linarith

private lemma n2Flat_zero : n2Flat 0 = 0 := by
  have hemp : {n : ℕ | ∃ A, isAdd2Basis A n ∧ A.card ≤ 0} = ∅ := by
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨A, hA, hc⟩
    have h2 := two_mul_succ_le_card_mul_succ hA
    have h0 : A.card = 0 := Nat.eq_zero_of_le_zero hc
    rw [h0] at h2
    omega
  unfold n2Flat
  rw [hemp]
  exact sSup_empty

private lemma pos_of_N0_le_n2Flat {k : ℕ} (hn : N0_cutoff ≤ n2Flat k) : 1 ≤ k := by
  by_contra hk0
  have h0 : k = 0 := by omega
  rw [h0, n2Flat_zero] at hn
  unfold N0_cutoff at hn
  omega

/-- **Large-`n` Dual Maximal-Span Bound:** Whenever `N0_cutoff ≤ n2Flat k`,
`1,000,000 * n2Flat k ≤ 422,777 * k ^ 2 + 9,780,000 * k`. -/
theorem n2Flat_upper_large_n {k : ℕ} (hn : N0_cutoff ≤ n2Flat k) :
    Q_new * n2Flat k ≤ P_new * k ^ 2 + D_large_scaled * k := by
  have hk1 : 1 ≤ k := pos_of_N0_le_n2Flat hn
  rcases n2Flat_spec hk1 with ⟨A, hA, hcard⟩
  have hlarge := basis_upper_large_n hn hA
  have hsq : A.card ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hcard 2
  exact hlarge.trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ hsq) (Nat.mul_le_mul_left _ hcard))

/-- Real-valued large-`n` maximal-span bound `n2Flat k ≤ 0.422777 * k^2 + 9.78 * k`. -/
theorem n2Flat_upper_large_n_real {k : ℕ} (hn : N0_cutoff ≤ n2Flat k) :
    (n2Flat k : ℝ) ≤ c_new * (k : ℝ) ^ 2 + d_large * (k : ℝ) := by
  have hnat : ((Q_new * n2Flat k : ℕ) : ℝ) ≤
      ((P_new * k ^ 2 + D_large_scaled * k : ℕ) : ℝ) := by
    exact_mod_cast n2Flat_upper_large_n hn
  dsimp only [c_new, d_large, P_new, Q_new, NUM_new, DEN_new, D_large_scaled] at hnat ⊢
  push_cast at hnat ⊢
  linarith

/-! ### Section 3: Intermediate Multi-Frequency Fourier Bridge (`k ≥ 1`) -/

/-- **Intermediate Fourier Basis Bound:** For every `A` satisfying `isAdd2Basis A n`,
`5,000 * (n + 1) < 2,241 * A.card ^ 2 + 8,500 * A.card`. -/
theorem basis_upper_intermediate {A : Finset ℕ} {n : ℕ} (hA : isAdd2Basis A n) :
    DEN_mid * (n + 1) < NUM_mid * A.card ^ 2 + D_mid * A.card :=
  basis_intermediate_bound_lt hA

/-- Real-valued intermediate Fourier basis bound `n + 1 < 0.4482 * |A|^2 + 1.7 * |A|`. -/
theorem basis_upper_intermediate_real {A : Finset ℕ} {n : ℕ} (hA : isAdd2Basis A n) :
    (n : ℝ) + 1 < (2241 / 5000 : ℝ) * (A.card : ℝ) ^ 2 + (17 / 10 : ℝ) * (A.card : ℝ) :=
  basis_intermediate_bound_real hA

/-- **Intermediate Fourier Maximal-Span Bound:** For every `k ≥ 1`,
`5,000 * (n2Flat k + 1) < 2,241 * k ^ 2 + 8,500 * k`. -/
theorem n2Flat_upper_intermediate {k : ℕ} (hk : 1 ≤ k) :
    DEN_mid * (n2Flat k + 1) < NUM_mid * k ^ 2 + D_mid * k :=
  n2Flat_intermediate_bound_lt hk

/-- Real-valued intermediate maximal-span bound `n2Flat k + 1 < 0.4482 * k^2 + 1.7 * k` (`k ≥ 1`). -/
theorem n2Flat_upper_intermediate_real {k : ℕ} (hk : 1 ≤ k) :
    (n2Flat k : ℝ) + 1 < (2241 / 5000 : ℝ) * (k : ℝ) ^ 2 + (17 / 10 : ℝ) * (k : ℝ) :=
  n2Flat_intermediate_bound_real hk

/-! ### Section 4: Unconditional All-`k` Uniform Bounds (`d_unif = 122`) -/

/-- **Unconditional Uniform Basis Bound:** For every `n : ℕ` and every `A` satisfying
`isAdd2Basis A n`, `1,000,000 * n ≤ 422,777 * A.card ^ 2 + 122,000,000 * A.card`. -/
theorem basis_upper_uniform {A : Finset ℕ} {n : ℕ} (hA : isAdd2Basis A n) :
    Q_new * n ≤ P_new * A.card ^ 2 + (Q_new * d_unif) * A.card := by
  have hreal : (n : ℝ) ≤ c_new * (A.card : ℝ) ^ 2 + (d_unif : ℝ) * (A.card : ℝ) := by
    refine basis_uniform_bridge_of_large_n (N0 := N0_cutoff) (K := 4722)
      (c := c_new) (d := (d_unif : ℝ))
      (by norm_num [c_new, P_new, Q_new, NUM_new, DEN_new])
      (by norm_num [c_new, P_new, Q_new, NUM_new, DEN_new])
      (by norm_num [d_unif])
      (fun {B m} hB hm => ?_)
      (by norm_num [c_new, P_new, Q_new, NUM_new, DEN_new, d_unif])
      (by norm_num [N0_cutoff, c_new, P_new, Q_new, NUM_new, DEN_new, d_unif])
      hA
    have hlarge := basis_upper_large_n_real hm hB
    have hcard_nn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
    have hd_le : d_large ≤ (d_unif : ℝ) := by norm_num [d_large, d_unif]
    linarith [mul_le_mul_of_nonneg_right hd_le hcard_nn]
  have hscaled : ((Q_new * n : ℕ) : ℝ) ≤
      ((P_new * A.card ^ 2 + (Q_new * d_unif) * A.card : ℕ) : ℝ) := by
    unfold c_new at hreal
    have hQ : (0 : ℝ) < (Q_new : ℝ) := by norm_num [Q_new, DEN_new]
    have hmul := mul_le_mul_of_nonneg_left hreal hQ.le
    push_cast
    have hcancel : (Q_new : ℝ) * ((P_new : ℝ) / (Q_new : ℝ) * (A.card : ℝ) ^ 2 +
        (d_unif : ℝ) * (A.card : ℝ)) =
        (P_new : ℝ) * (A.card : ℝ) ^ 2 + (Q_new : ℝ) * (d_unif : ℝ) * (A.card : ℝ) := by
      have hQne : (Q_new : ℝ) ≠ 0 := hQ.ne'
      field_simp [hQne]
    linarith
  exact_mod_cast hscaled

/-- Monotone cardinality corollary of `basis_upper_uniform` for any `A.card ≤ k`. -/
theorem basis_card_upper_all_k {A : Finset ℕ} {n k : ℕ}
    (hA : isAdd2Basis A n) (hcard : A.card ≤ k) :
    Q_new * n ≤ P_new * k ^ 2 + (Q_new * d_unif) * k := by
  have hunif := basis_upper_uniform hA
  have hsq : A.card ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hcard 2
  exact hunif.trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ hsq) (Nat.mul_le_mul_left _ hcard))

/-- **Unconditional All-`k` Maximal-Span Bound (`n2Flat_upper_all_k`):**
For every `k ≥ 1`, `1,000,000 * n2Flat k ≤ 422,777 * k ^ 2 + 122,000,000 * k`. -/
theorem n2Flat_upper_all_k {k : ℕ} (hk : 1 ≤ k) :
    Q_new * n2Flat k ≤ P_new * k ^ 2 + (Q_new * d_unif) * k := by
  rcases n2Flat_spec hk with ⟨A, hA, hcard⟩
  exact basis_card_upper_all_k hA hcard

/-- **Real Unconditional All-`k` Maximal-Span Bound (`n2Flat_upper_real`):**
For every `k ≥ 1`, `(n2Flat k : ℝ) ≤ (422,777 / 1,000,000) * k^2 + 122 * k`. -/
theorem n2Flat_upper_real {k : ℕ} (hk : 1 ≤ k) :
    (n2Flat k : ℝ) ≤ c_new * (k : ℝ) ^ 2 + (d_unif : ℝ) * (k : ℝ) := by
  have hnat : ((Q_new * n2Flat k : ℕ) : ℝ) ≤
      ((P_new * k ^ 2 + (Q_new * d_unif) * k : ℕ) : ℝ) := by
    exact_mod_cast n2Flat_upper_all_k hk
  dsimp only [c_new, P_new, Q_new, NUM_new, DEN_new, d_unif] at hnat ⊢
  push_cast at hnat ⊢
  linarith

/-! ### Section 5: Quadratic, Completed-Square, and Strict-Root Lower Bounds on `g n` -/

/-- **Unconditional Quadratic Lower Bound on `g n` (`g_lower_quadratic_all_n`):**
For every `n : ℕ`, `1,000,000 * n ≤ 422,777 * (g n) ^ 2 + 122,000,000 * (g n)`. -/
theorem g_lower_quadratic_all_n (n : ℕ) :
    Q_new * n ≤ P_new * (g n) ^ 2 + (Q_new * d_unif) * (g n) := by
  rcases g_spec n with ⟨A, hA, hcard⟩
  rw [← hcard]
  exact basis_upper_uniform hA

/-- Large-`n` quadratic lower bound on `g n` (`n ≥ 10,000,000`):
`1,000,000 * n ≤ 422,777 * (g n) ^ 2 + 9,780,000 * (g n)`. -/
theorem g_lower_quadratic_large_n {n : ℕ} (hn : N0_cutoff ≤ n) :
    Q_new * n ≤ P_new * (g n) ^ 2 + D_large_scaled * (g n) := by
  rcases g_spec n with ⟨A, hA, hcard⟩
  rw [← hcard]
  exact basis_upper_large_n hn hA

/-- Intermediate quadratic lower bound on `g n` for all `n : ℕ`:
`5,000 * (n + 1) < 2,241 * (g n) ^ 2 + 8,500 * (g n)`. -/
theorem g_lower_quadratic_intermediate_all_n (n : ℕ) :
    DEN_mid * (n + 1) < NUM_mid * (g n) ^ 2 + D_mid * (g n) := by
  rcases g_spec n with ⟨A, hA, hcard⟩
  rw [← hcard]
  exact basis_upper_intermediate hA

/-- Exact completed-square quadratic identity `(n : ℝ) / c_new + b_unif ^ 2 ≤ ((g n : ℝ) + b_unif) ^ 2`
for all `n : ℕ`, where `b_unif = d_unif / (2 * c_new)`. -/
theorem g_lower_completed_square_sq_all_n (n : ℕ) :
    (n : ℝ) / c_new + b_unif ^ 2 ≤ ((g n : ℝ) + b_unif) ^ 2 := by
  have hnat : ((Q_new * n : ℕ) : ℝ) ≤
      ((P_new * (g n) ^ 2 + (Q_new * d_unif) * (g n) : ℕ) : ℝ) := by
    exact_mod_cast g_lower_quadratic_all_n n
  dsimp only [b_unif, c_new, P_new, Q_new, NUM_new, DEN_new, d_unif] at hnat ⊢
  push_cast at hnat ⊢
  nlinarith

/-- **Completed-Square Root Lower Bound (`g_lower_completed_square_all_n`):**
For every `n : ℕ`, `√(n / c_new + b_unif ^ 2) - b_unif ≤ g n` where `b_unif = d_unif / (2 * c_new)`. -/
theorem g_lower_completed_square_all_n (n : ℕ) :
    Real.sqrt ((n : ℝ) / c_new + b_unif ^ 2) - b_unif ≤ (g n : ℝ) := by
  have hsq := g_lower_completed_square_sq_all_n n
  have hb_pos : 0 < b_unif := by
    norm_num [b_unif, c_new, P_new, Q_new, NUM_new, DEN_new, d_unif]
  have hle : Real.sqrt ((n : ℝ) / c_new + b_unif ^ 2) ≤ (g n : ℝ) + b_unif :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  linarith

/-- **Exact Integer-Ceiling Lower Bound (`g_lower_ceil_exact_all_n`):**
For every `n : ℕ`, `⌈√(n / c_new + b_unif ^ 2) - b_unif⌉ ≤ (g n : ℤ)`. -/
theorem g_lower_ceil_exact_all_n (n : ℕ) :
    Int.ceil (Real.sqrt ((n : ℝ) / c_new + b_unif ^ 2) - b_unif) ≤ (g n : ℤ) := by
  refine Int.ceil_le.mpr ?_
  simpa using g_lower_completed_square_all_n n

/-- Large-`n` completed-square identity `(n : ℝ) / c_new + b_large ^ 2 ≤ ((g n : ℝ) + b_large) ^ 2`
for `n ≥ 10,000,000`. -/
theorem g_lower_completed_square_sq_large_n {n : ℕ} (hn : N0_cutoff ≤ n) :
    (n : ℝ) / c_new + b_large ^ 2 ≤ ((g n : ℝ) + b_large) ^ 2 := by
  have hnat : ((Q_new * n : ℕ) : ℝ) ≤
      ((P_new * (g n) ^ 2 + D_large_scaled * (g n) : ℕ) : ℝ) := by
    exact_mod_cast g_lower_quadratic_large_n hn
  dsimp only [b_large, d_large, c_new, P_new, Q_new, NUM_new, DEN_new, D_large_scaled] at hnat ⊢
  push_cast at hnat ⊢
  nlinarith

/-- Large-`n` completed-square root lower bound `√(n / c_new + b_large ^ 2) - b_large ≤ g n`
for `n ≥ 10,000,000`. -/
theorem g_lower_completed_square_large_n {n : ℕ} (hn : N0_cutoff ≤ n) :
    Real.sqrt ((n : ℝ) / c_new + b_large ^ 2) - b_large ≤ (g n : ℝ) := by
  have hsq := g_lower_completed_square_sq_large_n hn
  have hb_pos : 0 < b_large := by
    norm_num [b_large, d_large, c_new, P_new, Q_new, NUM_new, DEN_new]
  have hle : Real.sqrt ((n : ℝ) / c_new + b_large ^ 2) ≤ (g n : ℝ) + b_large :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  linarith

/-- Large-`n` exact integer-ceiling lower bound `⌈√(n / c_new + b_large ^ 2) - b_large⌉ ≤ (g n : ℤ)`
for `n ≥ 10,000,000`. -/
theorem g_lower_ceil_exact_large_n {n : ℕ} (hn : N0_cutoff ≤ n) :
    Int.ceil (Real.sqrt ((n : ℝ) / c_new + b_large ^ 2) - b_large) ≤ (g n : ℤ) := by
  refine Int.ceil_le.mpr ?_
  simpa using g_lower_completed_square_large_n hn

/-- **Strict Shifted-Root Lower Bound for All `n` (`g_lower_strict_root_all_n`):**
For every `n : ℕ`, `√(n / c_new) - b_unif < g n` where `b_unif = d_unif / (2 * c_new)`. -/
theorem g_lower_strict_root_all_n (n : ℕ) :
    Real.sqrt ((n : ℝ) / c_new) - b_unif < (g n : ℝ) := by
  have hsq := g_lower_completed_square_sq_all_n n
  have hb_pos : 0 < b_unif := by
    norm_num [b_unif, c_new, P_new, Q_new, NUM_new, DEN_new, d_unif]
  have hb2_pos : 0 < b_unif ^ 2 := sq_pos_of_pos hb_pos
  have hy_pos : 0 < (g n : ℝ) + b_unif := by positivity
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' hy_pos]
  linarith

/-- **Strict Shifted-Root Lower Bound for Large `n` (`g_lower_strict_root_large_n`):**
For every `n ≥ 10,000,000`, `√(n / c_new) - b_large < g n` where `b_large = d_large / (2 * c_new)`. -/
theorem g_lower_strict_root_large_n {n : ℕ} (hn : N0_cutoff ≤ n) :
    Real.sqrt ((n : ℝ) / c_new) - b_large < (g n : ℝ) := by
  have hsq := g_lower_completed_square_sq_large_n hn
  have hb_pos : 0 < b_large := by
    norm_num [b_large, d_large, c_new, P_new, Q_new, NUM_new, DEN_new]
  have hb2_pos : 0 < b_large ^ 2 := sq_pos_of_pos hb_pos
  have hy_pos : 0 < (g n : ℝ) + b_large := by positivity
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' hy_pos]
  linarith

/-! ### Section 6: Effective `(ε, K_0(ε), N_0(ε))` Thresholds and Pure-Quadratic `0.43233` Dominance -/

/-- Effective cardinality threshold `K_0(ε) = ⌈d_unif / ε⌉ = ⌈122 / ε⌉`. -/
noncomputable def K0_threshold (ε : ℝ) : ℕ :=
  Nat.ceil ((d_unif : ℝ) / ε)

theorem K0_threshold_pos {ε : ℝ} (hε : 0 < ε) : 1 ≤ K0_threshold ε := by
  unfold K0_threshold
  have hpos : 0 < (d_unif : ℝ) / ε := div_pos (by norm_num [d_unif]) hε
  exact Nat.ceil_pos.mpr hpos

/-- **Effective Maximal-Span Threshold (`n2Flat_explicit_threshold`):**
For every `ε > 0` and every `k ≥ K0_threshold ε`, `n2Flat k ≤ (c_new + ε) * k^2`. -/
theorem n2Flat_explicit_threshold {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : K0_threshold ε ≤ k) :
    (n2Flat k : ℝ) ≤ (c_new + ε) * (k : ℝ) ^ 2 := by
  have hk1 : 1 ≤ k := (K0_threshold_pos hε).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hreal := n2Flat_upper_real hk1
  have hk_ge : (d_unif : ℝ) / ε ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hlin : (d_unif : ℝ) ≤ ε * (k : ℝ) := by
    rwa [div_le_iff₀ hε, mul_comm] at hk_ge
  have hmul : (d_unif : ℝ) * (k : ℝ) ≤ ε * (k : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hlin hk_pos.le]
  nlinarith

/-- Ratio formulation of `n2Flat_explicit_threshold`: `n2Flat k / k^2 ≤ c_new + ε`
for all `k ≥ K0_threshold ε`. -/
theorem n2Flat_div_explicit_threshold {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : K0_threshold ε ≤ k) :
    (n2Flat k : ℝ) / (k : ℝ) ^ 2 ≤ c_new + ε := by
  have hk1 : 1 ≤ k := (K0_threshold_pos hε).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  rw [div_le_iff₀ (pow_pos hk_pos 2)]
  exact n2Flat_explicit_threshold hε hk

/-- Effective target threshold `N_0(ε) = ⌈(K_0(c_new^2 * ε) + 1)^2 / 2⌉`. -/
noncomputable def N0_threshold (ε : ℝ) : ℕ :=
  Nat.ceil (((K0_threshold (c_new ^ 2 * ε) : ℝ) + 1) ^ 2 / 2)

theorem N0_threshold_pos (ε : ℝ) : 1 ≤ N0_threshold ε := by
  unfold N0_threshold
  have hpos : (0 : ℝ) < ((K0_threshold (c_new ^ 2 * ε) : ℝ) + 1) ^ 2 / 2 := by positivity
  exact Nat.ceil_pos.mpr hpos

/-- **Effective Inverse Ratio Threshold (`g_sq_div_explicit_threshold`):**
For every `0 < ε < 1 / c_new` and every `n ≥ N0_threshold ε`,
`1 / c_new - ε ≤ (g n)^2 / n`. -/
theorem g_sq_div_explicit_threshold {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / c_new)
    {n : ℕ} (hn : N0_threshold ε ≤ n) :
    1 / c_new - ε ≤ (g n : ℝ) ^ 2 / (n : ℝ) := by
  have hn1 : 1 ≤ n := (N0_threshold_pos ε).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hc_pos : 0 < c_new := by norm_num [c_new, P_new, Q_new, NUM_new, DEN_new]
  have hc2_eps : 0 < c_new ^ 2 * ε := by positivity
  let K := K0_threshold (c_new ^ 2 * ε)
  have hn_ceil : Nat.ceil (((K : ℝ) + 1) ^ 2 / 2) ≤ n := hn
  have hn_ge : ((K : ℝ) + 1) ^ 2 / 2 ≤ (n : ℝ) :=
    (Nat.le_ceil (((K : ℝ) + 1) ^ 2 / 2)).trans (by exact_mod_cast hn_ceil)
  have hg_ge_K : K ≤ g n := by
    by_contra hlt
    have hgn_le : g n ≤ K := by omega
    have htri : (2 * ((n : ℝ) + 1)) ≤ (g n : ℝ) * ((g n : ℝ) + 1) := by
      exact_mod_cast g_sq_add_g_ge n
    have hgnR : (g n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hgn_le
    have hprod : (g n : ℝ) * ((g n : ℝ) + 1) ≤ (K : ℝ) * ((K : ℝ) + 1) :=
      mul_le_mul hgnR (by linarith) (by positivity) (by positivity)
    nlinarith
  have hn_le_n2 : (n : ℝ) ≤ (n2Flat (g n) : ℝ) := by exact_mod_cast n_le_n2Flat_g n
  have hn2_le : (n2Flat (g n) : ℝ) ≤ (c_new + c_new ^ 2 * ε) * (g n : ℝ) ^ 2 :=
    n2Flat_explicit_threshold hc2_eps hg_ge_K
  have hn_le_g : (n : ℝ) ≤ (c_new + c_new ^ 2 * ε) * (g n : ℝ) ^ 2 := hn_le_n2.trans hn2_le
  have hsub_pos : 0 < 1 / c_new - ε := sub_pos.mpr hε_lt
  have hmul := mul_le_mul_of_nonneg_left hn_le_g hsub_pos.le
  have hkey : (1 / c_new - ε) * (c_new + c_new ^ 2 * ε) = 1 - (c_new * ε) ^ 2 := by
    have hc_ne : c_new ≠ 0 := hc_pos.ne'
    field_simp [hc_ne]
    ring
  rw [le_div_iff₀ hn_pos]
  have hsq_nn : 0 ≤ (c_new * ε) ^ 2 * (g n : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Effective Lower Threshold for `g n` (`g_explicit_threshold`):**
For every `0 < ε < 1 / c_new` and every `n ≥ N0_threshold ε`,
`√((1 / c_new - ε) * n) ≤ g n`. -/
theorem g_explicit_threshold {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / c_new)
    {n : ℕ} (hn : N0_threshold ε ≤ n) :
    Real.sqrt ((1 / c_new - ε) * (n : ℝ)) ≤ (g n : ℝ) := by
  have hn1 : 1 ≤ n := (N0_threshold_pos ε).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hdiv := g_sq_div_explicit_threshold hε hε_lt hn
  have hsq : (1 / c_new - ε) * (n : ℝ) ≤ (g n : ℝ) ^ 2 := (le_div_iff₀ hn_pos).mp hdiv
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hsq⟩

/-- **Pure-Quadratic `0.43233` Dominance Above `N_pure = 10,000,000`
(`basis_pure_043233_above_threshold`):**
For every `n ≥ 10,000,000` and every `A` satisfying `isAdd2Basis A n`,
`100,000 * n ≤ 43,233 * A.card ^ 2` (with zero linear error term, strictly improving upon
both `0.43234` and `0.432333`). -/
theorem basis_pure_043233_above_threshold {A : Finset ℕ} {n : ℕ}
    (hn : N_pure_043233 ≤ n) (hA : isAdd2Basis A n) :
    100000 * n ≤ 43233 * A.card ^ 2 := by
  have hlarge := basis_upper_large_n hn hA
  unfold Q_new P_new DEN_new NUM_new D_large_scaled at hlarge
  unfold N_pure_043233 at hn
  by_cases hk : A.card ≤ 1023
  · have hsq : A.card ^ 2 ≤ 1023 ^ 2 := Nat.pow_le_pow_left hk 2
    omega
  · have hk' : 1024 ≤ A.card := by omega
    have habsorb : 9780000 * A.card ≤ 9553 * A.card ^ 2 := by
      have h1 : 9780000 ≤ 9553 * A.card := by omega
      have h2 := Nat.mul_le_mul_right A.card h1
      simpa [sq, mul_assoc] using h2
    omega

/-- Dual maximal-span pure-quadratic `0.43233` dominance whenever `10,000,000 ≤ n2Flat k`. -/
theorem n2Flat_pure_043233_above_threshold {k : ℕ} (hn : N_pure_043233 ≤ n2Flat k) :
    100000 * n2Flat k ≤ 43233 * k ^ 2 := by
  have hk1 : 1 ≤ k := pos_of_N0_le_n2Flat hn
  rcases n2Flat_spec hk1 with ⟨A, hA, hcard⟩
  have hpure := basis_pure_043233_above_threshold hn hA
  exact hpure.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 2))

/-- Minimal basis size pure-quadratic `0.43233` lower bound for all `n ≥ 10,000,000`. -/
theorem g_pure_043233_above_threshold {n : ℕ} (hn : N_pure_043233 ≤ n) :
    100000 * n ≤ 43233 * (g n) ^ 2 := by
  rcases g_spec n with ⟨A, hA, hcard⟩
  rw [← hcard]
  exact basis_pure_043233_above_threshold hn hA

/-! ### Section 7: Asymptotic Extremal Constants `lambdaStar` and `gammaStar` -/

/-- **Asymptotic Upper Bound on `limsup (n2Flat k / k^2)` (`limsup_n2Flat_div_k_sq_le`):**
`limsup_{k → ∞} (n2Flat k / k^2) ≤ 422,777 / 1,000,000`. -/
theorem limsup_n2Flat_div_k_sq_le :
    limsup (fun k : ℕ => (n2Flat k : ℝ) / (k : ℝ) ^ 2) atTop ≤ (P_new : ℝ) / (Q_new : ℝ) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun _ => by positivity) ?_
  exact eventually_atTop.mpr ⟨K0_threshold ε, fun _ hk => n2Flat_div_explicit_threshold hε hk⟩

/-- **Asymptotic Upper Bound on `lambdaStar` (`lambdaStar_le`):**
`lambdaStar ≤ 422,777 / 1,000,000 = 0.422777`. -/
theorem lambdaStar_le : lambdaStar ≤ (P_new : ℝ) / (Q_new : ℝ) :=
  limsup_n2Flat_div_k_sq_le

/-- **Asymptotic Lower Bound on `gammaStar` (`gammaStar_ge`):**
`1,000,000 / 422,777 ≤ gammaStar`. -/
theorem gammaStar_ge : (Q_new : ℝ) / (P_new : ℝ) ≤ gammaStar := by
  have hlam_pos : 0 < lambdaStar := by linarith [lambdaStar_bounds.1]
  have hP_pos : (0 : ℝ) < (P_new : ℝ) := by norm_num [P_new, NUM_new]
  have hQ_pos : (0 : ℝ) < (Q_new : ℝ) := by norm_num [Q_new, DEN_new]
  rw [gammaStar_eq_inv_lambdaStar, div_le_div_iff₀ hP_pos hlam_pos]
  have hle := lambdaStar_le
  rw [le_div_iff₀ hQ_pos] at hle
  linarith

/-- **Asymptotic Lower Bound on `liminf (g(n)^2 / n)` (`liminf_g_sq_div_n_ge`):**
`1,000,000 / 422,777 ≤ liminf_{n → ∞} (g(n)^2 / n)`. -/
theorem liminf_g_sq_div_n_ge :
    (Q_new : ℝ) / (P_new : ℝ) ≤ liminf (fun n : ℕ => (g n : ℝ) ^ 2 / (n : ℝ)) atTop :=
  gammaStar_ge

/-! ### Section 8: Boundary Values, Galois Equivalence, and Literal Decimal Corollaries -/

/-- Exact boundary value `g 0 = 1` (`{0}` is the minimal basis covering `{0}`). -/
theorem g_zero_eq_one : g 0 = 1 :=
  le_antisymm (g_le_succ 0) (g_pos 0)

/-- Sentinel value `n2Flat 0 = 0` at empty cardinality cap `k = 0`. -/
theorem n2Flat_zero_eq_zero : n2Flat 0 = 0 := by
  have hempty : {n : ℕ | ∃ A, isAdd2Basis A n ∧ A.card ≤ 0} = ∅ := by
    ext n
    simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    rintro ⟨A, hb, hc⟩
    have hcount := two_mul_succ_le_card_mul_succ hb
    have he : A.card = 0 := by omega
    rw [he] at hcount
    omega
  rw [n2Flat, hempty]
  simp

/-- Exact boundary value `n2Flat 1 = 0` (attained by `{0}`). -/
theorem n2Flat_one_eq_zero : n2Flat 1 = 0 := by
  have htri := n2Flat_le_triangular (k := 1) (by decide)
  omega

/-- Exact Galois equivalence `g n ≤ k ↔ n ≤ n2Flat k` for every `k ≥ 1`. -/
theorem g_le_iff_le_n2Flat (n k : ℕ) (hk : 1 ≤ k) : g n ≤ k ↔ n ≤ n2Flat k := by
  refine ⟨fun h => ?_, g_le_of_le_n2Flat hk⟩
  obtain ⟨A, ha, e⟩ := g_spec n
  exact le_n2Flat ha (e.le.trans h)

private theorem sqrt_inv_c_new_ge (n : ℕ) :
    (1.53795746 : ℝ) * Real.sqrt n ≤ Real.sqrt ((n : ℝ) / c_new) := by
  have hs : (1.53795746 : ℝ) ≤ Real.sqrt (1 / c_new) := by
    apply Real.le_sqrt_of_sq_le
    norm_num [c_new, P_new, Q_new, NUM_new, DEN_new]
  calc
    (1.53795746 : ℝ) * Real.sqrt n ≤ Real.sqrt (1 / c_new) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = Real.sqrt ((n : ℝ) / c_new) := by
      rw [mul_comm, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ n), mul_one_div]

/-- Outward-rounded decimal corollary of `g_lower_strict_root_all_n` for all `n ∈ ℕ`:
`1.53795746 * √n - 144.284103 < g n`. -/
theorem g_lower_decimal_all_n (n : ℕ) :
    (1.53795746 : ℝ) * Real.sqrt n - 144.284103 < (g n : ℝ) := by
  have hb : b_unif < 144.284103 := by
    norm_num [b_unif, d_unif, c_new, P_new, Q_new, NUM_new, DEN_new]
  linarith only [hb, sqrt_inv_c_new_ge n, g_lower_strict_root_all_n n]

/-- Outward-rounded decimal corollary of `g_lower_strict_root_large_n` for `n ≥ 10,000,000`:
`1.53795746 * √n - 11.566382 < g n`. -/
theorem g_lower_decimal_large_n {n : ℕ} (hn : N0_cutoff ≤ n) :
    (1.53795746 : ℝ) * Real.sqrt n - 11.566382 < (g n : ℝ) := by
  have hb : b_large < 11.566382 := by
    norm_num [b_large, d_large, c_new, P_new, Q_new, NUM_new, DEN_new]
  linarith only [hb, sqrt_inv_c_new_ge n, g_lower_strict_root_large_n hn]

/-- Strict decimal corollary `2.36531315 < gammaStar` of `gammaStar_ge`. -/
theorem gammaStar_gt_decimal : (2.36531315 : ℝ) < gammaStar := by
  apply lt_of_lt_of_le _ gammaStar_ge
  norm_num [P_new, Q_new, NUM_new, DEN_new]

end Erdos791
