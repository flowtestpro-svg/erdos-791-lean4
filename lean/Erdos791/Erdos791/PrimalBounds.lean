import Erdos791.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Primal Discrete Measure Inequalities (Lemmas 2–4)

This module formalizes the exact finite-sum inequalities linking any flat additive
2-basis `A ⊆ {0, ..., n}` of cardinality `k` to the LP relaxation variables `(μ, σ, λ, q, r)`
used in the dual certificate.

All measures are represented as explicit finite sums over `A : Finset ℕ` and
`s ∈ Finset.range (2 * n + 1)` with zero abstract measure-theoretic overhead beyond
elementary 1D `intervalIntegral` bounds for the uniform baseline.
-/

namespace Erdos791

open scoped BigOperators

section Padding

lemma twoSeg_card_le_n2Flat {k : ℕ} (hk : 4 ≤ k) : k ≤ n2Flat k := by
  have h2 : 2 ≤ k := by omega
  have hts : (k / 2) ^ 2 + k / 2 ≤ n2Flat k := n2Flat_ge_twoSeg h2
  let m := k / 2
  have hm : 2 ≤ m := by omega
  have hk_le : k ≤ 2 * m + 1 := by omega
  have hsq : 2 * m + 1 ≤ m ^ 2 + m := by nlinarith
  exact hk_le.trans (hsq.trans hts)

/-- For `k ≥ 4`, there exists an additive 2-basis `A ⊆ Finset.range (n2Flat k + 1)`
of exact cardinality `k` (obtained by padding a minimal basis if needed). -/
lemma exists_exact_card_basis {k : ℕ} (hk : 4 ≤ k) :
    ∃ A : Finset ℕ, A ⊆ Finset.range (n2Flat k + 1) ∧ A.card = k ∧ isAdd2Basis A (n2Flat k) := by
  let n := n2Flat k
  rcases n2Flat_spec (by omega : 1 ≤ k) with ⟨A0, hA0_basis, hA0_card⟩
  have hkn : k ≤ n + 1 := (twoSeg_card_le_n2Flat hk).trans (Nat.le_succ n)
  let R := Finset.range (n + 1)
  have hsub : A0 ⊆ R := hA0_basis.1
  have hdiff_card : k - A0.card ≤ (R \ A0).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    omega
  rcases Finset.exists_subset_card_eq hdiff_card with ⟨D, hD_sub, hD_card⟩
  refine ⟨A0 ∪ D, Finset.union_subset hsub (hD_sub.trans Finset.sdiff_subset), ?_, ?_⟩
  · have hdisj : Disjoint A0 D :=
      Finset.disjoint_left.mpr fun x hxA hxD => (Finset.mem_sdiff.mp (hD_sub hxD)).2 hxA
    rw [Finset.card_union_of_disjoint hdisj, hD_card]
    omega
  · refine ⟨Finset.union_subset hsub (hD_sub.trans Finset.sdiff_subset), fun x hx => ?_⟩
    rcases hA0_basis.2 x hx with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, Finset.mem_union_left D ha, b, Finset.mem_union_left D hb, hab⟩

end Padding

section DiscreteMeasures

variable (A : Finset ℕ) (n k : ℕ)

/-- Empirical mean of `f(a / n)` over `a ∈ A`. -/
noncomputable def muSum (f : ℝ → ℝ) : ℝ :=
  (∑ a ∈ A, f ((a : ℝ) / (n : ℝ))) / (k : ℝ)

/-- Representation count `r_A(s) = #{(a, b) ∈ A × A : a + b = s}`. -/
def rA (s : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun p => p.1 + p.2 = s).card

/-- Convolution sum `(1 / k^2) ∑ s, r_A(s) * f(s / n)`. -/
noncomputable def muConvSum (f : ℝ → ℝ) : ℝ :=
  (∑ s ∈ Finset.range (2 * n + 1), (rA A s : ℝ) * f ((s : ℝ) / (n : ℝ))) / (k : ℝ) ^ 2

/-- Weights of the slack measure `σ`:
`(r_A(s) - 2)_+ / k^2` on `0 ≤ s ≤ n` and `r_A(s) / k^2` on `n < s ≤ 2n`. -/
noncomputable def wSigma (s : ℕ) : ℝ :=
  if s ≤ n then
    if rA A s ≤ 1 then 0 else ((rA A s : ℝ) - 2) / (k : ℝ) ^ 2
  else
    (rA A s : ℝ) / (k : ℝ) ^ 2

/-- Integral of `f` against `σ`. -/
noncomputable def sigSum (f : ℝ → ℝ) : ℝ :=
  ∑ s ∈ Finset.range (2 * n + 1), wSigma A n k s * f ((s : ℝ) / (n : ℝ))

/-- Unique-representation sums `S_1 = {s ≤ n : r_A(s) ≤ 1}`. -/
def S1Set : Finset ℕ :=
  (Finset.range (n + 1)).filter fun s => rA A s ≤ 1

/-- Real density parameter `λ = n / k^2`. -/
noncomputable def lamVal : ℝ := (n : ℝ) / (k : ℝ) ^ 2

lemma wSigma_nonneg (s : ℕ) : 0 ≤ wSigma A n k s := by
  unfold wSigma
  split_ifs with h1 h2
  · exact le_rfl
  · have h2r : (2 : ℝ) ≤ (rA A s : ℝ) := by exact_mod_cast (by omega : 2 ≤ rA A s)
    positivity
  · positivity

lemma wSigma_le_rA (s : ℕ) : wSigma A n k s ≤ (rA A s : ℝ) / (k : ℝ) ^ 2 := by
  unfold wSigma
  split_ifs with h1 h2
  · positivity
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · exact le_rfl

lemma muSum_one (hk : 1 ≤ k) (hAcard : A.card = k) :
    muSum A n k (fun _ => 1) = 1 := by
  unfold muSum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hAcard]
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  exact div_self hk_ne

lemma abs_muSum_le {f : ℝ → ℝ} {M : ℝ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAsub : A ⊆ Finset.range (n + 1)) (hAcard : A.card = k)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M) :
    |muSum A n k f| ≤ M := by
  unfold muSum
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]
  calc
    |∑ a ∈ A, f ((a : ℝ) / (n : ℝ))|
      ≤ ∑ a ∈ A, |f ((a : ℝ) / (n : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ A, M := by
      refine Finset.sum_le_sum fun a ha => hf _ ?_
      have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hAsub ha))
      refine ⟨div_nonneg (Nat.cast_nonneg a) hn_pos.le, div_le_one_of_le₀ ?_ hn_pos.le⟩
      exact_mod_cast han
    _ = M * k := by simp [hAcard, mul_comm]

lemma lamVal_nonneg : 0 ≤ lamVal n k := by
  unfold lamVal; positivity

lemma lamVal_le_one {A : Finset ℕ} {n k : ℕ} (hk : 1 ≤ k) (hAcard : A.card = k)
    (hAbasis : isAdd2Basis A n) : lamVal n k ≤ 1 := by
  unfold lamVal
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_one (pow_pos hk_pos 2)]
  have htri := two_mul_succ_le_card_mul_succ hAbasis
  rw [hAcard] at htri
  have hn_nat : n ≤ k ^ 2 := by
    have : 2 * k ^ 2 = k * k + k * k := by ring
    have : k * (k + 1) ≤ 2 * k ^ 2 := by nlinarith
    omega
  exact_mod_cast hn_nat

lemma rA_pos_of_le {A : Finset ℕ} {n : ℕ} (hAbasis : isAdd2Basis A n) {s : ℕ} (hs : s ≤ n) :
    1 ≤ rA A s := by
  rcases hAbasis.2 s hs with ⟨a, ha, b, hb, hab⟩
  exact Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩

lemma S1Set_card_le {A : Finset ℕ} {n k : ℕ} (hAcard : A.card = k) (hAbasis : isAdd2Basis A n) :
    (S1Set A n).card ≤ k := by
  have hsub : S1Set A n ⊆ A.image (2 * ·) := by
    intro s hs
    rw [S1Set, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hs
    rcases hAbasis.2 s hs.1 with ⟨a, ha, b, hb, hab⟩
    have hmem1 : (a, b) ∈ (A ×ˢ A).filter fun p => p.1 + p.2 = s :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    have hmem2 : (b, a) ∈ (A ×ˢ A).filter fun p => p.1 + p.2 = s :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by omega⟩
    have heq : (a, b) = (b, a) := Finset.card_le_one.mp hs.2 (a, b) hmem1 (b, a) hmem2
    have hab_eq : a = b := (Prod.ext_iff.mp heq).1
    rw [Finset.mem_image]
    exact ⟨a, ha, by omega⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq hAcard))

lemma muConvSum_eq_double_sum {A : Finset ℕ} {n k : ℕ} (hAsub : A ⊆ Finset.range (n + 1))
    (φ : ℝ → ℝ) :
    muConvSum A n k φ =
      (∑ a ∈ A, ∑ b ∈ A, φ (((a : ℝ) + (b : ℝ)) / (n : ℝ))) / (k : ℝ) ^ 2 := by
  unfold muConvSum
  congr 1
  have hmaps : ∀ p ∈ A ×ˢ A, p.1 + p.2 ∈ Finset.range (2 * n + 1) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    have ha' : p.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hAsub ha))
    have hb' : p.2 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hAsub hb))
    exact Finset.mem_range.mpr (by omega)
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun p : ℕ × ℕ => φ (((p.1 : ℝ) + (p.2 : ℝ)) / (n : ℝ)))
  rw [Finset.sum_product] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hin : ∑ x ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s), φ (((x.1 : ℝ) + x.2) / n) =
      ∑ _x ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s), φ ((s : ℝ) / n) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_eq : p.1 + p.2 = s := (Finset.mem_filter.mp hp).2
    have hp_cast : ((p.1 : ℝ) + (p.2 : ℝ)) = (s : ℝ) := by exact_mod_cast hp_eq
    rw [hp_cast]
  rw [hin]
  simp only [rA, Finset.sum_const, nsmul_eq_mul]

lemma muConvSum_sub_sigSum {A : Finset ℕ} {n k : ℕ} (hk : 1 ≤ k) (hAbasis : isAdd2Basis A n)
    (f : ℝ → ℝ) :
    muConvSum A n k f - sigSum A n k f =
      (2 / (k : ℝ) ^ 2) * (∑ s ∈ Finset.range (n + 1), f ((s : ℝ) / (n : ℝ))) -
        (1 / (k : ℝ) ^ 2) * (∑ s ∈ S1Set A n, f ((s : ℝ) / (n : ℝ))) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hsplit : Finset.range (2 * n + 1) =
      Finset.range (n + 1) ∪ (Finset.range (2 * n + 1) \ Finset.range (n + 1)) := by
    refine (Finset.union_sdiff_of_subset ?_).symm
    exact Finset.range_mono (by omega)
  have hdisj : Disjoint (Finset.range (n + 1))
      (Finset.range (2 * n + 1) \ Finset.range (n + 1)) := disjoint_sdiff_self_right
  unfold muConvSum sigSum
  rw [Finset.sum_div, ← Finset.sum_sub_distrib, hsplit, Finset.sum_union hdisj]
  have hhi : ∑ s ∈ Finset.range (2 * n + 1) \ Finset.range (n + 1),
      ((rA A s : ℝ) * f ((s : ℝ) / n) / k ^ 2 - wSigma A n k s * f ((s : ℝ) / n)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs_gt : ¬ s ≤ n := by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hs
      omega
    unfold wSigma
    simp only [hs_gt, ↓reduceIte]
    ring
  rw [hhi, add_zero]
  have hlo : ∑ s ∈ Finset.range (n + 1),
      ((rA A s : ℝ) * f ((s : ℝ) / n) / k ^ 2 - wSigma A n k s * f ((s : ℝ) / n)) =
      ∑ s ∈ Finset.range (n + 1),
        (2 / (k : ℝ) ^ 2 - (if rA A s ≤ 1 then 1 / (k : ℝ) ^ 2 else 0)) * f ((s : ℝ) / n) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_le : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hr1 : 1 ≤ rA A s := rA_pos_of_le hAbasis hs_le
    unfold wSigma
    simp only [hs_le, ↓reduceIte]
    by_cases hle1 : rA A s ≤ 1
    · have hr_eq : (rA A s : ℝ) = 1 := by exact_mod_cast (by omega : rA A s = 1)
      simp only [hle1, ↓reduceIte, hr_eq]
      ring
    · simp only [hle1, ↓reduceIte]
      ring
  rw [hlo]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  have hrew : ∑ x ∈ Finset.range (n + 1), (if rA A x ≤ 1 then 1 / (k : ℝ) ^ 2 else 0) * f ((x : ℝ) / n) =
      (1 / (k : ℝ) ^ 2) * ∑ x ∈ S1Set A n, f ((x : ℝ) / n) := by
    have hite : ∀ x : ℕ, (if rA A x ≤ 1 then 1 / (k : ℝ) ^ 2 else 0) * f ((x : ℝ) / n) =
        if rA A x ≤ 1 then (1 / (k : ℝ) ^ 2) * f ((x : ℝ) / n) else 0 := by
      intro x; split_ifs <;> ring
    simp_rw [hite, S1Set, ← Finset.sum_filter, Finset.mul_sum]
  exact hrew

end DiscreteMeasures

section LipschitzRiemann

/-- Error functional `Δ(f) = (μ*μ)(f) - σ(f) - 2 λ ∫₀¹ f(x) dx`. -/
noncomputable def deltaSum (A : Finset ℕ) (n k : ℕ) (f : ℝ → ℝ) : ℝ :=
  muConvSum A n k f - sigSum A n k f - 2 * lamVal n k * ∫ x in (0 : ℝ)..1, f x

lemma abs_riemann_left_sub_integral {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {M1 : ℝ}
    (_hM1_nn : 0 ≤ M1)
    (hfcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hLip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ M1 * |x - y|) :
    |((∑ s ∈ Finset.range n, f ((s : ℝ) / (n : ℝ))) / (n : ℝ)) -
        ∫ x in (0 : ℝ)..1, f x| ≤ M1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let a : ℕ → ℝ := fun s => (s : ℝ) / (n : ℝ)
  have hint_sub : ∀ s < n, IntervalIntegrable f MeasureTheory.volume (a s) (a (s + 1)) := by
    intro s hs
    have hle : a s ≤ a (s + 1) := by
      simp only [a]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ s) hn_pos.le
    refine (hfcont.mono ?_).intervalIntegrable_of_Icc hle
    refine Set.Icc_subset_Icc ?_ ?_
    · simp only [a]; positivity
    · simp only [a]
      exact div_le_one_of_le₀ (by exact_mod_cast (by omega : s + 1 ≤ n)) hn_pos.le
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint_sub
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = 1 := by simp [a, div_self hn_ne]
  rw [ha0, han] at hsplit
  have hdiv : (∑ s ∈ Finset.range n, f ((s : ℝ) / (n : ℝ))) / (n : ℝ) - ∫ x in (0 : ℝ)..1, f x =
      ∑ s ∈ Finset.range n,
        (∫ x in a s..a (s + 1), (f (a s) - f x)) := by
    rw [← hsplit, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_lt : s < n := Finset.mem_range.mp hs
    have hconst : f (a s) / (n : ℝ) = ∫ _ in a s..a (s + 1), f (a s) := by
      rw [intervalIntegral.integral_const]
      have hlen : a (s + 1) - a s = 1 / (n : ℝ) := by
        simp only [a, Nat.cast_add, Nat.cast_one]
        ring
      rw [hlen, smul_eq_mul]
      ring
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub s hs_lt)]
  rw [hdiv]
  calc
    |∑ s ∈ Finset.range n, ∫ x in a s..a (s + 1), (f (a s) - f x)|
      ≤ ∑ s ∈ Finset.range n, |∫ x in a s..a (s + 1), (f (a s) - f x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.range n, (M1 / (2 * (n : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hs_lt : s < n := Finset.mem_range.mp hs
      have hle : a s ≤ a (s + 1) := by
        simp only [a]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ s) hn_pos.le
      have hint_abs : IntervalIntegrable (fun x => |f (a s) - f x|) MeasureTheory.volume (a s) (a (s + 1)) :=
        (intervalIntegrable_const.sub (hint_sub s hs_lt)).abs
      have hint_id : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume (a s) (a (s + 1)) :=
        continuous_id.intervalIntegrable _ _
      have hint_lin : IntervalIntegrable (fun x => M1 * (x - a s)) MeasureTheory.volume (a s) (a (s + 1)) :=
        (hint_id.sub intervalIntegrable_const).const_mul M1
      have hmono : (∫ x in a s..a (s + 1), |f (a s) - f x|) ≤
          ∫ x in a s..a (s + 1), M1 * (x - a s) := by
        refine intervalIntegral.integral_mono_on hle hint_abs hint_lin fun x hx => ?_
        have has_mem : a s ∈ Set.Icc (0 : ℝ) 1 := by
          simp only [a, Set.mem_Icc]
          exact ⟨div_nonneg (Nat.cast_nonneg s) hn_pos.le,
            div_le_one_of_le₀ (by exact_mod_cast hs_lt.le) hn_pos.le⟩
        have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
          have ha0_le : 0 ≤ a s := by simp only [a]; positivity
          have ha1_le : a (s + 1) ≤ 1 := by
            simp only [a]
            exact div_le_one_of_le₀ (by exact_mod_cast hs_lt) hn_pos.le
          exact ⟨ha0_le.trans hx.1, hx.2.trans ha1_le⟩
        have hlip := hLip (a s) has_mem x hx_mem
        have habs : |a s - x| = x - a s := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        rwa [habs] at hlip
      have heval : ∫ x in a s..a (s + 1), M1 * (x - a s) = M1 / (2 * (n : ℝ) ^ 2) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub hint_id intervalIntegrable_const,
          integral_id, intervalIntegral.integral_const, smul_eq_mul]
        have : a (s + 1) = a s + 1 / (n : ℝ) := by
          simp only [a, Nat.cast_add, Nat.cast_one]; ring
        rw [this]
        field_simp
        ring
      exact (intervalIntegral.abs_integral_le_integral_abs hle).trans (hmono.trans heval.le)
    _ = M1 / (2 * (n : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

private lemma delta_split_alg {n k : ℝ} (hn : n ≠ 0) (hk : k ≠ 0) (Ssum F1 Tsum Ival : ℝ) :
    (2 / k ^ 2) * Ssum + (2 / k ^ 2) * F1 - (1 / k ^ 2) * Tsum - 2 * (n / k ^ 2) * Ival =
      (2 * n / k ^ 2) * (Ssum / n - Ival) + (2 / k ^ 2) * F1 - (1 / k ^ 2) * Tsum := by
  field_simp; ring

/-- **Lemma 2 (`|Δ(f)| ≤ M0 / k + (M1 + 2 M0) / k^2`)** for any bounded `M1`-Lipschitz
function on `[0, 1]`. -/
lemma abs_deltaSum_le {A : Finset ℕ} {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAcard : A.card = k) (hAbasis : isAdd2Basis A n)
    {f : ℝ → ℝ} {M0 M1 : ℝ} (hM0_nn : 0 ≤ M0) (hM1_nn : 0 ≤ M1)
    (hfcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M0)
    (hf1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ M1 * |x - y|) :
    |deltaSum A n k f| ≤ M0 / (k : ℝ) + (M1 + 2 * M0) / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold deltaSum lamVal
  rw [muConvSum_sub_sigSum hk hAbasis, Finset.sum_range_succ, mul_add]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [div_self hn_ne]
  have hid : (2 / (k : ℝ) ^ 2) * (∑ s ∈ Finset.range n, f ((s : ℝ) / n)) +
      (2 / (k : ℝ) ^ 2) * f 1 - (1 / (k : ℝ) ^ 2) * (∑ s ∈ S1Set A n, f ((s : ℝ) / n)) -
      2 * ((n : ℝ) / (k : ℝ) ^ 2) * (∫ x in (0 : ℝ)..1, f x) =
      (2 * (n : ℝ) / (k : ℝ) ^ 2) *
        ((∑ s ∈ Finset.range n, f ((s : ℝ) / n)) / (n : ℝ) - ∫ x in (0 : ℝ)..1, f x) +
      (2 / (k : ℝ) ^ 2) * f 1 - (1 / (k : ℝ) ^ 2) * (∑ s ∈ S1Set A n, f ((s : ℝ) / n)) :=
    delta_split_alg hn_ne hk_ne _ _ _ _
  rw [hid]
  have hterm1 : |(2 * (n : ℝ) / (k : ℝ) ^ 2) *
      ((∑ s ∈ Finset.range n, f ((s : ℝ) / n)) / (n : ℝ) - ∫ x in (0 : ℝ)..1, f x)| ≤
      M1 / (k : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hri := abs_riemann_left_sub_integral hn hM1_nn hfcont hf1
    have hmul := mul_le_mul_of_nonneg_left hri (by positivity : 0 ≤ 2 * (n : ℝ) / (k : ℝ) ^ 2)
    have hsimp : 2 * (n : ℝ) / (k : ℝ) ^ 2 * (M1 / (2 * (n : ℝ))) = M1 / (k : ℝ) ^ 2 := by
      field_simp
    exact hmul.trans_eq hsimp
  have hterm2 : |(2 / (k : ℝ) ^ 2) * f 1| ≤ 2 * M0 / (k : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left (hf0 1 ⟨zero_le_one, le_rfl⟩)
      (by positivity : 0 ≤ 2 / (k : ℝ) ^ 2)
    exact hmul.trans_eq (by ring)
  have hterm3 : |(1 / (k : ℝ) ^ 2) * ∑ s ∈ S1Set A n, f ((s : ℝ) / n)| ≤ M0 / (k : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum : |∑ s ∈ S1Set A n, f ((s : ℝ) / n)| ≤ (S1Set A n).card * M0 := by
      calc
        |∑ s ∈ S1Set A n, f ((s : ℝ) / n)| ≤ ∑ s ∈ S1Set A n, |f ((s : ℝ) / n)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ S1Set A n, M0 := by
          refine Finset.sum_le_sum fun s hs => hf0 _ ?_
          rw [S1Set, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hs
          exact ⟨div_nonneg (Nat.cast_nonneg s) hn_pos.le,
            div_le_one_of_le₀ (by exact_mod_cast hs.1) hn_pos.le⟩
        _ = (S1Set A n).card * M0 := by simp [nsmul_eq_mul]
    have hcard_le : ((S1Set A n).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast S1Set_card_le hAcard hAbasis
    have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (k : ℝ) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hM0_nn)
      (by positivity : 0 ≤ 1 / (k : ℝ) ^ 2)
    have h3 : 1 / (k : ℝ) ^ 2 * ((k : ℝ) * M0) = M0 / (k : ℝ) := by field_simp
    exact h1.trans (h2.trans h3.le)
  have htri :
      |(2 * (n : ℝ) / (k : ℝ) ^ 2) *
          ((∑ s ∈ Finset.range n, f ((s : ℝ) / n)) / (n : ℝ) - ∫ x in (0 : ℝ)..1, f x) +
          (2 / (k : ℝ) ^ 2) * f 1 -
          (1 / (k : ℝ) ^ 2) * ∑ s ∈ S1Set A n, f ((s : ℝ) / n)| ≤
        M1 / (k : ℝ) ^ 2 + 2 * M0 / (k : ℝ) ^ 2 + M0 / (k : ℝ) :=
    (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)) hterm3)
  exact htri.trans_eq (by ring)

end LipschitzRiemann

section TestFunctions

lemma abs_cos_sub_cos_mul_le (w x y : ℝ) : |Real.cos (w * x) - Real.cos (w * y)| ≤ |w| * |x - y| := by
  calc
    |Real.cos (w * x) - Real.cos (w * y)| ≤ |w * x - w * y| := Real.abs_cos_sub_cos_le _ _
    _ = |w| * |x - y| := by rw [← mul_sub, abs_mul]

lemma abs_sin_sub_sin_mul_le (w x y : ℝ) : |Real.sin (w * x) - Real.sin (w * y)| ≤ |w| * |x - y| := by
  calc
    |Real.sin (w * x) - Real.sin (w * y)| ≤ |w * x - w * y| := Real.abs_sin_sub_sin_le _ _
    _ = |w| * |x - y| := by rw [← mul_sub, abs_mul]

lemma abs_lin_trig_le (w cp sp : ℝ) (hunit : cp ^ 2 + sp ^ 2 = 1) (z : ℝ) :
    |cp * Real.cos (w * z) + sp * Real.sin (w * z)| ≤ 1 := by
  rw [abs_le]
  have hsq : (cp * Real.cos (w * z) + sp * Real.sin (w * z)) ^ 2 ≤ 1 := by
    have hcs : (cp * Real.cos (w * z) + sp * Real.sin (w * z)) ^ 2 ≤
        (cp ^ 2 + sp ^ 2) * (Real.cos (w * z) ^ 2 + Real.sin (w * z) ^ 2) := by
      nlinarith [sq_nonneg (cp * Real.sin (w * z) - sp * Real.cos (w * z))]
    rw [hunit, Real.cos_sq_add_sin_sq, mul_one] at hcs
    exact hcs
  constructor <;> nlinarith

lemma abs_lin_trig_sub_le (w cp sp : ℝ) (hunit : cp ^ 2 + sp ^ 2 = 1) (x y : ℝ) :
    |(cp * Real.cos (w * x) + sp * Real.sin (w * x)) -
        (cp * Real.cos (w * y) + sp * Real.sin (w * y))| ≤ |w| * |x - y| := by
  -- Use MVT on `g(t) = cp * cos(w * t) + sp * sin(w * t)`
  rcases eq_or_ne x y with rfl | hne
  · simp
  let g : ℝ → ℝ := fun t => cp * Real.cos (w * t) + sp * Real.sin (w * t)
  let g' : ℝ → ℝ := fun t => (-cp * w) * Real.sin (w * t) + (sp * w) * Real.cos (w * t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hmul : HasDerivAt (fun s => w * s) w t := by
      simpa using (hasDerivAt_id t).const_mul w
    have h1 : HasDerivAt (fun s => Real.cos (w * s)) (-Real.sin (w * t) * w) t :=
      hmul.cos
    have h2 : HasDerivAt (fun s => Real.sin (w * s)) (Real.cos (w * t) * w) t :=
      hmul.sin
    exact ((h1.const_mul cp).add (h2.const_mul sp)).congr_deriv (by simp only [g']; ring)
  have hg'_bd : ∀ t : ℝ, |g' t| ≤ |w| := by
    intro t
    have hsq : (g' t) ^ 2 ≤ w ^ 2 := by
      have hcs : (g' t) ^ 2 ≤ (cp ^ 2 + sp ^ 2) * w ^ 2 *
          (Real.sin (w * t) ^ 2 + Real.cos (w * t) ^ 2) := by
        simp only [g']
        nlinarith [sq_nonneg (cp * w * Real.cos (w * t) + sp * w * Real.sin (w * t))]
      rw [hunit, one_mul, Real.sin_sq_add_cos_sq, mul_one] at hcs
      exact hcs
    exact abs_le.mpr (abs_le_of_sq_le_sq' (hsq.trans (le_of_eq (sq_abs w).symm)) (abs_nonneg w))
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · rcases exists_hasDerivAt_eq_slope g g' hxy (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t) with ⟨c, _, hc⟩
    have hslope : g y - g x = g' c * (y - x) := by
      rw [eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hc
      linarith
    rw [abs_sub_comm (g x) (g y), hslope, abs_mul, abs_sub_comm y x]
    exact mul_le_mul_of_nonneg_right (hg'_bd c) (abs_nonneg _)
  · rcases exists_hasDerivAt_eq_slope g g' hyx (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t) with ⟨c, _, hc⟩
    have hslope : g x - g y = g' c * (x - y) := by
      rw [eq_div_iff (sub_ne_zero.mpr hyx.ne')] at hc
      linarith
    rw [hslope, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg'_bd c) (abs_nonneg _)

lemma abs_exp_le_max (α : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Real.exp (α * x)| ≤ max 1 (Real.exp α) := by
  rw [abs_of_pos (Real.exp_pos _)]
  by_cases hα : 0 ≤ α
  · exact le_trans (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])) (le_max_right _ _)
  · have hα' : α ≤ 0 := le_of_not_ge hα
    calc
      Real.exp (α * x) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, hα'])
      _ = 1 := Real.exp_zero
      _ ≤ max 1 (Real.exp α) := le_max_left _ _

lemma abs_exp_sub_exp_mul_le (α : ℝ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |Real.exp (α * x) - Real.exp (α * y)| ≤ |α| * max 1 (Real.exp α) * |x - y| := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  let g : ℝ → ℝ := fun t => Real.exp (α * t)
  let g' : ℝ → ℝ := fun t => α * Real.exp (α * t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hmul : HasDerivAt (fun s => α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    exact hmul.exp.congr_deriv (by simp only [g']; ring)
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ |α| * max 1 (Real.exp α) := by
    intro t ht
    simp only [g', abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_exp_le_max α ht) (abs_nonneg α)
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · rcases exists_hasDerivAt_eq_slope g g' hxy (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t) with ⟨c, hc, hc_eq⟩
    have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
    have hslope : g y - g x = g' c * (y - x) := by
      rw [eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hc_eq
      linarith
    rw [abs_sub_comm (g x) (g y), hslope, abs_mul, abs_sub_comm y x]
    exact mul_le_mul_of_nonneg_right (hbd c hc_mem) (abs_nonneg _)
  · rcases exists_hasDerivAt_eq_slope g g' hyx (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t) with ⟨c, hc, hc_eq⟩
    have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.trans hc.1.le, hc.2.le.trans hx.2⟩
    have hslope : g x - g y = g' c * (x - y) := by
      rw [eq_div_iff (sub_ne_zero.mpr hyx.ne')] at hc_eq
      linarith
    rw [hslope, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbd c hc_mem) (abs_nonneg _)

lemma integral_cos_mul_unit {w : ℝ} (hw : w ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (w * x) = Real.sin w / w := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos hw, mul_zero, mul_one,
    integral_cos, Real.sin_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]

lemma integral_sin_mul_unit {w : ℝ} (hw : w ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.sin (w * x) = (1 - Real.cos w) / w := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin hw, mul_zero, mul_one,
    integral_sin, Real.cos_zero, smul_eq_mul, div_eq_inv_mul]

lemma integral_exp_mul_unit {α : ℝ} (hα : α ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.exp (α * x) = (Real.exp α - 1) / α := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hα, mul_zero, mul_one,
    integral_exp, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]

end TestFunctions

section ConstraintBounds

variable {A : Finset ℕ} {n k : ℕ}

noncomputable def cFreq (A : Finset ℕ) (n k : ℕ) (w : ℝ) : ℝ :=
  muSum A n k fun x => Real.cos (w * x)

noncomputable def sFreq (A : Finset ℕ) (n k : ℕ) (w : ℝ) : ℝ :=
  muSum A n k fun x => Real.sin (w * x)

noncomputable def rFreq (A : Finset ℕ) (n k : ℕ) (w : ℝ) : ℝ :=
  cFreq A n k w ^ 2 + sFreq A n k w ^ 2

noncomputable def ireVal (w : ℝ) : ℝ := Real.sin w / w
noncomputable def iimVal (w : ℝ) : ℝ := (1 - Real.cos w) / w
noncomputable def inabsVal (w : ℝ) : ℝ := Real.sqrt (ireVal w ^ 2 + iimVal w ^ 2)
noncomputable def iexpVal (α : ℝ) : ℝ := (Real.exp α - 1) / α
noncomputable def mexpVal (α : ℝ) : ℝ := max 1 (Real.exp α)

lemma cFreq_mem_Icc (hk : 1 ≤ k) (hn : 1 ≤ n) (hAsub : A ⊆ Finset.range (n + 1))
    (hAcard : A.card = k) (w : ℝ) : cFreq A n k w ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_muSum_le A n k hk hn hAsub hAcard fun _ _ => Real.abs_cos_le_one _)

lemma sFreq_mem_Icc (hk : 1 ≤ k) (hn : 1 ≤ n) (hAsub : A ⊆ Finset.range (n + 1))
    (hAcard : A.card = k) (w : ℝ) : sFreq A n k w ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_muSum_le A n k hk hn hAsub hAcard fun _ _ => Real.abs_sin_le_one _)

lemma sFreq_nonneg_of_le_pi (hk : 1 ≤ k) (hn : 1 ≤ n) (hAsub : A ⊆ Finset.range (n + 1))
    {w : ℝ} (hw0 : 0 ≤ w) (hwpi : w ≤ Real.pi) : 0 ≤ sFreq A n k w := by
  unfold sFreq muSum
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine div_nonneg (Finset.sum_nonneg fun a ha => ?_) hk_pos.le
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hAsub ha))
  have hx0 : 0 ≤ (a : ℝ) / n := div_nonneg (Nat.cast_nonneg a) hn_pos.le
  have hx1 : (a : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast han) hn_pos.le
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hw0 hx0) (by nlinarith)

lemma rFreq_nonneg (w : ℝ) : 0 ≤ rFreq A n k w := by
  unfold rFreq; positivity

lemma rFreq_le_one (hk : 1 ≤ k) (_hn : 1 ≤ n) (_hAsub : A ⊆ Finset.range (n + 1))
    (hAcard : A.card = k) (w : ℝ) : rFreq A n k w ≤ 1 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : rFreq A n k w =
      (∑ a ∈ A, ∑ b ∈ A, Real.cos (w * ((a : ℝ) / n - (b : ℝ) / n))) / (k : ℝ) ^ 2 := by
    unfold rFreq cFreq sFreq muSum
    have hcos_sub : ∀ a b : ℕ, Real.cos (w * ((a : ℝ) / n)) * Real.cos (w * ((b : ℝ) / n)) +
        Real.sin (w * ((a : ℝ) / n)) * Real.sin (w * ((b : ℝ) / n)) =
        Real.cos (w * ((a : ℝ) / n - (b : ℝ) / n)) := by
      intro a b
      rw [mul_sub, Real.cos_sub]
    have hc2 : ((∑ a ∈ A, Real.cos (w * ((a : ℝ) / n))) / (k : ℝ)) ^ 2 =
        (∑ a ∈ A, ∑ b ∈ A, Real.cos (w * ((a : ℝ) / n)) * Real.cos (w * ((b : ℝ) / n))) /
          (k : ℝ) ^ 2 := by
      rw [div_pow, sq (∑ a ∈ A, Real.cos (w * ((a : ℝ) / n))), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    have hs2 : ((∑ a ∈ A, Real.sin (w * ((a : ℝ) / n))) / (k : ℝ)) ^ 2 =
        (∑ a ∈ A, ∑ b ∈ A, Real.sin (w * ((a : ℝ) / n)) * Real.sin (w * ((b : ℝ) / n))) /
          (k : ℝ) ^ 2 := by
      rw [div_pow, sq (∑ a ∈ A, Real.sin (w * ((a : ℝ) / n))), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hc2, hs2, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => hcos_sub a b
  rw [hsum, div_le_one (pow_pos hk_pos 2)]
  calc
    ∑ a ∈ A, ∑ b ∈ A, Real.cos (w * ((a : ℝ) / n - (b : ℝ) / n))
      ≤ ∑ a ∈ A, ∑ _b ∈ A, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Real.cos_le_one _
    _ = (k : ℝ) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hAcard, sq]

lemma abs_q_le_one (hk : 1 ≤ k) (hn : 1 ≤ n) (hAsub : A ⊆ Finset.range (n + 1))
    (hAcard : A.card = k) (w : ℝ) :
    |cFreq A n k w ^ 2| ≤ 1 ∧ |sFreq A n k w ^ 2| ≤ 1 ∧ |cFreq A n k w * sFreq A n k w| ≤ 1 := by
  have hc := abs_le.mpr (cFreq_mem_Icc hk hn hAsub hAcard w)
  have hs := abs_le.mpr (sFreq_mem_Icc hk hn hAsub hAcard w)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hc
  · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs
  · rw [abs_mul]; nlinarith [abs_nonneg (cFreq A n k w), abs_nonneg (sFreq A n k w)]

lemma muConvSum_one (hk : 1 ≤ k) (hAsub : A ⊆ Finset.range (n + 1)) (hAcard : A.card = k) :
    muConvSum A n k (fun _ => 1) = 1 := by
  rw [muConvSum_eq_double_sum hAsub]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hAcard]
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp

lemma muConvSum_id (hk : 1 ≤ k) (hAsub : A ⊆ Finset.range (n + 1)) (hAcard : A.card = k) :
    muConvSum A n k id = 2 * muSum A n k id := by
  rw [muConvSum_eq_double_sum hAsub]
  unfold muSum
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hrew : ∀ a b : ℕ, id (((a : ℝ) + (b : ℝ)) / (n : ℝ)) =
      (a : ℝ) / (n : ℝ) + (b : ℝ) / (n : ℝ) := by
    intro a b; simp [id]; ring
  simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hAcard]
  have h1 : (∑ x ∈ A, (x : ℝ) / (n : ℝ) * (k : ℝ)) = (k : ℝ) * ∑ a ∈ A, (a : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_mul, mul_comm]
  have h2 : (∑ x ∈ A, (k : ℝ) * ((x : ℝ) / (n : ℝ))) = (k : ℝ) * ∑ a ∈ A, (a : ℝ) / (n : ℝ) := by
    rw [← Finset.mul_sum]
  rw [h2, show (k : ℝ) * (∑ a ∈ A, (a : ℝ) / (n : ℝ)) + (k : ℝ) * (∑ x ∈ A, (x : ℝ) / (n : ℝ)) =
      2 * (k : ℝ) * ∑ a ∈ A, (a : ℝ) / (n : ℝ) by ring]
  simp only [id_eq]
  field_simp

lemma muConvSum_cos (hAsub : A ⊆ Finset.range (n + 1)) (w : ℝ) :
    muConvSum A n k (fun z => Real.cos (w * z)) =
      cFreq A n k w ^ 2 - sFreq A n k w ^ 2 := by
  rw [muConvSum_eq_double_sum hAsub]
  unfold cFreq sFreq muSum
  have hid : ∀ a b : ℕ, Real.cos (w * (((a : ℝ) + (b : ℝ)) / (n : ℝ))) =
      Real.cos (w * ((a : ℝ) / n)) * Real.cos (w * ((b : ℝ) / n)) -
      Real.sin (w * ((a : ℝ) / n)) * Real.sin (w * ((b : ℝ) / n)) := by
    intro a b
    have : w * (((a : ℝ) + b) / n) = w * ((a : ℝ) / n) + w * ((b : ℝ) / n) := by ring
    rw [this, Real.cos_add]
  simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma muConvSum_sin (hAsub : A ⊆ Finset.range (n + 1)) (w : ℝ) :
    muConvSum A n k (fun z => Real.sin (w * z)) =
      2 * (cFreq A n k w * sFreq A n k w) := by
  rw [muConvSum_eq_double_sum hAsub]
  unfold cFreq sFreq muSum
  have hid : ∀ a b : ℕ, Real.sin (w * (((a : ℝ) + (b : ℝ)) / (n : ℝ))) =
      Real.sin (w * ((a : ℝ) / n)) * Real.cos (w * ((b : ℝ) / n)) +
      Real.cos (w * ((a : ℝ) / n)) * Real.sin (w * ((b : ℝ) / n)) := by
    intro a b
    have : w * (((a : ℝ) + b) / n) = w * ((a : ℝ) / n) + w * ((b : ℝ) / n) := by ring
    rw [this, Real.sin_add]
  simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma muConvSum_lin_trig (hAsub : A ⊆ Finset.range (n + 1)) (w cp sp : ℝ) :
    muConvSum A n k (fun z => cp * Real.cos (w * z) + sp * Real.sin (w * z)) =
      cp * (cFreq A n k w ^ 2 - sFreq A n k w ^ 2) +
      sp * (2 * (cFreq A n k w * sFreq A n k w)) := by
  rw [muConvSum_eq_double_sum hAsub]
  have hlin : (∑ a ∈ A, ∑ b ∈ A, (cp * Real.cos (w * (((a : ℝ) + b) / n)) +
      sp * Real.sin (w * (((a : ℝ) + b) / n)))) / (k : ℝ) ^ 2 =
      cp * muConvSum A n k (fun z => Real.cos (w * z)) +
      sp * muConvSum A n k (fun z => Real.sin (w * z)) := by
    rw [muConvSum_eq_double_sum hAsub, muConvSum_eq_double_sum hAsub]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hlin, muConvSum_cos hAsub, muConvSum_sin hAsub]

lemma muConvSum_exp (hAsub : A ⊆ Finset.range (n + 1)) (α : ℝ) :
    muConvSum A n k (fun z => Real.exp (α * z)) =
      (muSum A n k (fun x => Real.exp (α * x))) ^ 2 := by
  rw [muConvSum_eq_double_sum hAsub]
  unfold muSum
  have hid : ∀ a b : ℕ, Real.exp (α * (((a : ℝ) + b) / n)) =
      Real.exp (α * ((a : ℝ) / n)) * Real.exp (α * ((b : ℝ) / n)) := by
    intro a b
    have : α * (((a : ℝ) + b) / n) = α * ((a : ℝ) / n) + α * ((b : ℝ) / n) := by ring
    rw [this, Real.exp_add]
  simp_rw [hid, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-! ### Individual Primal Constraints (Lemmas 3 & 4) -/

lemma mu_const_eq (hk : 1 ≤ k) (hAcard : A.card = k) :
    muSum A n k (fun _ => 1) = 1 := muSum_one A n k hk hAcard

lemma sig_const_lam2_err (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAcard : A.card = k) (hAbasis : isAdd2Basis A n) :
    |sigSum A n k (fun _ => 1) + 2 * lamVal n k - 1| ≤
      1 / (k : ℝ) + 2 / (k : ℝ) ^ 2 := by
  have hd := abs_deltaSum_le (A := A) (n := n) (k := k) hk hn hAcard hAbasis
    (f := fun _ => (1 : ℝ)) (M0 := 1) (M1 := 0) zero_le_one le_rfl continuousOn_const
    (fun _ _ => by norm_num) (fun _ _ _ _ => by simp)
  unfold deltaSum at hd
  rw [muConvSum_one hk hAbasis.1 hAcard, intervalIntegral.integral_const, sub_zero, one_smul] at hd
  have hneg : sigSum A n k (fun _ => 1) + 2 * lamVal n k - 1 =
      -(1 - sigSum A n k (fun _ => 1) - 2 * lamVal n k * 1) := by ring
  rw [hneg, abs_neg]
  simpa using hd

lemma moment1_err (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAcard : A.card = k) (hAbasis : isAdd2Basis A n) :
    |2 * muSum A n k id - sigSum A n k id - lamVal n k| ≤
      1 / (k : ℝ) + 3 / (k : ℝ) ^ 2 := by
  have hd := abs_deltaSum_le (A := A) (n := n) (k := k) hk hn hAcard hAbasis
    (f := id) (M0 := 1) (M1 := 1) zero_le_one zero_le_one continuous_id.continuousOn
    (fun x hx => by simp only [id_eq, abs_le]; constructor <;> linarith [hx.1, hx.2])
    (fun x _ y _ => by simp)
  unfold deltaSum at hd
  rw [muConvSum_id hk hAbasis.1 hAcard] at hd
  simp only [id_eq] at hd
  rw [integral_id] at hd
  rw [show 2 * lamVal n k * ((1 ^ 2 - 0 ^ 2) / 2) = lamVal n k by ring,
    show (1 + 2 * 1 : ℝ) = 3 by norm_num] at hd
  exact hd

lemma fourier_re_err (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAcard : A.card = k) (hAbasis : isAdd2Basis A n)
    {w : ℝ} (hw : w ≠ 0) :
    |cFreq A n k w ^ 2 - sFreq A n k w ^ 2 - 2 * lamVal n k * ireVal w -
        sigSum A n k (fun z => Real.cos (w * z))| ≤
      1 / (k : ℝ) + (|w| + 2) / (k : ℝ) ^ 2 := by
  have hcont : ContinuousOn (fun z => Real.cos (w * z)) (Set.Icc 0 1) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hd := abs_deltaSum_le (A := A) (n := n) (k := k) hk hn hAcard hAbasis
    zero_le_one (abs_nonneg w) hcont
    (fun _ _ => Real.abs_cos_le_one _)
    (fun x _ y _ => abs_cos_sub_cos_mul_le w x y)
  unfold deltaSum at hd
  rw [muConvSum_cos hAbasis.1 w, integral_cos_mul_unit hw] at hd
  unfold ireVal
  have heq : cFreq A n k w ^ 2 - sFreq A n k w ^ 2 - 2 * lamVal n k * (Real.sin w / w) -
      sigSum A n k (fun z => Real.cos (w * z)) =
      cFreq A n k w ^ 2 - sFreq A n k w ^ 2 - sigSum A n k (fun z => Real.cos (w * z)) -
        2 * lamVal n k * (Real.sin w / w) := by ring
  rw [heq]
  simpa using hd

lemma fourier_im_err (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAcard : A.card = k) (hAbasis : isAdd2Basis A n)
    {w : ℝ} (hw : w ≠ 0) :
    |2 * (cFreq A n k w * sFreq A n k w) - 2 * lamVal n k * iimVal w -
        sigSum A n k (fun z => Real.sin (w * z))| ≤
      1 / (k : ℝ) + (|w| + 2) / (k : ℝ) ^ 2 := by
  have hcont : ContinuousOn (fun z => Real.sin (w * z)) (Set.Icc 0 1) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hd := abs_deltaSum_le (A := A) (n := n) (k := k) hk hn hAcard hAbasis
    zero_le_one (abs_nonneg w) hcont
    (fun x _ => Real.abs_sin_le_one _)
    (fun x _ y _ => abs_sin_sub_sin_mul_le w x y)
  unfold deltaSum at hd
  rw [muConvSum_sin hAbasis.1 w, integral_sin_mul_unit hw] at hd
  unfold iimVal
  have heq : 2 * (cFreq A n k w * sFreq A n k w) - 2 * lamVal n k * ((1 - Real.cos w) / w) -
      sigSum A n k (fun z => Real.sin (w * z)) =
      2 * (cFreq A n k w * sFreq A n k w) - sigSum A n k (fun z => Real.sin (w * z)) -
        2 * lamVal n k * ((1 - Real.cos w) / w) := by ring
  rw [heq]
  simpa using hd

lemma fourier_r_eq (w : ℝ) :
    cFreq A n k w ^ 2 + sFreq A n k w ^ 2 - rFreq A n k w = 0 := by
  unfold rFreq; ring

/-- **Lemma 3(3) / 4(5) (Bootstrap prefix bound)**:
When `56 / 125 ≤ λ = n / k^2` and `0 < xm ≤ 1`,
`μ([0, xm]) ≥ b0 - (1 / b0) / k` where `b0 = √(2 * (56/125) * xm)`. -/
lemma boot_bound (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAbasis : isAdd2Basis A n)
    (hlam : (56 / 125 : ℝ) ≤ lamVal n k) {xm : ℝ} (hxm_pos : 0 < xm) (hxm_le : xm ≤ 1) :
    Real.sqrt (2 * (56 / 125) * xm) - (1 / Real.sqrt (2 * (56 / 125) * xm)) / (k : ℝ) ≤
      muSum A n k (fun x => if x ≤ xm then 1 else 0) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let M : ℕ := Nat.floor (xm * (n : ℝ))
  let B : Finset ℕ := A.filter fun a => a ≤ M
  have hBbasis : isAdd2Basis B M := by
    refine ⟨?_, fun s hs => ?_⟩
    · intro a ha
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (Finset.mem_filter.mp ha).2
    · rcases hAbasis.2 s (hs.trans (Nat.floor_le_of_le (by nlinarith))) with ⟨a, ha, b, hb, hab⟩
      have haM : a ≤ M := by omega
      have hbM : b ≤ M := by omega
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, haM⟩, b, Finset.mem_filter.mpr ⟨hb, hbM⟩, hab⟩
  have htri : 2 * (M + 1) ≤ B.card * (B.card + 1) :=
    two_mul_succ_le_card_mul_succ hBbasis
  have hfloor : xm * (n : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one (xm * (n : ℝ))
  let b0 : ℝ := Real.sqrt (2 * (56 / 125) * xm)
  have hb0_pos : 0 < b0 := Real.sqrt_pos.mpr (by positivity)
  have hb0_sq : b0 ^ 2 = 2 * (56 / 125) * xm := Real.sq_sqrt (by positivity)
  have hlam_mul : (56 / 125 : ℝ) * (k : ℝ) ^ 2 ≤ (n : ℝ) := by
    unfold lamVal at hlam
    rwa [le_div_iff₀ (pow_pos hk_pos 2)] at hlam
  have hquad : (b0 * (k : ℝ)) ^ 2 < ((B.card : ℝ) + 1 / 2) ^ 2 := by
    have h1 : (b0 * (k : ℝ)) ^ 2 ≤ 2 * xm * (n : ℝ) := by
      calc
        (b0 * (k : ℝ)) ^ 2 = (2 * (56 / 125) * xm) * (k : ℝ) ^ 2 := by rw [mul_pow, hb0_sq]
        _ = 2 * xm * ((56 / 125) * (k : ℝ) ^ 2) := by ring
        _ ≤ 2 * xm * (n : ℝ) := mul_le_mul_of_nonneg_left hlam_mul (by positivity)
    have h2 : 2 * xm * (n : ℝ) < 2 * ((M : ℝ) + 1) := by linarith
    have h3 : (2 * ((M : ℝ) + 1)) ≤ (B.card : ℝ) * ((B.card : ℝ) + 1) := by
      exact_mod_cast htri
    nlinarith
  have hlt_lin : b0 * (k : ℝ) < (B.card : ℝ) + 1 / 2 := by
    nlinarith
  have hb0_lt_2 : b0 ≤ 2 := by
    have hb02 : b0 ^ 2 < 4 := by linarith
    nlinarith
  have hinv_le : (1 / 2 : ℝ) ≤ 1 / b0 := by
    rw [div_le_div_iff₀ (by norm_num) hb0_pos]
    linarith
  have hmu_eq : muSum A n k (fun x => if x ≤ xm then 1 else 0) = (B.card : ℝ) / (k : ℝ) := by
    unfold muSum B
    congr 1
    have hite : ∀ a : ℕ, (if (a : ℝ) / (n : ℝ) ≤ xm then (1 : ℝ) else 0) =
        if a ≤ M then 1 else 0 := by
      intro a
      have hiff : (a : ℝ) / (n : ℝ) ≤ xm ↔ a ≤ M := by
        rw [div_le_iff₀ hn_pos, Nat.le_floor_iff (mul_nonneg hxm_pos.le hn_pos.le)]
      by_cases haM : a ≤ M <;> simp [haM, hiff]
    simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hmu_eq]
  rw [le_div_iff₀ hk_pos]
  calc
    (b0 - (1 / b0) / (k : ℝ)) * (k : ℝ) = b0 * (k : ℝ) - 1 / b0 := by
      field_simp
    _ ≤ b0 * (k : ℝ) - 1 / 2 := by linarith
    _ ≤ (B.card : ℝ) := by linarith

/-- Shared combinatorial bound: if every `(a, b) ∈ A × A` satisfying `ok a b` has `P a ∨ P b`,
then `(∑ a ∈ A, ∑ b ∈ A, 1_{ok a b}) / k^2 ≤ 2*p - p^2` where `p = |{a ∈ A | P a}| / k`. -/
private lemma double_sum_indicator_le {A : Finset ℕ} {k : ℕ} (hk : 1 ≤ k) (hAcard : A.card = k)
    (P : ℕ → Prop) [DecidablePred P] (ok : ℕ → ℕ → Prop) [DecidableRel ok]
    (himpl : ∀ a ∈ A, ∀ b ∈ A, ¬ P a → ¬ P b → ¬ ok a b) :
    (∑ a ∈ A, ∑ b ∈ A, (if ok a b then (1 : ℝ) else 0)) / (k : ℝ) ^ 2 ≤
      2 * ((A.filter P).card : ℝ) / (k : ℝ) - (((A.filter P).card : ℝ) / (k : ℝ)) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let Ap := A.filter P
  let Am := A.filter fun a => ¬ P a
  have hdisj : Disjoint Ap Am := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2; exact h2 h1
  have hunion : Ap ∪ Am = A := by
    ext a
    simp only [Ap, Am, Finset.mem_union, Finset.mem_filter]
    tauto
  have hcard_sum : Ap.card + Am.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hAcard]
  let G := (A ×ˢ A).filter fun q => ok q.1 q.2
  have hsub1 : Am ×ˢ Am ⊆ A ×ˢ A := Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsub2 : G ⊆ (A ×ˢ A) \ (Am ×ˢ Am) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_product] at hq
    rw [Finset.mem_sdiff, Finset.mem_product]
    refine ⟨hq.1, fun hbad => ?_⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hbad
    exact himpl q.1 hq.1.1 q.2 hq.1.2 hbad.1.2 hbad.2.2 hq.2
  have hG_card : G.card ≤ k ^ 2 - Am.card ^ 2 := by
    have hs := Finset.card_le_card hsub2
    rw [Finset.card_sdiff_of_subset hsub1, Finset.card_product, Finset.card_product,
      hAcard, ← sq, ← sq] at hs
    exact hs
  have hsum_eq : (∑ a ∈ A, ∑ b ∈ A, (if ok a b then (1 : ℝ) else 0)) = (G.card : ℝ) := by
    rw [← Finset.sum_product']
    simp_rw [G, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hAm_le_k : Am.card ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hreal_le : (G.card : ℝ) ≤ (k : ℝ) ^ 2 - (Am.card : ℝ) ^ 2 := by
    have : (G.card : ℝ) ≤ ((k ^ 2 - Am.card ^ 2 : ℕ) : ℝ) := by exact_mod_cast hG_card
    rwa [Nat.cast_sub hAm_le_k, Nat.cast_pow, Nat.cast_pow] at this
  have hAm_real : (Am.card : ℝ) = (k : ℝ) - (Ap.card : ℝ) := by
    have : (Ap.card : ℝ) + (Am.card : ℝ) = (k : ℝ) := by exact_mod_cast hcard_sum
    linarith
  calc
    (∑ a ∈ A, ∑ b ∈ A, (if ok a b then (1 : ℝ) else 0)) / (k : ℝ) ^ 2
      = (G.card : ℝ) / (k : ℝ) ^ 2 := by rw [hsum_eq]
    _ ≤ ((k : ℝ) ^ 2 - (Am.card : ℝ) ^ 2) / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hreal_le (by positivity)
    _ = 2 * ((Ap.card : ℝ) / (k : ℝ)) - ((Ap.card : ℝ) / (k : ℝ)) ^ 2 := by
        rw [hAm_real]
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp; ring
    _ = 2 * ((Ap.card : ℝ)) / (k : ℝ) - ((Ap.card : ℝ) / (k : ℝ)) ^ 2 := by ring

lemma tail_sig_bound (hk : 1 ≤ k) (_hn : 1 ≤ n)
    (hAsub : A ⊆ Finset.range (n + 1)) (hAcard : A.card = k) (xm cm : ℝ) :
    sigSum A n k (fun z => if 2 * xm ≤ z then 1 else 0) -
        cm * muSum A n k (fun x => if xm ≤ x then 1 else 0) ≤
      (1 - cm / 2) ^ 2 := by
  have hsig_le_conv : sigSum A n k (fun z => if 2 * xm ≤ z then 1 else 0) ≤
      muConvSum A n k (fun z => if 2 * xm ≤ z then 1 else 0) := by
    unfold sigSum muConvSum
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : 2 * xm ≤ (s : ℝ) / n
    · simp only [hs, ↓reduceIte, mul_one]
      exact wSigma_le_rA A n k s
    · simp [hs]
  let P : ℕ → Prop := fun a => xm ≤ (a : ℝ) / n
  have hp_eq : muSum A n k (fun x => if xm ≤ x then 1 else 0) = ((A.filter P).card : ℝ) / (k : ℝ) := by
    unfold muSum P
    congr 1
    simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hconv_le := double_sum_indicator_le hk hAcard P (fun a b => 2 * xm ≤ ((a : ℝ) + b) / n)
    fun a _ b _ ha hb hab => by
      have ha' : (a : ℝ) / n < xm := lt_of_not_ge ha
      have hb' : (b : ℝ) / n < xm := lt_of_not_ge hb
      rw [add_div] at hab; linarith
  have hconv_eq := muConvSum_eq_double_sum (k := k) hAsub (fun z => if 2 * xm ≤ z then 1 else 0)
  rw [← hconv_eq] at hconv_le
  let p : ℝ := ((A.filter P).card : ℝ) / (k : ℝ)
  calc
    sigSum A n k (fun z => if 2 * xm ≤ z then 1 else 0) -
        cm * muSum A n k (fun x => if xm ≤ x then 1 else 0)
      ≤ (2 * p - p ^ 2) - cm * p := by
        rw [hp_eq]
        have h1 : 2 * ((A.filter P).card : ℝ) / (k : ℝ) = 2 * p := by simp [p]; ring
        linarith [hsig_le_conv, hconv_le]
    _ = (1 - cm / 2) ^ 2 - (p - (1 - cm / 2)) ^ 2 := by ring
    _ ≤ (1 - cm / 2) ^ 2 := sub_le_self _ (sq_nonneg _)

lemma head_sig_bound (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAcard : A.card = k) (hAbasis : isAdd2Basis A n)
    {xm : ℝ} (hxm0 : 0 ≤ xm) (hxm2 : 2 * xm ≤ 1) (cm : ℝ) :
    2 * (2 * xm) * lamVal n k + sigSum A n k (fun z => if z ≤ 2 * xm then 1 else 0) -
        cm * muSum A n k (fun x => if x ≤ xm then 1 else 0) ≤
      (1 - cm / 2) ^ 2 + 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let M : ℕ := Nat.floor ((2 * xm) * (n : ℝ))
  have hM_le_n : M ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hM_gt : (2 * xm) * (n : ℝ) ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hlam_bound : 2 * (2 * xm) * lamVal n k ≤
      (2 / (k : ℝ) ^ 2) * ((M + 1 : ℕ) : ℝ) := by
    unfold lamVal
    calc
      2 * (2 * xm) * ((n : ℝ) / (k : ℝ) ^ 2) = (2 / (k : ℝ) ^ 2) * ((2 * xm) * (n : ℝ)) := by ring
      _ ≤ (2 / (k : ℝ) ^ 2) * ((M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hM_gt (by positivity)
      _ = (2 / (k : ℝ) ^ 2) * ((M + 1 : ℕ) : ℝ) := by norm_cast
  have hs_le_iff : ∀ s : ℕ, (s : ℝ) / (n : ℝ) ≤ 2 * xm ↔ s ≤ M := by
    intro s
    rw [div_le_iff₀ hn_pos, Nat.le_floor_iff (mul_nonneg (by positivity) hn_pos.le)]
  have hfilt : (Finset.range (2 * n + 1)).filter (fun s : ℕ => (s : ℝ) / (n : ℝ) ≤ 2 * xm) =
      Finset.range (M + 1) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_range, hs_le_iff]; omega
  have hsig_plus_M : (2 / (k : ℝ) ^ 2) * ((M + 1 : ℕ) : ℝ) +
      sigSum A n k (fun z => if z ≤ 2 * xm then 1 else 0) ≤
      muConvSum A n k (fun z => if z ≤ 2 * xm then 1 else 0) + 1 / (k : ℝ) := by
    have hsplit_sig : sigSum A n k (fun z => if z ≤ 2 * xm then 1 else 0) =
        ∑ s ∈ Finset.range (M + 1), wSigma A n k s := by
      unfold sigSum
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      rw [hfilt]
    have hconv_split : muConvSum A n k (fun z => if z ≤ 2 * xm then 1 else 0) =
        ∑ s ∈ Finset.range (M + 1), (rA A s : ℝ) / (k : ℝ) ^ 2 := by
      unfold muConvSum
      rw [Finset.sum_div]
      simp_rw [mul_ite, mul_one, mul_zero, ite_div, zero_div, ← Finset.sum_filter]
      rw [hfilt]
    rw [hsplit_sig, hconv_split]
    have h2m : (2 / (k : ℝ) ^ 2) * ((M + 1 : ℕ) : ℝ) =
        ∑ _s ∈ Finset.range (M + 1), (2 / (k : ℝ) ^ 2) := by simp [mul_comm]
    rw [h2m, ← Finset.sum_add_distrib]
    have hterm_le : ∑ s ∈ Finset.range (M + 1), (2 / (k : ℝ) ^ 2 + wSigma A n k s) ≤
        (∑ s ∈ Finset.range (M + 1), (rA A s : ℝ) / (k : ℝ) ^ 2) +
        (∑ s ∈ Finset.range (M + 1), if rA A s ≤ 1 then 1 / (k : ℝ) ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s hs => ?_
      have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsn : s ≤ n := hsM.trans hM_le_n
      have hr1 : 1 ≤ rA A s := rA_pos_of_le hAbasis hsn
      unfold wSigma
      simp only [hsn, ↓reduceIte]
      by_cases hle1 : rA A s ≤ 1
      · have hr_eq : (rA A s : ℝ) = 1 := by exact_mod_cast (by omega : rA A s = 1)
        simp only [hle1, ↓reduceIte, hr_eq]
        ring_nf; exact le_rfl
      · simp only [hle1, ↓reduceIte]
        ring_nf; exact le_rfl
    have hS1_sum : ∑ s ∈ Finset.range (M + 1), (if rA A s ≤ 1 then 1 / (k : ℝ) ^ 2 else 0) ≤
        1 / (k : ℝ) := by
      rw [← Finset.sum_filter (p := fun s => rA A s ≤ 1) (f := fun _ => 1 / (k : ℝ) ^ 2)]
      have hsub_S1 : (Finset.range (M + 1)).filter (fun s => rA A s ≤ 1) ⊆ S1Set A n :=
        Finset.filter_subset_filter _ (Finset.range_mono (by omega))
      have hcard_le : (((Finset.range (M + 1)).filter (fun s => rA A s ≤ 1)).card : ℝ) ≤ k :=
        by exact_mod_cast (Finset.card_le_card hsub_S1).trans (S1Set_card_le hAcard hAbasis)
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (k : ℝ) * (1 / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 1 / (k : ℝ) := by have := hk_pos.ne'; field_simp
    linarith [hterm_le, hS1_sum]
  let Q : ℕ → Prop := fun a => (a : ℝ) / n ≤ xm
  have hq_eq : muSum A n k (fun x => if x ≤ xm then 1 else 0) = ((A.filter Q).card : ℝ) / (k : ℝ) := by
    unfold muSum Q
    congr 1
    simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hconv_le := double_sum_indicator_le hk hAcard Q (fun a b => ((a : ℝ) + b) / n ≤ 2 * xm)
    fun a _ b _ ha hb hab => by
      have ha' : xm < (a : ℝ) / n := lt_of_not_ge ha
      have hb' : xm < (b : ℝ) / n := lt_of_not_ge hb
      rw [add_div] at hab; linarith
  have hconv_eq := muConvSum_eq_double_sum (k := k) hAbasis.1 (fun z => if z ≤ 2 * xm then 1 else 0)
  rw [← hconv_eq] at hconv_le
  let q : ℝ := ((A.filter Q).card : ℝ) / (k : ℝ)
  calc
    2 * (2 * xm) * lamVal n k + sigSum A n k (fun z => if z ≤ 2 * xm then 1 else 0) -
        cm * muSum A n k (fun x => if x ≤ xm then 1 else 0)
      ≤ (2 / (k : ℝ) ^ 2) * ((M + 1 : ℕ) : ℝ) +
          sigSum A n k (fun z => if z ≤ 2 * xm then 1 else 0) - cm * q := by
        rw [hq_eq]; linarith [hlam_bound]
    _ ≤ (2 * q - q ^ 2) + 1 / (k : ℝ) - cm * q := by
        have h1 : 2 * ((A.filter Q).card : ℝ) / (k : ℝ) = 2 * q := by simp [q]; ring
        linarith [hsig_plus_M, hconv_le]
    _ = (1 - cm / 2) ^ 2 + 1 / (k : ℝ) - (q - (1 - cm / 2)) ^ 2 := by ring
    _ ≤ (1 - cm / 2) ^ 2 + 1 / (k : ℝ) := sub_le_self _ (sq_nonneg _)

lemma r_lo_bound (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAsub : A ⊆ Finset.range (n + 1)) (hAcard : A.card = k) (hAbasis : isAdd2Basis A n)
    {w : ℝ} (hw : w ≠ 0) {cp sp : ℝ} (hunit : cp ^ 2 + sp ^ 2 = 1) :
    2 * lamVal n k * (cp * ireVal w + sp * iimVal w) +
        sigSum A n k (fun z => cp * Real.cos (w * z) + sp * Real.sin (w * z)) -
        rFreq A n k w ≤
      1 / (k : ℝ) + (|w| + 2) / (k : ℝ) ^ 2 := by
  let f : ℝ → ℝ := fun z => cp * Real.cos (w * z) + sp * Real.sin (w * z)
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
     (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
  have hd := abs_deltaSum_le (A := A) (n := n) (k := k) hk hn hAcard hAbasis
    zero_le_one (abs_nonneg w) hcont
    (fun z _ => abs_lin_trig_le w cp sp hunit z)
    (fun x _ y _ => abs_lin_trig_sub_le w cp sp hunit x y)
  have hint : ∫ z in (0 : ℝ)..1, f z = cp * ireVal w + sp * iimVal w := by
    simp only [f]
    have hci : IntervalIntegrable (fun z => cp * Real.cos (w * z)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hsi : IntervalIntegrable (fun z => sp * Real.sin (w * z)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hci hsi, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_mul_unit hw, integral_sin_mul_unit hw]
    rfl
  unfold deltaSum at hd
  rw [hint, muConvSum_lin_trig hAsub w cp sp] at hd
  have hconv_le_r : cp * (cFreq A n k w ^ 2 - sFreq A n k w ^ 2) +
      sp * (2 * (cFreq A n k w * sFreq A n k w)) ≤ rFreq A n k w := by
    have hsq : (cp * (cFreq A n k w ^ 2 - sFreq A n k w ^ 2) +
        sp * (2 * (cFreq A n k w * sFreq A n k w))) ^ 2 ≤ rFreq A n k w ^ 2 := by
      have hcs : (cp * (cFreq A n k w ^ 2 - sFreq A n k w ^ 2) +
          sp * (2 * (cFreq A n k w * sFreq A n k w))) ^ 2 ≤
          (cp ^ 2 + sp ^ 2) * ((cFreq A n k w ^ 2 - sFreq A n k w ^ 2) ^ 2 +
            (2 * (cFreq A n k w * sFreq A n k w)) ^ 2) := by
        nlinarith [sq_nonneg (cp * (2 * (cFreq A n k w * sFreq A n k w)) -
          sp * (cFreq A n k w ^ 2 - sFreq A n k w ^ 2))]
      rw [hunit, one_mul] at hcs
      have hr2 : (cFreq A n k w ^ 2 - sFreq A n k w ^ 2) ^ 2 +
          (2 * (cFreq A n k w * sFreq A n k w)) ^ 2 = rFreq A n k w ^ 2 := by
        unfold rFreq; ring
      linarith
    nlinarith [rFreq_nonneg (A := A) (n := n) (k := k) w]
  have hd_neg : -(1 / (k : ℝ) + (|w| + 2) / (k : ℝ) ^ 2) ≤
      cp * (cFreq A n k w ^ 2 - sFreq A n k w ^ 2) +
        sp * (2 * (cFreq A n k w * sFreq A n k w)) -
        sigSum A n k f - 2 * lamVal n k * (cp * ireVal w + sp * iimVal w) := by
    simpa using (abs_le.mp hd).1
  linarith

lemma r_mag_ub_bound (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAcard : A.card = k) (hAbasis : isAdd2Basis A n)
    {w : ℝ} (hw : w ≠ 0) :
    rFreq A n k w + 2 * lamVal n k * (1 - inabsVal w) ≤
      1 + 2 / (k : ℝ) + (|w| + 4) / (k : ℝ) ^ 2 := by
  have hsig1 := sig_const_lam2_err hk hn hAcard hAbasis
  have hsig_le : sigSum A n k (fun _ => 1) ≤
      1 - 2 * lamVal n k + 1 / (k : ℝ) + 2 / (k : ℝ) ^ 2 := by
    linarith [(abs_le.mp hsig1).2]
  by_cases hr0 : rFreq A n k w = 0
  · rw [hr0, zero_add]
    have hsig_nn : 0 ≤ sigSum A n k (fun _ => 1) := by
      unfold sigSum
      exact Finset.sum_nonneg fun s _ => mul_nonneg (wSigma_nonneg A n k s) zero_le_one
    have hin_nn : 0 ≤ inabsVal w := Real.sqrt_nonneg _
    have hlam_nn : 0 ≤ lamVal n k := lamVal_nonneg n k
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have h12 : 1 / (k : ℝ) ≤ 2 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) hk_pos.le
    have h2k : 2 / (k : ℝ) ^ 2 ≤ (|w| + 4) / (k : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg w]) (by positivity)
    nlinarith
  · have hr_pos : 0 < rFreq A n k w := lt_of_le_of_ne (rFreq_nonneg w) (Ne.symm hr0)
    let A0 := cFreq A n k w ^ 2 - sFreq A n k w ^ 2
    let B0 := 2 * (cFreq A n k w * sFreq A n k w)
    have hAB_sq : A0 ^ 2 + B0 ^ 2 = rFreq A n k w ^ 2 := by
      unfold A0 B0 rFreq; ring
    let cp := A0 / rFreq A n k w
    let sp := B0 / rFreq A n k w
    have hunit : cp ^ 2 + sp ^ 2 = 1 := by
      simp only [cp, sp]
      rw [div_pow, div_pow, ← add_div, hAB_sq, div_self (pow_ne_zero 2 hr0)]
    have hdot_eq : cp * A0 + sp * B0 = rFreq A n k w := by
      simp only [cp, sp]
      calc
        A0 / rFreq A n k w * A0 + B0 / rFreq A n k w * B0 = (A0 ^ 2 + B0 ^ 2) / rFreq A n k w := by ring
        _ = rFreq A n k w ^ 2 / rFreq A n k w := by rw [hAB_sq]
        _ = rFreq A n k w := by field_simp [hr0]
    let f : ℝ → ℝ := fun z => cp * Real.cos (w * z) + sp * Real.sin (w * z)
    have hcont : ContinuousOn f (Set.Icc 0 1) :=
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
       (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
    have hd := abs_deltaSum_le (A := A) (n := n) (k := k) hk hn hAcard hAbasis
      zero_le_one (abs_nonneg w) hcont
      (fun z _ => abs_lin_trig_le w cp sp hunit z)
      (fun x _ y _ => abs_lin_trig_sub_le w cp sp hunit x y)
    have hint : ∫ z in (0 : ℝ)..1, f z = cp * ireVal w + sp * iimVal w := by
      simp only [f]
      have hci : IntervalIntegrable (fun z => cp * Real.cos (w * z)) MeasureTheory.volume 0 1 :=
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hsi : IntervalIntegrable (fun z => sp * Real.sin (w * z)) MeasureTheory.volume 0 1 :=
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hci hsi, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_mul_unit hw, integral_sin_mul_unit hw]
      rfl
    unfold deltaSum at hd
    rw [hint, muConvSum_lin_trig hAbasis.1 w cp sp] at hd
    have hdot_in : cp * ireVal w + sp * iimVal w ≤ inabsVal w := by
      unfold inabsVal
      have hsq : (cp * ireVal w + sp * iimVal w) ^ 2 ≤ Real.sqrt (ireVal w ^ 2 + iimVal w ^ 2) ^ 2 := by
        have hcs : (cp * ireVal w + sp * iimVal w) ^ 2 ≤
            (cp ^ 2 + sp ^ 2) * (ireVal w ^ 2 + iimVal w ^ 2) := by
          nlinarith [sq_nonneg (cp * iimVal w - sp * ireVal w)]
        rw [hunit, one_mul] at hcs
        rwa [Real.sq_sqrt (by positivity)]
      nlinarith [Real.sqrt_nonneg (ireVal w ^ 2 + iimVal w ^ 2)]
    have hsig_f : sigSum A n k f ≤ sigSum A n k (fun _ => 1) := by
      unfold sigSum
      refine Finset.sum_le_sum fun s _ => ?_
      have h1 : f ((s : ℝ) / n) ≤ 1 := (abs_le.mp (abs_lin_trig_le w cp sp hunit _)).2
      calc
        wSigma A n k s * f ((s : ℝ) / n) ≤ wSigma A n k s * 1 :=
          mul_le_mul_of_nonneg_left h1 (wSigma_nonneg A n k s)
        _ = wSigma A n k s * 1 := rfl
    have hlam_nn : 0 ≤ lamVal n k := lamVal_nonneg n k
    have hd_up : (cp * A0 + sp * B0) - sigSum A n k f - 2 * lamVal n k * (cp * ireVal w + sp * iimVal w) ≤
        1 / (k : ℝ) + (|w| + 2) / (k : ℝ) ^ 2 := by
      simpa using (abs_le.mp hd).2
    have hadd : (|w| + 2) / (k : ℝ) ^ 2 + 2 / (k : ℝ) ^ 2 = (|w| + 4) / (k : ℝ) ^ 2 := by ring
    have hk12 : 1 / (k : ℝ) + 1 / (k : ℝ) = 2 / (k : ℝ) := by ring
    linarith [hd_up, hdot_eq, hsig_f, hsig_le, hdot_in,
      mul_le_mul_of_nonneg_left hdot_in (by positivity : 0 ≤ 2 * lamVal n k), hadd, hk12]

lemma r_hi_bound (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAsub : A ⊆ Finset.range (n + 1)) (hAcard : A.card = k) (hAbasis : isAdd2Basis A n)
    {w : ℝ} (hw : w ≠ 0) (θ : ℝ) :
    rFreq A n k w + 2 * lamVal n k * (Real.cos (2 * θ) * ireVal w + Real.sin (2 * θ) * iimVal w) +
        sigSum A n k (fun z => Real.cos (2 * θ) * Real.cos (w * z) + Real.sin (2 * θ) * Real.sin (w * z)) -
        muSum A n k (fun x => Real.cos (2 * θ) * Real.cos (2 * w * x) + Real.sin (2 * θ) * Real.sin (2 * w * x)) ≤
      1 + 1 / (k : ℝ) + (|w| + 2) / (k : ℝ) ^ 2 := by
  let cp := Real.cos (2 * θ)
  let sp := Real.sin (2 * θ)
  have hunit : cp ^ 2 + sp ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
  let f : ℝ → ℝ := fun z => cp * Real.cos (w * z) + sp * Real.sin (w * z)
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
     (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
  have hd := abs_deltaSum_le (A := A) (n := n) (k := k) hk hn hAcard hAbasis
    zero_le_one (abs_nonneg w) hcont
    (fun z _ => abs_lin_trig_le w cp sp hunit z)
    (fun x _ y _ => abs_lin_trig_sub_le w cp sp hunit x y)
  have hint : ∫ z in (0 : ℝ)..1, f z = cp * ireVal w + sp * iimVal w := by
    simp only [f]
    have hci : IntervalIntegrable (fun z => cp * Real.cos (w * z)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hsi : IntervalIntegrable (fun z => sp * Real.sin (w * z)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hci hsi, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_mul_unit hw, integral_sin_mul_unit hw]
    rfl
  unfold deltaSum at hd
  rw [hint, muConvSum_lin_trig hAsub w cp sp] at hd
  let Y : ℕ → ℝ := fun a => Real.cos (w * ((a : ℝ) / n) - θ)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let EY : ℝ := (∑ a ∈ A, Y a) / (k : ℝ)
  let EY2 : ℝ := (∑ a ∈ A, Y a ^ 2) / (k : ℝ)
  have hCS : EY ^ 2 ≤ EY2 := by
    have hvar : 0 ≤ ∑ a ∈ A, (Y a - EY) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hexp : ∑ a ∈ A, (Y a - EY) ^ 2 = (k : ℝ) * (EY2 - EY ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hAcard]
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      simp only [EY, EY2]
      field_simp
      ring
    rw [hexp] at hvar
    nlinarith
  have hEY_eq : 2 * EY ^ 2 = rFreq A n k w +
      (cp * (cFreq A n k w ^ 2 - sFreq A n k w ^ 2) +
       sp * (2 * (cFreq A n k w * sFreq A n k w))) := by
    let u := muSum A n k (fun x => Real.cos (w * x - θ))
    have hu_eq : u = Real.cos θ * cFreq A n k w + Real.sin θ * sFreq A n k w := by
      unfold u cFreq sFreq muSum
      have hid : ∀ a : ℕ, Real.cos (w * ((a : ℝ) / n) - θ) =
          Real.cos θ * Real.cos (w * ((a : ℝ) / n)) + Real.sin θ * Real.sin (w * ((a : ℝ) / n)) := by
        intro a; rw [Real.cos_sub]; ring
      simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hEY_u : EY = u := rfl
    have hcp_id : cp = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
      simp only [cp, Real.cos_two_mul]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    have hsp_id : sp = 2 * Real.sin θ * Real.cos θ := by
      simp only [sp, Real.sin_two_mul]
    rw [hEY_u, hu_eq, hcp_id, hsp_id]
    unfold rFreq
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hEY2_eq : 2 * EY2 = 1 +
      muSum A n k (fun x => cp * Real.cos (2 * w * x) + sp * Real.sin (2 * w * x)) := by
    have h2 : ∀ a : ℕ, 2 * Y a ^ 2 =
        1 + (cp * Real.cos (2 * w * ((a : ℝ) / n)) + sp * Real.sin (2 * w * ((a : ℝ) / n))) := by
      intro a
      simp only [Y, cp, sp]
      have hid1 : 2 * Real.cos (w * ((a : ℝ) / n) - θ) ^ 2 - 1 =
          Real.cos (2 * (w * ((a : ℝ) / n) - θ)) := (Real.cos_two_mul _).symm
      have hid2 : 2 * (w * ((a : ℝ) / n) - θ) = 2 * w * ((a : ℝ) / n) - 2 * θ := by ring
      have hsub := Real.cos_sub (2 * w * ((a : ℝ) / n)) (2 * θ)
      rw [hid2] at hid1
      linarith
    simp only [EY2, muSum]
    calc
      2 * ((∑ a ∈ A, Y a ^ 2) / (k : ℝ)) = (∑ a ∈ A, 2 * Y a ^ 2) / (k : ℝ) := by
        rw [← Finset.mul_sum]; ring
      _ = (∑ a ∈ A, (1 + (cp * Real.cos (2 * w * ((a : ℝ) / n)) +
          sp * Real.sin (2 * w * ((a : ℝ) / n))))) / (k : ℝ) := by
        congr 1; exact Finset.sum_congr rfl fun a _ => h2 a
      _ = (∑ _a ∈ A, (1 : ℝ)) / (k : ℝ) +
          (∑ a ∈ A, (cp * Real.cos (2 * w * ((a : ℝ) / n)) +
            sp * Real.sin (2 * w * ((a : ℝ) / n)))) / (k : ℝ) := by
        rw [Finset.sum_add_distrib, add_div]
      _ = 1 + (∑ a ∈ A, (cp * Real.cos (2 * w * ((a : ℝ) / n)) +
            sp * Real.sin (2 * w * ((a : ℝ) / n)))) / (k : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hAcard, div_self hk_pos.ne']
  have hmain : rFreq A n k w +
      (cp * (cFreq A n k w ^ 2 - sFreq A n k w ^ 2) +
       sp * (2 * (cFreq A n k w * sFreq A n k w))) ≤
      1 + muSum A n k (fun x => cp * Real.cos (2 * w * x) + sp * Real.sin (2 * w * x)) := by
    linarith [hCS]
  have hd_dn : -(1 / (k : ℝ) + (|w| + 2) / (k : ℝ) ^ 2) ≤
      cp * (cFreq A n k w ^ 2 - sFreq A n k w ^ 2) +
        sp * (2 * (cFreq A n k w * sFreq A n k w)) -
        sigSum A n k f - 2 * lamVal n k * (cp * ireVal w + sp * iimVal w) := by
    simpa using (abs_le.mp hd).1
  dsimp only [cp, sp, f] at hmain hd_dn
  linarith

lemma exp_tan_bound (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAcard : A.card = k) (hAbasis : isAdd2Basis A n)
    {α : ℝ} (hα : α ≠ 0) (lv : ℝ) :
    2 * lv * muSum A n k (fun x => Real.exp (α * x)) -
        sigSum A n k (fun z => Real.exp (α * z)) - 2 * lamVal n k * iexpVal α ≤
      lv ^ 2 + mexpVal α / (k : ℝ) + ((|α| + 2) * mexpVal α) / (k : ℝ) ^ 2 := by
  have hcont : ContinuousOn (fun z => Real.exp (α * z)) (Set.Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hm_nn : 0 ≤ mexpVal α := le_trans zero_le_one (le_max_left _ _)
  have hd := abs_deltaSum_le (A := A) (n := n) (k := k) hk hn hAcard hAbasis
    hm_nn (mul_nonneg (abs_nonneg α) hm_nn) hcont
    (fun x hx => abs_exp_le_max α hx)
    (fun x hx y hy => abs_exp_sub_exp_mul_le α hx hy)
  unfold deltaSum at hd
  rw [muConvSum_exp hAbasis.1 α, integral_exp_mul_unit hα] at hd
  have hsq : 2 * lv * muSum A n k (fun x => Real.exp (α * x)) - lv ^ 2 ≤
      muSum A n k (fun x => Real.exp (α * x)) ^ 2 := by
    linarith [sq_nonneg (muSum A n k (fun x => Real.exp (α * x)) - lv)]
  have hd_up := (abs_le.mp hd).2
  unfold iexpVal
  have hdiv_eq : (|α| * mexpVal α + 2 * mexpVal α) / (k : ℝ) ^ 2 =
      ((|α| + 2) * mexpVal α) / (k : ℝ) ^ 2 := by ring
  linarith

lemma mag_tan_bound (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hAcard : A.card = k) (hAbasis : isAdd2Basis A n)
    {w : ℝ} (hw : w ≠ 0) (cv sv : ℝ) :
    2 * cv * cFreq A n k w + 2 * sv * sFreq A n k w + 2 * lamVal n k * (1 - inabsVal w) ≤
      1 + cv ^ 2 + sv ^ 2 + 2 / (k : ℝ) + (|w| + 4) / (k : ℝ) ^ 2 := by
  have hrmag := r_mag_ub_bound hk hn hAcard hAbasis hw
  unfold rFreq at hrmag
  linarith [sq_nonneg (cFreq A n k w - cv), sq_nonneg (sFreq A n k w - sv)]

lemma q_tan_bound (v tf : ℝ) : 2 * tf * v - v ^ 2 ≤ tf ^ 2 := by
  linarith [sq_nonneg (v - tf)]

lemma sec_bound {l u v : ℝ} (hl : l ≤ v) (hu : v ≤ u) :
    -(l + u) * v + v ^ 2 ≤ -(l * u) := by
  nlinarith

lemma mcc1_bound {uc us c s : ℝ} (hcu : c ≤ uc) (hsu : s ≤ us) :
    us * c + uc * s - c * s ≤ uc * us := by nlinarith

lemma mcc2_bound {lc ls c s : ℝ} (hcl : lc ≤ c) (hsl : ls ≤ s) :
    ls * c + lc * s - c * s ≤ lc * ls := by nlinarith

lemma mcc3_bound {lc us c s : ℝ} (hcl : lc ≤ c) (hsu : s ≤ us) :
    c * s - us * c - lc * s ≤ -(lc * us) := by nlinarith

lemma mcc4_bound {uc ls c s : ℝ} (hcu : c ≤ uc) (hsl : ls ≤ s) :
    c * s - ls * c - uc * s ≤ -(uc * ls) := by nlinarith

end ConstraintBounds

end Erdos791

