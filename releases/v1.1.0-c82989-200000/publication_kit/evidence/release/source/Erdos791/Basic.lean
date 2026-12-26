import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# Canonical Definitions and Elementary Structural Lemmas for Erdős Problem #791

This file defines the finite additive 2-basis predicate `isAdd2Basis` (supported on `{0, ..., n}`),
the minimal basis size function `g n`, and the dual maximal span function `n2Flat k`.
It establishes:
- Existence of `g` and `n2Flat`, and standalone monotonicity of `g`
- The counting upper bound `2 * (n + 1) ≤ A.card * (A.card + 1)` and elementary lower bound on `g`
- The classical two-segment construction `twoSegBasis t` of size `2 * t` covering `[0, t^2 + t]`
- Extremal duality `liminf (g n ^ 2 / n) = 1 / limsup (n2Flat k / k ^ 2)`
- The 4-segment tiling structural lemmas (`fourSegBasis` with `U = t * (t - 1)`)
-/

namespace Erdos791

open Filter

/-- `A` is an additive 2-basis supported on `{0, ..., n}` if `A ⊆ {0, ..., n}`
and every `x ≤ n` can be written as `a + b` with `a, b ∈ A`. -/
def isAdd2Basis (A : Finset ℕ) (n : ℕ) : Prop :=
  A ⊆ Finset.range (n + 1) ∧ ∀ x ≤ n, ∃ a ∈ A, ∃ b ∈ A, a + b = x

lemma isAdd2Basis_restrict {A : Finset ℕ} {n : ℕ}
    (h : ∀ x ≤ n, ∃ a ∈ A, ∃ b ∈ A, a + b = x) :
    isAdd2Basis (A ∩ Finset.range (n + 1)) n := by
  refine ⟨Finset.inter_subset_right, fun x hx => ?_⟩
  rcases h x hx with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_range.mpr (by omega)⟩,
    b, Finset.mem_inter.mpr ⟨hb, Finset.mem_range.mpr (by omega)⟩, hab⟩

lemma isAdd2Basis_range (n : ℕ) : isAdd2Basis (Finset.range (n + 1)) n := by
  refine ⟨Finset.Subset.rfl, fun x hx => ?_⟩
  exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), x, Finset.mem_range.mpr (by omega), Nat.zero_add x⟩

lemma isAdd2Basis_mono {A : Finset ℕ} {m n : ℕ} (hmn : m ≤ n) (hA : isAdd2Basis A n) :
    isAdd2Basis (A ∩ Finset.range (m + 1)) m :=
  isAdd2Basis_restrict fun x hx => hA.2 x (hx.trans hmn)

lemma exists_isAdd2Basis_card (n : ℕ) : ∃ k, ∃ A, isAdd2Basis A n ∧ A.card = k :=
  ⟨(Finset.range (n + 1)).card, Finset.range (n + 1), isAdd2Basis_range n, rfl⟩

/-- `g n` is the minimal cardinality of an additive 2-basis `A ⊆ {0, ..., n}`
covering `{0, ..., n}`. -/
noncomputable def g (n : ℕ) : ℕ :=
  @Nat.find (fun k => ∃ A, isAdd2Basis A n ∧ A.card = k) (Classical.decPred _)
    (exists_isAdd2Basis_card n)

lemma g_spec (n : ℕ) : ∃ A, isAdd2Basis A n ∧ A.card = g n :=
  @Nat.find_spec (fun k => ∃ A, isAdd2Basis A n ∧ A.card = k) (Classical.decPred _)
    (exists_isAdd2Basis_card n)

lemma g_le_of_isAdd2Basis {A : Finset ℕ} {n : ℕ} (hA : isAdd2Basis A n) : g n ≤ A.card :=
  @Nat.find_min' (fun k => ∃ A, isAdd2Basis A n ∧ A.card = k) (Classical.decPred _)
    (exists_isAdd2Basis_card n) A.card ⟨A, hA, rfl⟩

lemma g_le_succ (n : ℕ) : g n ≤ n + 1 := by
  simpa using g_le_of_isAdd2Basis (isAdd2Basis_range n)

lemma g_mono {m n : ℕ} (hmn : m ≤ n) : g m ≤ g n := by
  rcases g_spec n with ⟨A, hA, hcard⟩
  calc
    g m ≤ (A ∩ Finset.range (m + 1)).card := g_le_of_isAdd2Basis (isAdd2Basis_mono hmn hA)
    _ ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    _ = g n := hcard

/-- Counting bound: any additive 2-basis `A` for `{0, ..., n}` satisfies
`2 * (n + 1) ≤ A.card * (A.card + 1)`. -/
lemma two_mul_succ_le_card_mul_succ {A : Finset ℕ} {n : ℕ} (hA : isAdd2Basis A n) :
    2 * (n + 1) ≤ A.card * (A.card + 1) := by
  let P : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
  let Q : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.2 ≤ p.1)
  let D : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 = p.2)
  have hcov : Finset.range (n + 1) ⊆ P.image (fun p => p.1 + p.2) := by
    intro x hx
    rw [Finset.mem_range] at hx
    rcases hA.2 x (Nat.lt_succ_iff.mp hx) with ⟨a, ha, b, hb, hab⟩
    rcases le_total a b with hle | hle
    · exact Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hle⟩, hab⟩
    · exact Finset.mem_image.mpr
        ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hle⟩, by omega⟩
  have hnP : n + 1 ≤ P.card := by
    calc
      n + 1 = (Finset.range (n + 1)).card := (Finset.card_range (n + 1)).symm
      _ ≤ (P.image (fun p => p.1 + p.2)).card := Finset.card_le_card hcov
      _ ≤ P.card := Finset.card_image_le
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      ext <;> simp_all
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2⟩,
        by ext <;> rfl⟩
  have hU : P ∪ Q = A ×ˢ A := by
    ext p
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_total p.1 p.2 with hle | hle
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hle⟩
  have hI : P ∩ Q = D := by
    ext p
    simp only [P, Q, D, Finset.mem_inter, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨h, h1⟩, ⟨_, h2⟩⟩
      exact ⟨h, le_antisymm h1 h2⟩
    · rintro ⟨h, heq⟩
      exact ⟨⟨h, le_of_eq heq⟩, ⟨h, le_of_eq heq.symm⟩⟩
  have hDA : D.card = A.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p₁ hp₁ p₂ hp₂ h
      rw [Finset.mem_filter] at hp₁ hp₂
      ext
      · exact h
      · rw [← hp₁.2, ← hp₂.2, h]
    · intro a ha
      exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
  have hsum : P.card + Q.card = (A ×ˢ A).card + D.card := by
    rw [← hU, ← hI, Finset.card_union_add_card_inter]
  rw [← hPQ, Finset.card_product, hDA] at hsum
  have hmul : 2 * P.card = A.card * (A.card + 1) := by linarith
  omega

lemma g_sq_add_g_ge (n : ℕ) : 2 * (n + 1) ≤ g n * (g n + 1) := by
  rcases g_spec n with ⟨A, hA, hcard⟩
  rw [← hcard]
  exact two_mul_succ_le_card_mul_succ hA

lemma g_pos (n : ℕ) : 1 ≤ g n := by
  have h := g_sq_add_g_ge n
  by_contra h0
  have hz : g n = 0 := by omega
  rw [hz] at h
  omega

lemma g_lower_elementary (n : ℕ) :
    Real.sqrt (2 * (n : ℝ) + 9 / 4) - 1 / 2 ≤ (g n : ℝ) := by
  have hnat : (2 * ((n : ℝ) + 1)) ≤ (g n : ℝ) * ((g n : ℝ) + 1) := by
    exact_mod_cast g_sq_add_g_ge n
  have hsq : 2 * (n : ℝ) + 9 / 4 ≤ ((g n : ℝ) + 1 / 2) ^ 2 := by
    nlinarith
  have hle : Real.sqrt (2 * (n : ℝ) + 9 / 4) ≤ (g n : ℝ) + 1 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  linarith

/-- `n2Flat k` is the maximal `n ≥ 0` such that there exists an additive 2-basis `A ⊆ {0, ..., n}`
of cardinality `≤ k` covering `{0, ..., n}` (taking `0` when `k = 0`). -/
noncomputable def n2Flat (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ A, isAdd2Basis A n ∧ A.card ≤ k}

lemma n2Flat_bddAbove (k : ℕ) : BddAbove {n : ℕ | ∃ A, isAdd2Basis A n ∧ A.card ≤ k} := by
  refine ⟨k * (k + 1), ?_⟩
  rintro n ⟨A, hA, hc⟩
  have h2 := two_mul_succ_le_card_mul_succ hA
  have hmul : A.card * (A.card + 1) ≤ k * (k + 1) := Nat.mul_le_mul hc (Nat.add_le_add_right hc 1)
  omega

lemma n2Flat_nonempty {k : ℕ} (hk : 1 ≤ k) :
    ({n : ℕ | ∃ A, isAdd2Basis A n ∧ A.card ≤ k}).Nonempty := by
  refine ⟨0, {0}, isAdd2Basis_range 0, ?_⟩
  simpa using hk

lemma n2Flat_spec {k : ℕ} (hk : 1 ≤ k) :
    ∃ A, isAdd2Basis A (n2Flat k) ∧ A.card ≤ k :=
  Nat.sSup_mem (n2Flat_nonempty hk) (n2Flat_bddAbove k)

lemma le_n2Flat {A : Finset ℕ} {k n : ℕ} (hA : isAdd2Basis A n) (hc : A.card ≤ k) :
    n ≤ n2Flat k :=
  le_csSup (n2Flat_bddAbove k) ⟨A, hA, hc⟩

lemma n2Flat_le_triangular {k : ℕ} (hk : 1 ≤ k) :
    2 * (n2Flat k + 1) ≤ k * (k + 1) := by
  rcases n2Flat_spec hk with ⟨A, hA, hc⟩
  have h2 := two_mul_succ_le_card_mul_succ hA
  have hmul : A.card * (A.card + 1) ≤ k * (k + 1) := Nat.mul_le_mul hc (Nat.add_le_add_right hc 1)
  omega

lemma n_le_n2Flat_g (n : ℕ) : n ≤ n2Flat (g n) := by
  rcases g_spec n with ⟨A, hA, hc⟩
  exact le_n2Flat hA hc.le

lemma g_le_of_le_n2Flat {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ n2Flat k) : g n ≤ k := by
  rcases n2Flat_spec hk with ⟨A, hA, hc⟩
  exact (g_le_of_isAdd2Basis (isAdd2Basis_mono hn hA)).trans
    ((Finset.card_le_card Finset.inter_subset_left).trans hc)

/-- Classical two-segment additive 2-basis `A_t = {0, ..., t} ∪ {2t, 3t, ..., t^2}`. -/
def twoSegBasis (t : ℕ) : Finset ℕ :=
  Finset.range (t + 1) ∪ (Finset.Icc 2 t).image (fun j => j * t)

lemma twoSegBasis_card {t : ℕ} (ht : 1 ≤ t) : (twoSegBasis t).card = 2 * t := by
  have hdisj : Disjoint (Finset.range (t + 1)) ((Finset.Icc 2 t).image (fun j => j * t)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    have : 2 * t ≤ j * t := Nat.mul_le_mul_right t hj.1
    omega
  rw [twoSegBasis, Finset.card_union_of_disjoint hdisj, Finset.card_range]
  have hinj : Set.InjOn (fun j => j * t) (Finset.Icc 2 t : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right ht hab
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
  omega

lemma twoSegBasis_isAdd2Basis {t : ℕ} (ht : 1 ≤ t) :
    isAdd2Basis (twoSegBasis t) (t ^ 2 + t) := by
  refine ⟨?_, fun x hx => ?_⟩
  · intro a ha
    rw [Finset.mem_range]
    rw [twoSegBasis, Finset.mem_union] at ha
    rcases ha with ha | ha
    · rw [Finset.mem_range] at ha
      nlinarith
    · rw [Finset.mem_image] at ha
      rcases ha with ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj
      have : j * t ≤ t * t := Nat.mul_le_mul_right t hj.2
      nlinarith
  · by_cases hx2t : x ≤ 2 * t
    · by_cases hxt : x ≤ t
      · exact ⟨0, Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)),
          x, Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)), Nat.zero_add x⟩
      · exact ⟨t, Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)),
          x - t, Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)), by omega⟩
    · have hxgt : 2 * t < x := Nat.lt_of_not_le hx2t
      let q := min t (x / t)
      have hq2 : 2 ≤ q := by
        have ht2 : 2 ≤ t := by nlinarith [hxgt, hx]
        refine le_min ht2 ?_
        exact Nat.le_div_iff_mul_le ht |>.mpr (by omega)
      have hqt : q ≤ t := min_le_left t (x / t)
      have hq_mul : q * t ≤ x := by
        have : q ≤ x / t := min_le_right t (x / t)
        calc
          q * t ≤ (x / t) * t := Nat.mul_le_mul_right t this
          _ ≤ x := Nat.div_mul_le_self x t
      have hrem : x - q * t ≤ t := by
        by_cases hdiv : x / t ≤ t
        · have hqeq : q = x / t := min_eq_right hdiv
          rw [hqeq]
          have hmod := Nat.div_add_mod x t
          rw [mul_comm t (x / t)] at hmod
          have hlt := Nat.mod_lt x ht
          omega
        · have hqeq : q = t := min_eq_left (le_of_not_ge hdiv)
          rw [hqeq]
          have : x ≤ t * t + t := by simpa [sq] using hx
          omega
      exact ⟨q * t, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq2, hqt⟩, rfl⟩),
        x - q * t, Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)), by omega⟩

lemma n2Flat_ge_twoSeg {k : ℕ} (hk : 2 ≤ k) :
    (k / 2) ^ 2 + k / 2 ≤ n2Flat k := by
  have ht : 1 ≤ k / 2 := by omega
  refine le_n2Flat (twoSegBasis_isAdd2Basis ht) ?_
  rw [twoSegBasis_card ht]
  omega

lemma g_le_two_ceil_sqrt {n : ℕ} (hn : 1 ≤ n) :
    g n ≤ 2 * Nat.ceil (Real.sqrt n) := by
  let t := Nat.ceil (Real.sqrt n)
  have ht : 1 ≤ t := by
    have h0 : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    exact Nat.ceil_pos.mpr h0
  have hsq : (n : ℝ) ≤ (t : ℝ) ^ 2 := by
    have hle : Real.sqrt n ≤ (t : ℝ) := Nat.le_ceil (Real.sqrt n)
    calc
      (n : ℝ) = (Real.sqrt n) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have hnat : n ≤ t ^ 2 + t := by
    have h1 : n ≤ t ^ 2 := by exact_mod_cast hsq
    omega
  calc
    g n ≤ (twoSegBasis t ∩ Finset.range (n + 1)).card :=
      g_le_of_isAdd2Basis (isAdd2Basis_mono hnat (twoSegBasis_isAdd2Basis ht))
    _ ≤ (twoSegBasis t).card := Finset.card_le_card Finset.inter_subset_left
    _ = 2 * t := twoSegBasis_card ht

/-! ### Lemma 1: Asymptotic Bounds and Duality Between `n2Flat` and `g` -/

noncomputable def lambdaStar : ℝ :=
  limsup (fun k : ℕ => (n2Flat k : ℝ) / (k : ℝ) ^ 2) atTop

noncomputable def gammaStar : ℝ :=
  liminf (fun n : ℕ => (g n : ℝ) ^ 2 / (n : ℝ)) atTop

lemma n2Flat_ratio_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (n2Flat k : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 2 + ε := by
  refine eventually_atTop.mpr ⟨max 1 (Nat.ceil (1 / (2 * ε))), fun k hk => ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have htri : 2 * ((n2Flat k : ℝ) + 1) ≤ (k : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast n2Flat_le_triangular hk1
  have hk_eps : 1 / (2 * ε) ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hk))
  have hdiv : 1 / (2 * (k : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)] at hk_eps ⊢
    linarith
  have hrat : (n2Flat k : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 2 + 1 / (2 * (k : ℝ)) := by
    rw [div_le_iff₀ (pow_pos hk_pos 2)]
    have : (1 / 2 + 1 / (2 * (k : ℝ))) * (k : ℝ) ^ 2 = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      field_simp
    linarith
  linarith

lemma n2Flat_ratio_eventually_ge (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 1 / 4 - ε ≤ (n2Flat k : ℝ) / (k : ℝ) ^ 2 := by
  refine eventually_atTop.mpr ⟨max 2 (Nat.ceil (1 / (2 * ε)) + 1), fun k hk => ?_⟩
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 1 ≤ k)
  have hts : (k / 2) ^ 2 + k / 2 ≤ n2Flat k := n2Flat_ge_twoSeg hk2
  have hnat : k ^ 2 - 1 ≤ 4 * n2Flat k := by
    let m := k / 2
    have hdm : k = 2 * m + k % 2 := (Nat.div_add_mod k 2).symm
    have hmod : k % 2 ≤ 1 := by omega
    have hsq : k ^ 2 ≤ 4 * (m ^ 2 + m) + 1 := by
      rw [hdm]
      nlinarith
    have hts' : m ^ 2 + m ≤ n2Flat k := hts
    omega
  have hreal : (k : ℝ) ^ 2 - 1 ≤ 4 * (n2Flat k : ℝ) := by
    have hk1 : 1 ≤ k ^ 2 := by nlinarith
    exact_mod_cast hnat
  have hk_eps : 1 / (2 * ε) ≤ k := by
    have : Nat.ceil (1 / (2 * ε)) ≤ k := le_trans (by omega) ((le_max_right _ _).trans hk)
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hk2_eps : 1 / (4 * (k : ℝ) ^ 2) ≤ ε := by
    have : 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h1 : 1 / (2 * (k : ℝ)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)] at hk_eps ⊢
      linarith
    have h2 : 1 / (4 * (k : ℝ) ^ 2) ≤ 1 / (2 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h2.trans h1
  have hrat : 1 / 4 - 1 / (4 * (k : ℝ) ^ 2) ≤ (n2Flat k : ℝ) / (k : ℝ) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hk_pos 2)]
    have : (1 / 4 - 1 / (4 * (k : ℝ) ^ 2)) * (k : ℝ) ^ 2 = ((k : ℝ) ^ 2 - 1) / 4 := by
      field_simp
    linarith
  linarith

lemma lambdaStar_bounds : 1 / 4 ≤ lambdaStar ∧ lambdaStar ≤ 1 / 2 := by
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) (fun k : ℕ => (n2Flat k : ℝ) / (k : ℝ) ^ 2) := by
    refine ⟨0, fun a ha => ?_⟩
    rw [eventually_map] at ha
    rcases (ha.and (eventually_ge_atTop 1)).exists with ⟨k, hka, _⟩
    have hnn : 0 ≤ (n2Flat k : ℝ) / (k : ℝ) ^ 2 := by positivity
    exact hnn.trans hka
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun k : ℕ => (n2Flat k : ℝ) / (k : ℝ) ^ 2) :=
    ⟨1, eventually_map.mpr ((n2Flat_ratio_eventually_le (1 / 2) (by norm_num)).mono fun _ h => by linarith)⟩
  have hle : lambdaStar ≤ 1 / 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact limsup_le_of_le hcob (n2Flat_ratio_eventually_le ε hε)
  have hge : 1 / 4 ≤ lambdaStar := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hsub : 1 / 4 - ε ≤ lambdaStar := by
      refine le_limsup_of_le hbdd fun b hb => ?_
      rcases (hb.and (n2Flat_ratio_eventually_ge ε hε)).exists with ⟨k, hkb, hka⟩
      exact hka.trans hkb
    linarith
  exact ⟨hge, hle⟩

lemma g_ratio_eventually_ge (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 - ε ≤ (g n : ℝ) ^ 2 / (n : ℝ) := by
  let M := Nat.ceil (4 / ε) + 1
  have hM1 : 1 ≤ M := by omega
  refine eventually_atTop.mpr ⟨M ^ 2, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (by nlinarith) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hgn : Real.sqrt (2 * (n : ℝ)) - 1 / 2 ≤ (g n : ℝ) := by
    have h1 := g_lower_elementary n
    have h2 : Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt (2 * (n : ℝ) + 9 / 4) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hsqrt_ge : (M : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hn
  have hM : 4 / ε < (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [Nat.le_ceil (4 / ε)]
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hgn_pos : 0 ≤ Real.sqrt (2 * (n : ℝ)) - 1 / 2 := by
    have : 1 ≤ Real.sqrt n := le_trans (by exact_mod_cast hM1) hsqrt_ge
    have : 1 ≤ Real.sqrt (2 * (n : ℝ)) := by
      have : (1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
      exact Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have hsq : (Real.sqrt (2 * (n : ℝ)) - 1 / 2) ^ 2 ≤ (g n : ℝ) ^ 2 :=
    pow_le_pow_left₀ hgn_pos hgn 2
  have hexp : (Real.sqrt (2 * (n : ℝ)) - 1 / 2) ^ 2 =
      2 * (n : ℝ) - Real.sqrt (2 * (n : ℝ)) + 1 / 4 := by
    rw [sub_sq, Real.sq_sqrt (by positivity)]
    ring
  have hdiv : Real.sqrt (2 * (n : ℝ)) / (n : ℝ) ≤ ε := by
    have h1 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt n :=
      Real.sqrt_mul (by norm_num) _
    have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2 : Real.sqrt (2 * (n : ℝ)) / (n : ℝ) = Real.sqrt 2 / Real.sqrt n := by
      have hsq_n : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by positivity)).symm
      rw [h1]
      nth_rw 2 [hsq_n]
      rw [mul_div_mul_right _ _ hsqrt_pos.ne']
    rw [h2, div_le_iff₀ hsqrt_pos]
    have : 2 ≤ ε * Real.sqrt n := by
      have : 4 ≤ ε * M := by
        rw [mul_comm, ← div_le_iff₀ hε]
        linarith
      nlinarith
    linarith
  rw [le_div_iff₀ hn_pos]
  rw [hexp] at hsq
  have h3 : (2 - ε) * (n : ℝ) ≤ 2 * (n : ℝ) - Real.sqrt (2 * (n : ℝ)) + 1 / 4 := by
    rw [div_le_iff₀ hn_pos] at hdiv
    linarith
  linarith

lemma g_ratio_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (g n : ℝ) ^ 2 / (n : ℝ) ≤ 4 + ε := by
  let M := Nat.ceil (16 / ε) + 1
  have hM1 : 1 ≤ M := by omega
  refine eventually_atTop.mpr ⟨M ^ 2, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (by nlinarith) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt_ge : (M : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hM : 16 / ε < (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [Nat.le_ceil (16 / ε)]
  have hg_le : (g n : ℝ) ≤ 2 * (Real.sqrt n + 1) := by
    have h1 : (g n : ℝ) ≤ 2 * (Nat.ceil (Real.sqrt n) : ℝ) := by exact_mod_cast g_le_two_ceil_sqrt hn1
    have h2 : (Nat.ceil (Real.sqrt n) : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    linarith
  have hsq : (g n : ℝ) ^ 2 ≤ 4 * (n : ℝ) + 8 * Real.sqrt n + 4 := by
    have h1 := pow_le_pow_left₀ (by positivity) hg_le 2
    have h2 : (2 * (Real.sqrt n + 1)) ^ 2 = 4 * (n : ℝ) + 8 * Real.sqrt n + 4 := by
      rw [mul_pow, add_sq, Real.sq_sqrt (by positivity)]
      ring
    linarith
  have hrem : 8 * Real.sqrt n + 4 ≤ ε * (n : ℝ) := by
    have h12 : (8 * Real.sqrt n + 4) ≤ 12 * Real.sqrt n := by
      have : 1 ≤ Real.sqrt n := le_trans (by exact_mod_cast hM1) hsqrt_ge
      linarith
    have h_n : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by positivity)).symm
    have h12s : 12 ≤ ε * Real.sqrt n := by
      have : 16 ≤ ε * M := by
        rw [mul_comm, ← div_le_iff₀ hε]
        linarith
      nlinarith
    have hmul : 12 * Real.sqrt n ≤ ε * (Real.sqrt n * Real.sqrt n) := by
      nlinarith [hsqrt_pos]
    rw [← h_n] at hmul
    linarith
  rw [div_le_iff₀ hn_pos]
  linarith

lemma gammaStar_bounds : 2 ≤ gammaStar ∧ gammaStar ≤ 4 := by
  have hcob : atTop.IsCoboundedUnder (· ≥ ·) (fun n : ℕ => (g n : ℝ) ^ 2 / (n : ℝ)) := by
    refine ⟨5, fun a ha => ?_⟩
    rw [eventually_map] at ha
    rcases (ha.and (g_ratio_eventually_le 1 (by norm_num))).exists with ⟨n, hna, hn5⟩
    linarith
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ => (g n : ℝ) ^ 2 / (n : ℝ)) :=
    ⟨1, eventually_map.mpr ((g_ratio_eventually_ge 1 (by norm_num)).mono fun _ h => by linarith)⟩
  have hge : 2 ≤ gammaStar := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hsub : 2 - ε ≤ gammaStar := le_liminf_of_le hcob (g_ratio_eventually_ge ε hε)
    linarith
  have hle : gammaStar ≤ 4 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine liminf_le_of_le hbdd fun b hb => ?_
    rcases (hb.and (g_ratio_eventually_le ε hε)).exists with ⟨n, hbn, hn4⟩
    linarith
  exact ⟨hge, hle⟩

/-- **Lemma 1 (Duality):** `gammaStar * lambdaStar = 1`, hence `gammaStar = 1 / lambdaStar`. -/
theorem gammaStar_mul_lambdaStar_eq_one : gammaStar * lambdaStar = 1 := by
  have hlam := lambdaStar_bounds
  have hgam := gammaStar_bounds
  have hlam_pos : 0 < lambdaStar := by linarith
  have hgam_pos : 0 < gammaStar := by linarith
  have hcob_lam : atTop.IsCoboundedUnder (· ≤ ·) (fun k : ℕ => (n2Flat k : ℝ) / (k : ℝ) ^ 2) := by
    refine ⟨0, fun a ha => ?_⟩
    rw [eventually_map] at ha
    rcases (ha.and (eventually_ge_atTop 1)).exists with ⟨k, hka, _⟩
    exact le_trans (by positivity) hka
  have hbdd_lam : atTop.IsBoundedUnder (· ≤ ·) (fun k : ℕ => (n2Flat k : ℝ) / (k : ℝ) ^ 2) :=
    ⟨1, eventually_map.mpr ((n2Flat_ratio_eventually_le (1 / 2) (by norm_num)).mono fun _ h => by linarith)⟩
  have hcob_gam : atTop.IsCoboundedUnder (· ≥ ·) (fun n : ℕ => (g n : ℝ) ^ 2 / (n : ℝ)) := by
    refine ⟨5, fun a ha => ?_⟩
    rw [eventually_map] at ha
    rcases (ha.and (g_ratio_eventually_le 1 (by norm_num))).exists with ⟨n, hna, hn5⟩
    linarith
  have hbdd_gam : atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ => (g n : ℝ) ^ 2 / (n : ℝ)) :=
    ⟨1, eventually_map.mpr ((g_ratio_eventually_ge 1 (by norm_num)).mono fun _ h => by linarith)⟩
  have hle : gammaStar * lambdaStar ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ0, hgt1, hdg, hdl⟩ :
        ∃ δ > 0, (gammaStar - δ) * (lambdaStar - δ) > 1 ∧ δ < gammaStar ∧ δ < lambdaStar := by
      let d := min (min (gammaStar / 2) (lambdaStar / 2))
        ((gammaStar * lambdaStar - 1) / (2 * (gammaStar + lambdaStar + 1)))
      refine ⟨d, ?_, ?_, ?_, ?_⟩
      · have : 0 < gammaStar * lambdaStar - 1 := by linarith
        positivity
      · have hd1 : d ≤ gammaStar / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have hd2 : d ≤ lambdaStar / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have hd3 : d ≤ (gammaStar * lambdaStar - 1) / (2 * (gammaStar + lambdaStar + 1)) := min_le_right _ _
        have hmul : d * (gammaStar + lambdaStar + 1) ≤ (gammaStar * lambdaStar - 1) / 2 := by
          rw [le_div_iff₀ (by positivity)] at hd3
          linarith
        have : (gammaStar - d) * (lambdaStar - d) = gammaStar * lambdaStar - d * (gammaStar + lambdaStar) + d ^ 2 := by ring
        nlinarith [sq_nonneg d]
      · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
      · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
    let a := gammaStar - δ
    let b := lambdaStar - δ
    have ha_pos : 0 < a := sub_pos.mpr hdg
    have hb_pos : 0 < b := sub_pos.mpr hdl
    have hev_a : ∀ᶠ n : ℕ in atTop, a ≤ (g n : ℝ) ^ 2 / (n : ℝ) := by
      by_contra hnot
      have hle_a : gammaStar ≤ a := by
        refine liminf_le_of_le hbdd_gam fun c hc => ?_
        by_contra hca
        apply hnot
        have hlt : a < c := lt_of_not_ge hca
        exact hc.mono fun n hn => hlt.le.trans hn
      linarith
    rw [eventually_atTop] at hev_a
    rcases hev_a with ⟨N1, hN1⟩
    have hfreq_b : ∃ᶠ k : ℕ in atTop, b < (n2Flat k : ℝ) / (k : ℝ) ^ 2 := by
      by_contra hnot
      rw [not_frequently] at hnot
      have hle_b : lambdaStar ≤ b := limsup_le_of_le hcob_lam (hnot.mono fun k hk => not_lt.mp hk)
      linarith
    let K1 := max 1 (Nat.ceil (Real.sqrt (N1 / b)) + 1)
    rw [frequently_atTop] at hfreq_b
    rcases hfreq_b K1 with ⟨k, hkK, hbk⟩
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hkK
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk_sq : (N1 : ℝ) ≤ b * (k : ℝ) ^ 2 := by
      have hk_ge : Real.sqrt (N1 / b) ≤ (k : ℝ) := by
        have : Nat.ceil (Real.sqrt (N1 / b)) ≤ k := le_trans (by omega) (le_trans (le_max_right _ _) hkK)
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have h1 : (N1 : ℝ) / b ≤ (k : ℝ) ^ 2 := by
        calc
          (N1 : ℝ) / b = (Real.sqrt (N1 / b)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk_ge 2
      rw [div_le_iff₀ hb_pos] at h1
      linarith
    let n := n2Flat k
    have hn_gt : (N1 : ℝ) < (n : ℝ) := by
      have : b * (k : ℝ) ^ 2 < (n : ℝ) := by rwa [lt_div_iff₀ (pow_pos hk_pos 2)] at hbk
      linarith
    have hn_ge : N1 ≤ n := by exact_mod_cast hn_gt.le
    have hn_pos : (0 : ℝ) < n := by linarith [show (0 : ℝ) ≤ N1 by positivity]
    have ha_n : a ≤ (g n : ℝ) ^ 2 / (n : ℝ) := hN1 n hn_ge
    have hg_le_k : g n ≤ k := g_le_of_le_n2Flat hk1 le_rfl
    have hg_le_kr : (g n : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have : (g n : ℝ) ≤ k := by exact_mod_cast hg_le_k
      exact pow_le_pow_left₀ (by positivity) this 2
    have hprod : a * b < 1 := by
      calc
        a * b < a * ((n : ℝ) / (k : ℝ) ^ 2) := mul_lt_mul_of_pos_left hbk ha_pos
        _ ≤ ((g n : ℝ) ^ 2 / (n : ℝ)) * ((n : ℝ) / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right ha_n (by positivity)
        _ = (g n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by field_simp [hn_pos.ne', hk_pos.ne']
        _ ≤ 1 := (div_le_one (pow_pos hk_pos 2)).mpr hg_le_kr
    linarith
  have hge : 1 ≤ gammaStar * lambdaStar := by
    by_contra hlt
    push Not at hlt
    let d := (1 - gammaStar * lambdaStar) / (2 * (gammaStar + lambdaStar + 1))
    have hd_pos : 0 < d := by
      have : 0 < 1 - gammaStar * lambdaStar := by linarith
      positivity
    let a := gammaStar + d
    let b := lambdaStar + d
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by positivity
    have hprod_lt : a * b < 1 := by
      have hmul : d * (gammaStar + lambdaStar + d) < 1 - gammaStar * lambdaStar := by
        have h1 : d * (gammaStar + lambdaStar + 1) = (1 - gammaStar * lambdaStar) / 2 := by
          dsimp [d]
          have hne : gammaStar + lambdaStar + 1 ≠ 0 := by linarith
          field_simp
        have hd1 : d < 1 := by
          have hsum : 1 ≤ gammaStar + lambdaStar + 1 := by linarith
          nlinarith
        nlinarith
      have : a * b = gammaStar * lambdaStar + d * (gammaStar + lambdaStar + d) := by dsimp [a, b]; ring
      linarith
    have hev_b : ∀ᶠ k : ℕ in atTop, (n2Flat k : ℝ) / (k : ℝ) ^ 2 ≤ b := by
      by_contra hnot
      have hle_b : b ≤ lambdaStar := by
        refine le_limsup_of_le hbdd_lam fun c hc => ?_
        by_contra hcb
        apply hnot
        have hlt : c < b := lt_of_not_ge hcb
        exact hc.mono fun k hk => hk.trans hlt.le
      linarith
    rw [eventually_atTop] at hev_b
    rcases hev_b with ⟨K1, hK1⟩
    have hfreq_a : ∃ᶠ n : ℕ in atTop, (g n : ℝ) ^ 2 / (n : ℝ) < a := by
      by_contra hnot
      rw [not_frequently] at hnot
      have hge_a : a ≤ gammaStar := le_liminf_of_le hcob_gam (hnot.mono fun n hn => not_lt.mp hn)
      linarith
    let N1 := max 1 (K1 ^ 2 + 1)
    rw [frequently_atTop] at hfreq_a
    rcases hfreq_a N1 with ⟨n, hnN, hna⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hnN
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hg_ge_K1 : K1 ≤ g n := by
      have h2 := g_sq_add_g_ge n
      have hK_sq : K1 ^ 2 < n := by
        have : K1 ^ 2 + 1 ≤ n := le_trans (le_max_right _ _) hnN
        omega
      by_contra hlt_k
      have hle_k : g n + 1 ≤ K1 := by omega
      have : g n * (g n + 1) ≤ K1 * K1 := Nat.mul_le_mul (by omega) hle_k
      nlinarith
    let k := g n
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast g_pos n
    have hkb : (n2Flat k : ℝ) / (k : ℝ) ^ 2 ≤ b := hK1 k hg_ge_K1
    have hn_le_n2 : (n : ℝ) ≤ (n2Flat k : ℝ) := by exact_mod_cast n_le_n2Flat_g n
    have hn_le_bk : (n : ℝ) ≤ b * (k : ℝ) ^ 2 := by
      calc
        (n : ℝ) ≤ (n2Flat k : ℝ) := hn_le_n2
        _ ≤ b * (k : ℝ) ^ 2 := by rwa [div_le_iff₀ (pow_pos hk_pos 2)] at hkb
    have hna_mul : (k : ℝ) ^ 2 < a * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hna
    have hba : (n : ℝ) ≤ (b * a) * (n : ℝ) := by nlinarith
    linarith [mul_lt_mul_of_pos_right hprod_lt hn_pos]
  exact le_antisymm hle hge

theorem gammaStar_eq_inv_lambdaStar : gammaStar = 1 / lambdaStar := by
  have hlam : lambdaStar ≠ 0 := by linarith [lambdaStar_bounds.1]
  rw [eq_div_iff hlam]
  exact gammaStar_mul_lambdaStar_eq_one

/-! ### 4-Segment Tiling Structural Lemmas -/

section FourSegmentTiling

def segV (t : ℕ) : Finset ℕ := Finset.range (t + 1)
def segH0 (t : ℕ) : Finset ℕ := (Finset.range t).image (fun i => i * t)
def segS1 (t : ℕ) : Finset ℕ := (Finset.range t).image (fun i => i * (t + 1))
def segSm1 (t : ℕ) : Finset ℕ := (Finset.range t).image (fun i => i * (t - 1))

def shiftSet (U : ℕ) (S idx : Finset ℕ) : Finset ℕ :=
  idx.biUnion (fun x => S.image (fun s => s + U * x))

def fourSegBasis (t : ℕ) (I J K L : Finset ℕ) : Finset ℕ :=
  let U := t * (t - 1)
  shiftSet U (segV t) I ∪ shiftSet U (segH0 t) J ∪ shiftSet U (segS1 t) K ∪ shiftSet U (segSm1 t) L

lemma shiftSet_card_le (U : ℕ) (S idx : Finset ℕ) :
    (shiftSet U S idx).card ≤ idx.card * S.card := by
  calc
    (shiftSet U S idx).card ≤ ∑ _ ∈ idx, S.card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
    _ = idx.card * S.card := by simp

lemma fourSegBasis_card_le {t : ℕ} (I J K L : Finset ℕ) :
    (fourSegBasis t I J K L).card ≤ (I.card + J.card + K.card + L.card) * t + I.card := by
  let U := t * (t - 1)
  have hv : (segV t).card = t + 1 := Finset.card_range (t + 1)
  have hh : (segH0 t).card ≤ t := Finset.card_image_le.trans (by simp)
  have hs1 : (segS1 t).card ≤ t := Finset.card_image_le.trans (by simp)
  have hsm1 : (segSm1 t).card ≤ t := Finset.card_image_le.trans (by simp)
  have h1 : (shiftSet U (segV t) I).card ≤ I.card * t + I.card := by
    have := shiftSet_card_le U (segV t) I
    rw [hv, mul_add, mul_one] at this
    exact this
  have h2 : (shiftSet U (segH0 t) J).card ≤ J.card * t :=
    (shiftSet_card_le U (segH0 t) J).trans (Nat.mul_le_mul_left _ hh)
  have h3 : (shiftSet U (segS1 t) K).card ≤ K.card * t :=
    (shiftSet_card_le U (segS1 t) K).trans (Nat.mul_le_mul_left _ hs1)
  have h4 : (shiftSet U (segSm1 t) L).card ≤ L.card * t :=
    (shiftSet_card_le U (segSm1 t) L).trans (Nat.mul_le_mul_left _ hsm1)
  have hunion : (fourSegBasis t I J K L).card ≤
      (shiftSet U (segV t) I).card + (shiftSet U (segH0 t) J).card +
      (shiftSet U (segS1 t) K).card + (shiftSet U (segSm1 t) L).card := by
    unfold fourSegBasis
    have hu1 := Finset.card_union_le
      (shiftSet U (segV t) I ∪ shiftSet U (segH0 t) J ∪ shiftSet U (segS1 t) K)
      (shiftSet U (segSm1 t) L)
    have hu2 := Finset.card_union_le
      (shiftSet U (segV t) I ∪ shiftSet U (segH0 t) J)
      (shiftSet U (segS1 t) K)
    have hu3 := Finset.card_union_le (shiftSet U (segV t) I) (shiftSet U (segH0 t) J)
    exact hu1.trans (Nat.add_le_add_right (hu2.trans (Nat.add_le_add_right hu3 _)) _)
  calc
    (fourSegBasis t I J K L).card
        ≤ (I.card * t + I.card) + J.card * t + K.card * t + L.card * t := by
          exact hunion.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4)
    _ = (I.card + J.card + K.card + L.card) * t + I.card := by ring

lemma mem_shiftSet_of_mem {U : ℕ} {S idx : Finset ℕ} {s x : ℕ}
    (hs : s ∈ S) (hx : x ∈ idx) : s + U * x ∈ shiftSet U S idx :=
  Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩

private lemma seg_V_H0_cover {t r : ℕ} (ht : 2 ≤ t) (hr : r < t * (t - 1)) :
    ∃ v ∈ segV t, ∃ h ∈ segH0 t, v + h = r := by
  have ht0 : 0 < t := by omega
  let q := r / t
  let rem := r % t
  have hq : q < t := by
    rw [Nat.div_lt_iff_lt_mul ht0]
    have : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
    omega
  refine ⟨rem, Finset.mem_range.mpr (by have := Nat.mod_lt r ht0; omega),
    q * t, Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, rfl⟩, ?_⟩
  have hdm := Nat.div_add_mod r t
  rw [mul_comm] at hdm
  dsimp [q, rem]
  omega

private lemma seg_V_S1_cover {t r : ℕ} (ht : 2 ≤ t) (hr : r < t * (t - 1)) :
    ∃ v ∈ segV t, ∃ s ∈ segS1 t, v + s = r := by
  have ht1 : 0 < t + 1 := by omega
  let q := r / (t + 1)
  let rem := r % (t + 1)
  have hq : q < t := by
    rw [Nat.div_lt_iff_lt_mul ht1]
    have : t * (t - 1) ≤ t * (t + 1) := Nat.mul_le_mul_left t (by omega)
    omega
  refine ⟨rem, Finset.mem_range.mpr (by have := Nat.mod_lt r ht1; omega),
    q * (t + 1), Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, rfl⟩, ?_⟩
  have hdm := Nat.div_add_mod r (t + 1)
  rw [mul_comm] at hdm
  dsimp [q, rem]
  omega

private lemma seg_V_Sm1_cover {t r : ℕ} (ht : 2 ≤ t) (hr : r < t * (t - 1)) :
    ∃ v ∈ segV t, ∃ s ∈ segSm1 t, v + s = r := by
  have htm1 : 0 < t - 1 := by omega
  let q := r / (t - 1)
  let rem := r % (t - 1)
  have hq : q < t := by
    rw [Nat.div_lt_iff_lt_mul htm1]
    exact hr
  refine ⟨rem, Finset.mem_range.mpr (by have := Nat.mod_lt r htm1; omega),
    q * (t - 1), Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, rfl⟩, ?_⟩
  have hdm := Nat.div_add_mod r (t - 1)
  rw [mul_comm] at hdm
  dsimp [q, rem]
  omega

private lemma seg_H0_S1_cover_pair {t r : ℕ} (ht : 2 ≤ t) (hr : r < t * (t - 1)) :
    (∃ h ∈ segH0 t, ∃ s ∈ segS1 t, h + s = r) ∨
    (∃ h ∈ segH0 t, ∃ s ∈ segS1 t, h + s = t * (t - 1) + r) := by
  have ht0 : 0 < t := by omega
  let b := r % t
  have hb : b < t := Nat.mod_lt r ht0
  have hbt1 : b * (t + 1) = b * t + b := by ring
  let q := r / t
  have hdm : q * t + b = r := by
    have := Nat.div_add_mod r t
    dsimp [q, b]
    rw [mul_comm] at this
    exact this
  by_cases hle : b * (t + 1) ≤ r
  · left
    let d := r - b * (t + 1)
    have hbt : b ≤ q := by
      have : b * t ≤ q * t := by omega
      exact Nat.le_of_mul_le_mul_right this ht0
    have hd_eq : d = (q - b) * t := by
      rw [Nat.sub_mul]
      omega
    have hd_mod : d % t = 0 := by rw [hd_eq, Nat.mul_mod_left]
    let a := d / t
    have ha : a < t := by
      rw [Nat.div_lt_iff_lt_mul ht0]
      have : d < t * (t - 1) := by omega
      have : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
      omega
    refine ⟨a * t, Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩,
      b * (t + 1), Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩, ?_⟩
    have := Nat.div_add_mod d t
    rw [hd_mod, add_zero, mul_comm t a] at this
    omega
  · right
    let z := t * (t - 1) + r
    have hqb_lt : q < b := by
      have : q * t < b * t := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hle_z : b * (t + 1) ≤ z := by
      have hb1 : 1 ≤ b := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le q) hqb_lt)
      have h1 : b ≤ t - 1 := Nat.le_pred_of_lt hb
      have h2 : (b - 1) * t ≤ (t - 2) * t := Nat.mul_le_mul_right t (by omega)
      have h3 : t * (t - 1) = (t - 2) * t + t := by
        calc
          t * (t - 1) = (t - 1) * t := Nat.mul_comm t (t - 1)
          _ = ((t - 2) + 1) * t := by rw [show t - 1 = (t - 2) + 1 by omega]
          _ = (t - 2) * t + t := by rw [Nat.add_mul, one_mul]
      have h4 : b * t = (b - 1) * t + t := by
        calc
          b * t = ((b - 1) + 1) * t := by rw [Nat.sub_add_cancel hb1]
          _ = (b - 1) * t + t := by rw [Nat.add_mul, one_mul]
      omega
    let d := z - b * (t + 1)
    have hbt : b ≤ (t - 1) + q := by
      have h1 : b ≤ t - 1 := by omega
      exact le_trans h1 (Nat.le_add_right _ _)
    have hd_eq : d = (t - 1 + q - b) * t := by
      rw [Nat.sub_mul, Nat.add_mul, mul_comm (t - 1) t]
      omega
    have hd_mod : d % t = 0 := by rw [hd_eq, Nat.mul_mod_left]
    let a := d / t
    have ha : a < t := by
      rw [Nat.div_lt_iff_lt_mul ht0]
      have : t - 1 + q - b < t := by omega
      have : (t - 1 + q - b) * t < t * t := Nat.mul_lt_mul_of_pos_right this ht0
      omega
    refine ⟨a * t, Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩,
      b * (t + 1), Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩, ?_⟩
    have := Nat.div_add_mod d t
    rw [hd_mod, add_zero, mul_comm t a] at this
    omega

private lemma seg_H0_Sm1_cover_pair {t r : ℕ} (ht : 2 ≤ t) (hr : r < t * (t - 1)) :
    (∃ h ∈ segH0 t, ∃ s ∈ segSm1 t, h + s = r) ∨
    (∃ h ∈ segH0 t, ∃ s ∈ segSm1 t, h + s = t * (t - 1) + r) := by
  have ht0 : 0 < t := by omega
  let b := (t - r % t) % t
  have hb : b < t := Nat.mod_lt _ ht0
  have hb_mul : b * (t - 1) < t * (t - 1) := Nat.mul_lt_mul_of_pos_right hb (by omega)
  have hmod_sum : (r + b) % t = 0 := by
    by_cases hm : r % t = 0
    · have : b = 0 := by simp [b, hm]
      rw [this, add_zero, Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mod_eq_zero hm)]
    · have hlt : r % t < t := Nat.mod_lt r ht0
      have hbeq : b = t - r % t := Nat.mod_eq_of_lt (by omega)
      have hdm := Nat.div_add_mod r t
      have hmul : r + (t - r % t) = (r / t + 1) * t := by
        rw [Nat.add_mul, one_mul, mul_comm (r / t) t]
        omega
      rw [hbeq, hmul, Nat.mul_mod_left]
  have hb_le_bt : b ≤ b * t := Nat.le_mul_of_pos_right b ht0
  have hbm1 : b * (t - 1) = b * t - b := Nat.mul_sub_left_distrib b t 1 |>.trans (by simp)
  by_cases hle : b * (t - 1) ≤ r
  · left
    let d := r - b * (t - 1)
    rcases Nat.dvd_of_mod_eq_zero hmod_sum with ⟨q, hq⟩
    have hqt : r + b = q * t := by rw [hq, mul_comm]
    have hqb : b ≤ q := by
      have : b * t ≤ q * t := by omega
      exact Nat.le_of_mul_le_mul_right this ht0
    have hd_eq : d = (q - b) * t := by
      rw [Nat.sub_mul]
      omega
    have hd_mod : d % t = 0 := by rw [hd_eq, Nat.mul_mod_left]
    let a := d / t
    have ha : a < t := by
      rw [Nat.div_lt_iff_lt_mul ht0]
      have : d < t * (t - 1) := by omega
      have : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
      omega
    refine ⟨a * t, Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩,
      b * (t - 1), Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩, ?_⟩
    have := Nat.div_add_mod d t
    rw [hd_mod, add_zero, mul_comm t a] at this
    omega
  · right
    let z := t * (t - 1) + r
    have hle_z : b * (t - 1) ≤ z := by omega
    let d := z - b * (t - 1)
    rcases Nat.dvd_of_mod_eq_zero hmod_sum with ⟨q, hq⟩
    have hqt : r + b = q * t := by rw [hq, mul_comm]
    have hqb_lt : q < b := by
      have : q * t < b * t := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hqb : b ≤ t - 1 + q := by
      have : b * t ≤ (t - 1 + q) * t := by
        rw [Nat.add_mul, mul_comm (t - 1) t]
        omega
      exact Nat.le_of_mul_le_mul_right this ht0
    have hd_eq : d = (t - 1 + q - b) * t := by
      rw [Nat.sub_mul, Nat.add_mul, mul_comm (t - 1) t]
      omega
    have hd_mod : d % t = 0 := by rw [hd_eq, Nat.mul_mod_left]
    let a := d / t
    have ha : a < t := by
      rw [Nat.div_lt_iff_lt_mul ht0]
      have : t - 1 + q - b < t := by omega
      have : (t - 1 + q - b) * t < t * t := Nat.mul_lt_mul_of_pos_right this ht0
      omega
    refine ⟨a * t, Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩,
      b * (t - 1), Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩, ?_⟩
    have := Nat.div_add_mod d t
    rw [hd_mod, add_zero, mul_comm t a] at this
    omega

private lemma seg_S1_Sm1_cover_pair {t r : ℕ} (ht : 4 ≤ t) (heven : Even t) (hr : r < t * (t - 1)) :
    (∃ s1 ∈ segS1 t, ∃ s2 ∈ segSm1 t, s1 + s2 = r) ∨
    (∃ s1 ∈ segS1 t, ∃ s2 ∈ segSm1 t, s1 + s2 = t * (t - 1) + r) := by
  have htm1 : 0 < t - 1 := by omega
  rcases heven with ⟨m, hm⟩
  let v := r % (t - 1)
  have hv_lt : v < t - 1 := Nat.mod_lt r htm1
  let i := if v % 2 = 0 then v / 2 else (v + (t - 1)) / 2
  have hi_le : i ≤ t - 2 := by
    dsimp [i]
    split_ifs <;> omega
  have hi_lt : i < t := by omega
  have hi_mul : i * (t + 1) < t * (t - 1) := by
    have h1 : i * (t + 1) ≤ (t - 2) * (t + 1) := Nat.mul_le_mul_right (t + 1) hi_le
    have h2 : (t - 2) * (t + 1) + 2 = t * (t - 1) := by
      zify [show 2 ≤ t by omega, show 1 ≤ t by omega]
      ring
    omega
  have h2i_sub : (t - 1) ∣ (2 * i - v) ∧ v ≤ 2 * i := by
    dsimp [i]
    split_ifs with hv0
    · refine ⟨⟨0, ?_⟩, by omega⟩
      omega
    · refine ⟨⟨1, ?_⟩, by omega⟩
      omega
  let u := r / (t - 1)
  have hdm : u * (t - 1) + v = r := by
    have := Nat.div_add_mod r (t - 1)
    dsimp [u, v]
    rw [mul_comm] at this
    exact this
  have hi_split : i * (t + 1) = i * (t - 1) + 2 * i := by
    have : t + 1 = (t - 1) + 2 := by omega
    rw [this, mul_add, mul_comm i 2]
  by_cases hle : i * (t + 1) ≤ r
  · left
    let d := r - i * (t + 1)
    rcases h2i_sub.1 with ⟨c, hc⟩
    have hc' : c * (t - 1) = 2 * i - v := by rw [← mul_comm (t - 1) c, ← hc]
    have huc : i + c ≤ u := by
      have : (i + c) * (t - 1) ≤ u * (t - 1) := by
        rw [Nat.add_mul, hc']
        have := h2i_sub.2
        omega
      exact Nat.le_of_mul_le_mul_right this htm1
    have hd_eq : d = (u - (i + c)) * (t - 1) := by
      rw [Nat.sub_mul, Nat.add_mul, hc']
      have := h2i_sub.2
      omega
    have hd_mod : d % (t - 1) = 0 := by rw [hd_eq, Nat.mul_mod_left]
    let j := d / (t - 1)
    have hj : j < t := by
      rw [Nat.div_lt_iff_lt_mul htm1]
      omega
    refine ⟨i * (t + 1), Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_lt, rfl⟩,
      j * (t - 1), Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, ?_⟩
    have := Nat.div_add_mod d (t - 1)
    rw [hd_mod, add_zero, mul_comm (t - 1) j] at this
    omega
  · right
    let z := t * (t - 1) + r
    have hle_z : i * (t + 1) ≤ z := by omega
    let d := z - i * (t + 1)
    rcases h2i_sub.1 with ⟨c, hc⟩
    have hc' : c * (t - 1) = 2 * i - v := by rw [← mul_comm (t - 1) c, ← hc]
    have huc : i + c ≤ t + u := by
      have : (i + c) * (t - 1) ≤ (t + u) * (t - 1) := by
        rw [Nat.add_mul, Nat.add_mul, hc']
        have := h2i_sub.2
        omega
      exact Nat.le_of_mul_le_mul_right this htm1
    have hd_eq : d = (t + u - (i + c)) * (t - 1) := by
      rw [Nat.sub_mul, Nat.add_mul, Nat.add_mul, hc']
      have := h2i_sub.2
      omega
    have hd_mod : d % (t - 1) = 0 := by rw [hd_eq, Nat.mul_mod_left]
    let j := d / (t - 1)
    have hj : j < t := by
      rw [Nat.div_lt_iff_lt_mul htm1]
      omega
    refine ⟨i * (t + 1), Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_lt, rfl⟩,
      j * (t - 1), Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, ?_⟩
    have := Nat.div_add_mod d (t - 1)
    rw [hd_mod, add_zero, mul_comm (t - 1) j] at this
    omega

/-- **4-Segment Tiling Theorem:** For even `t ≥ 4` and `U = t * (t - 1)`, if every tile index
`x < m` is either in `(I+J) ∪ (I+K) ∪ (I+L)` or `{x-1, x}` lies in `(J+K)`, `(J+L)`, or `(K+L)`,
then `fourSegBasis t I J K L` covers `[0, m * U - 1]`. -/
theorem fourSegBasis_covers {t m : ℕ} (ht : 4 ≤ t) (heven : Even t)
    (I J K L : Finset ℕ)
    (hcov : ∀ x < m,
      (∃ a ∈ I, ∃ b ∈ J, a + b = x) ∨
      (∃ a ∈ I, ∃ b ∈ K, a + b = x) ∨
      (∃ a ∈ I, ∃ b ∈ L, a + b = x) ∨
      (1 ≤ x ∧ (∃ a ∈ J, ∃ b ∈ K, a + b = x - 1) ∧ (∃ a ∈ J, ∃ b ∈ K, a + b = x)) ∨
      (1 ≤ x ∧ (∃ a ∈ J, ∃ b ∈ L, a + b = x - 1) ∧ (∃ a ∈ J, ∃ b ∈ L, a + b = x)) ∨
      (1 ≤ x ∧ (∃ a ∈ K, ∃ b ∈ L, a + b = x - 1) ∧ (∃ a ∈ K, ∃ b ∈ L, a + b = x))) :
    ∀ n < m * (t * (t - 1)), ∃ a ∈ fourSegBasis t I J K L, ∃ b ∈ fourSegBasis t I J K L, a + b = n := by
  intro n hn
  let U := t * (t - 1)
  have hU_pos : 0 < U := by dsimp [U]; nlinarith
  let x := n / U
  let r := n % U
  have hx : x < m := (Nat.div_lt_iff_lt_mul hU_pos).mpr hn
  have hr : r < U := Nat.mod_lt n hU_pos
  have hnx : n = x * U + r := (Nat.div_add_mod n U).symm.trans (by rw [mul_comm])
  have memV : ∀ {v xi}, v ∈ segV t → xi ∈ I → v + U * xi ∈ fourSegBasis t I J K L := by
    intro v xi hv hxi
    unfold fourSegBasis
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_shiftSet_of_mem hv hxi)))
  have memH0 : ∀ {h xj}, h ∈ segH0 t → xj ∈ J → h + U * xj ∈ fourSegBasis t I J K L := by
    intro h xj hh hxj
    unfold fourSegBasis
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_shiftSet_of_mem hh hxj)))
  have memS1 : ∀ {s xk}, s ∈ segS1 t → xk ∈ K → s + U * xk ∈ fourSegBasis t I J K L := by
    intro s xk hs hxk
    unfold fourSegBasis
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_shiftSet_of_mem hs hxk))
  have memSm1 : ∀ {s xl}, s ∈ segSm1 t → xl ∈ L → s + U * xl ∈ fourSegBasis t I J K L := by
    intro s xl hs hxl
    unfold fourSegBasis
    exact Finset.mem_union_right _ (mem_shiftSet_of_mem hs hxl)
  rcases hcov x hx with
    ⟨xi, hxi, xj, hxj, hxij⟩ | ⟨xi, hxi, xk, hxk, hxik⟩ | ⟨xi, hxi, xl, hxl, hxil⟩ |
    ⟨hx1, ⟨xj1, hxj1, xk1, hxk1, hjk1⟩, ⟨xj2, hxj2, xk2, hxk2, hjk2⟩⟩ |
    ⟨hx1, ⟨xj1, hxj1, xl1, hxl1, hjl1⟩, ⟨xj2, hxj2, xl2, hxl2, hjl2⟩⟩ |
    ⟨hx1, ⟨xk1, hxk1, xl1, hxl1, hkl1⟩, ⟨xk2, hxk2, xl2, hxl2, hkl2⟩⟩
  · rcases seg_V_H0_cover (by omega) hr with ⟨v, hv, h, hh, hvh⟩
    refine ⟨v + U * xi, memV hv hxi, h + U * xj, memH0 hh hxj, ?_⟩
    rw [hnx]; linear_combination hvh + U * hxij
  · rcases seg_V_S1_cover (by omega) hr with ⟨v, hv, s, hs, hvs⟩
    refine ⟨v + U * xi, memV hv hxi, s + U * xk, memS1 hs hxk, ?_⟩
    rw [hnx]; linear_combination hvs + U * hxik
  · rcases seg_V_Sm1_cover (by omega) hr with ⟨v, hv, s, hs, hvs⟩
    refine ⟨v + U * xi, memV hv hxi, s + U * xl, memSm1 hs hxl, ?_⟩
    rw [hnx]; linear_combination hvs + U * hxil
  · rcases seg_H0_S1_cover_pair (by omega) hr with ⟨h, hh, s, hs, hhs⟩ | ⟨h, hh, s, hs, hhs⟩
    · refine ⟨h + U * xj2, memH0 hh hxj2, s + U * xk2, memS1 hs hxk2, ?_⟩
      rw [hnx]; linear_combination hhs + U * hjk2
    · refine ⟨h + U * xj1, memH0 hh hxj1, s + U * xk1, memS1 hs hxk1, ?_⟩
      have hx_sub : (x - 1) + 1 = x := Nat.sub_add_cancel hx1
      rw [hnx]; linear_combination hhs + U * hjk1 + U * hx_sub
  · rcases seg_H0_Sm1_cover_pair (by omega) hr with ⟨h, hh, s, hs, hhs⟩ | ⟨h, hh, s, hs, hhs⟩
    · refine ⟨h + U * xj2, memH0 hh hxj2, s + U * xl2, memSm1 hs hxl2, ?_⟩
      rw [hnx]; linear_combination hhs + U * hjl2
    · refine ⟨h + U * xj1, memH0 hh hxj1, s + U * xl1, memSm1 hs hxl1, ?_⟩
      have hx_sub : (x - 1) + 1 = x := Nat.sub_add_cancel hx1
      rw [hnx]; linear_combination hhs + U * hjl1 + U * hx_sub
  · rcases seg_S1_Sm1_cover_pair ht heven hr with ⟨s1, hs1, s2, hs2, hss⟩ | ⟨s1, hs1, s2, hs2, hss⟩
    · refine ⟨s1 + U * xk2, memS1 hs1 hxk2, s2 + U * xl2, memSm1 hs2 hxl2, ?_⟩
      rw [hnx]; linear_combination hss + U * hkl2
    · refine ⟨s1 + U * xk1, memS1 hs1 hxk1, s2 + U * xl1, memSm1 hs2 hxl1, ?_⟩
      have hx_sub : (x - 1) + 1 = x := Nat.sub_add_cancel hx1
      rw [hnx]; linear_combination hss + U * hkl1 + U * hx_sub

end FourSegmentTiling

end Erdos791
