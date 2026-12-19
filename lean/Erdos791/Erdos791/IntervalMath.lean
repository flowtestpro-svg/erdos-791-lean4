import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Integer-Scaled Interval Arithmetic & Adaptive 1D Cubic-Taylor Verifier

This module implements outward-rounded `S = 2^50` integer interval arithmetic (`IV := Int × Int`)
together with the kernel-computable (`Bool`) verifier `verifyTree1D` and its complete
real-analysis soundness proof (`verifyTree1D_sound`).

Mathematical design:
- `IV.Mem v x` means `(v.1 : ℝ) ≤ x * S ≤ (v.2 : ℝ)` where `S = 2^50`.
- For any smooth+step function `f(x) + step(x)` defined via trigonometric polynomials,
  exponentials, and piecewise-constant step indicators `1_{x ≤ bp}` / `1_{bp ≤ x}`,
  each leaf of `Tree1D` encloses `(f(m), f'(m), f''(m), f'''(m))` via `TrigNode` and
  bounds the 4th derivative remainder `D4 * r^4 / 24` over `[a, b]` using Cauchy's Mean
  Value Theorem (`exists_ratio_hasDerivAt_eq_ratio_slope`).
- Either `[a, b]` is certified as a single interval using `stepMin`, or at internal
  breakpoints it splits `[a, b]` along sorted breakpoints and verifies every endpoint and
  open subinterval.
-/

namespace Erdos791

section IntInterval

/-- Fixed binary scale `S = 2^50 = 1125899906842624`. -/
def S_INT : Int := 1125899906842624

lemma S_INT_eq : S_INT = (2 : Int) ^ 50 := rfl

lemma S_pos_int : (0 : Int) < S_INT := by norm_num [S_INT]

lemma S_pos_real : (0 : ℝ) < (S_INT : ℝ) := by norm_num [S_INT]

abbrev IV := Int × Int

def zIV : IV := (0, 0)

def IV.Mem (v : IV) (x : ℝ) : Prop :=
  (v.1 : ℝ) ≤ x * (S_INT : ℝ) ∧ x * (S_INT : ℝ) ≤ (v.2 : ℝ)

lemma zIV_mem : IV.Mem zIV 0 := by simp [IV.Mem, zIV]

def floorDiv (p d : Int) : Int := p.ediv d
def ceilDiv (p d : Int) : Int := (p + d - 1).ediv d

lemma floorDiv_mul_le {p d : Int} (hd : 0 < d) : floorDiv p d * d ≤ p := by
  unfold floorDiv
  rw [mul_comm]
  exact Int.mul_ediv_self_le hd.ne'

lemma le_ceilDiv_mul {p d : Int} (hd : 0 < d) : p ≤ ceilDiv p d * d := by
  unfold ceilDiv
  have hmod : (p + d - 1) % d < d := Int.emod_lt_of_pos (p + d - 1) hd
  have hdm : ((p + d - 1).ediv d) * d + (p + d - 1) % d = p + d - 1 := by
    rw [mul_comm]
    exact Int.mul_ediv_add_emod (p + d - 1) d
  omega

def ivAdd (a b : IV) : IV := (a.1 + b.1, a.2 + b.2)
def ivSub (a b : IV) : IV := (a.1 - b.2, a.2 - b.1)
def ivNeg (a : IV) : IV := (-a.2, -a.1)

def ivAbsHi (a : IV) : Int := max (Int.natAbs a.1 : Int) (Int.natAbs a.2 : Int)

def ivRat (num : Int) (den : Nat) : IV :=
  (floorDiv (num * S_INT) (den : Int), ceilDiv (num * S_INT) (den : Int))

def ivScale (c : Int) (a : IV) : IV :=
  if 0 ≤ c then (floorDiv (c * a.1) S_INT, ceilDiv (c * a.2) S_INT)
  else (floorDiv (c * a.2) S_INT, ceilDiv (c * a.1) S_INT)

def ivScaleRat (num : Int) (den : Nat) (a : IV) : IV :=
  if 0 ≤ num then (floorDiv (num * a.1) (den : Int), ceilDiv (num * a.2) (den : Int))
  else (floorDiv (num * a.2) (den : Int), ceilDiv (num * a.1) (den : Int))

def ivMul (a b : IV) : IV :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (floorDiv (min (min p1 p2) (min p3 p4)) S_INT,
   ceilDiv (max (max p1 p2) (max p3 p4)) S_INT)

lemma ivAdd_mem {a b : IV} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (ivAdd a b).Mem (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [ivAdd, Int.cast_add, add_mul] <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma ivSub_mem {a b : IV} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (ivSub a b).Mem (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [ivSub, Int.cast_sub, sub_mul] <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma ivNeg_mem {a : IV} {x : ℝ} (ha : a.Mem x) :
    (ivNeg a).Mem (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [ivNeg, Int.cast_neg, neg_mul] <;> linarith [ha.1, ha.2]

lemma ivAbsHi_nonneg (a : IV) : 0 ≤ ivAbsHi a := by
  unfold ivAbsHi
  exact le_trans (Int.natCast_nonneg _) (le_max_left _ _)

lemma ivAbsHi_mem {a : IV} {x : ℝ} (ha : a.Mem x) :
    |x| * (S_INT : ℝ) ≤ (ivAbsHi a : ℝ) := by
  have hS : 0 ≤ (S_INT : ℝ) := S_pos_real.le
  rw [← abs_of_nonneg hS, ← abs_mul, abs_le]
  have h1 : -(ivAbsHi a : ℝ) ≤ (a.1 : ℝ) := by
    have ha1 : -(Int.natAbs a.1 : Int) ≤ a.1 := by omega
    have hmax : (Int.natAbs a.1 : Int) ≤ ivAbsHi a := le_max_left _ _
    have hle : -(ivAbsHi a) ≤ a.1 := by omega
    exact_mod_cast hle
  have h2 : (a.2 : ℝ) ≤ (ivAbsHi a : ℝ) := by
    have ha2 : a.2 ≤ (Int.natAbs a.2 : Int) := by omega
    have hmax : (Int.natAbs a.2 : Int) ≤ ivAbsHi a := le_max_right _ _
    have hle : a.2 ≤ ivAbsHi a := le_trans ha2 hmax
    exact_mod_cast hle
  exact ⟨h1.trans ha.1, ha.2.trans h2⟩

lemma ivRat_mem {num : Int} {den : Nat} (hd : 0 < den) :
    (ivRat num den).Mem ((num : ℝ) / (den : ℝ)) := by
  have hd_int : (0 : Int) < den := by exact_mod_cast hd
  have hd_real : (0 : ℝ) < den := by exact_mod_cast hd
  have hlo : (floorDiv (num * S_INT) den : ℝ) * den ≤ (num : ℝ) * S_INT := by
    exact_mod_cast floorDiv_mul_le hd_int
  have hhi : (num : ℝ) * S_INT ≤ (ceilDiv (num * S_INT) den : ℝ) * den := by
    exact_mod_cast le_ceilDiv_mul hd_int
  refine ⟨?_, ?_⟩
  · simp only [ivRat, div_mul_eq_mul_div, le_div_iff₀ hd_real]
    exact hlo
  · simp only [ivRat, div_mul_eq_mul_div, div_le_iff₀ hd_real]
    exact hhi

lemma ivScale_mem (c : Int) {a : IV} {x : ℝ} (ha : a.Mem x) :
    (ivScale c a).Mem (((c : ℝ) / (S_INT : ℝ)) * x) := by
  have hS_pos := S_pos_real
  have hmul : ((c : ℝ) / (S_INT : ℝ)) * x * (S_INT : ℝ) = (c : ℝ) * x := by
    have := hS_pos.ne'; field_simp
  have hcs : (c : ℝ) * (x * (S_INT : ℝ)) = ((c : ℝ) / (S_INT : ℝ)) * x * (S_INT : ℝ) * (S_INT : ℝ) := by
    rw [hmul]; ring
  unfold ivScale
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte]
    have hcR : (0 : ℝ) ≤ c := by exact_mod_cast hc
    have hlo : (c : ℝ) * (a.1 : ℝ) ≤ (c : ℝ) * (x * S_INT) :=
      mul_le_mul_of_nonneg_left ha.1 hcR
    have hhi : (c : ℝ) * (x * S_INT) ≤ (c : ℝ) * (a.2 : ℝ) :=
      mul_le_mul_of_nonneg_left ha.2 hcR
    have hf : (floorDiv (c * a.1) S_INT : ℝ) * S_INT ≤ (c : ℝ) * a.1 := by
      exact_mod_cast floorDiv_mul_le S_pos_int
    have hg : (c : ℝ) * a.2 ≤ (ceilDiv (c * a.2) S_INT : ℝ) * S_INT := by
      exact_mod_cast le_ceilDiv_mul S_pos_int
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  · simp only [hc, ↓reduceIte]
    have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast (by omega : c ≤ 0)
    have hlo : (c : ℝ) * (a.2 : ℝ) ≤ (c : ℝ) * (x * S_INT) :=
      mul_le_mul_of_nonpos_left ha.2 hcR
    have hhi : (c : ℝ) * (x * S_INT) ≤ (c : ℝ) * (a.1 : ℝ) :=
      mul_le_mul_of_nonpos_left ha.1 hcR
    have hf : (floorDiv (c * a.2) S_INT : ℝ) * S_INT ≤ (c : ℝ) * a.2 := by
      exact_mod_cast floorDiv_mul_le S_pos_int
    have hg : (c : ℝ) * a.1 ≤ (ceilDiv (c * a.1) S_INT : ℝ) * S_INT := by
      exact_mod_cast le_ceilDiv_mul S_pos_int
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith

lemma ivScaleRat_mem (num : Int) {den : Nat} (hd : 0 < den) {a : IV} {x : ℝ} (ha : a.Mem x) :
    (ivScaleRat num den a).Mem (((num : ℝ) / (den : ℝ)) * x) := by
  have hd_int : (0 : Int) < den := by exact_mod_cast hd
  have hd_real : (0 : ℝ) < den := by exact_mod_cast hd
  have hrew : ((num : ℝ) / den) * x * S_INT * den = (num : ℝ) * (x * S_INT) := by
    have := hd_real.ne'; field_simp
  unfold ivScaleRat
  by_cases hn : 0 ≤ num
  · simp only [hn, ↓reduceIte]
    have hnR : (0 : ℝ) ≤ num := by exact_mod_cast hn
    have hf : (floorDiv (num * a.1) den : ℝ) * den ≤ (num : ℝ) * a.1 := by
      exact_mod_cast floorDiv_mul_le hd_int
    have hg : (num : ℝ) * a.2 ≤ (ceilDiv (num * a.2) den : ℝ) * den := by
      exact_mod_cast le_ceilDiv_mul hd_int
    have hlo := mul_le_mul_of_nonneg_left ha.1 hnR
    have hhi := mul_le_mul_of_nonneg_left ha.2 hnR
    refine ⟨?_, ?_⟩ <;> nlinarith
  · simp only [hn, ↓reduceIte]
    have hnR : (num : ℝ) ≤ 0 := by exact_mod_cast (by omega : num ≤ 0)
    have hf : (floorDiv (num * a.2) den : ℝ) * den ≤ (num : ℝ) * a.2 := by
      exact_mod_cast floorDiv_mul_le hd_int
    have hg : (num : ℝ) * a.1 ≤ (ceilDiv (num * a.1) den : ℝ) * den := by
      exact_mod_cast le_ceilDiv_mul hd_int
    have hlo := mul_le_mul_of_nonpos_left ha.2 hnR
    have hhi := mul_le_mul_of_nonpos_left ha.1 hnR
    refine ⟨?_, ?_⟩ <;> nlinarith

lemma ivMul_mem {a b : IV} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (ivMul a b).Mem (x * y) := by
  have hS := S_pos_real
  let X := x * (S_INT : ℝ)
  let Y := y * (S_INT : ℝ)
  let p1 : Int := a.1 * b.1
  let p2 : Int := a.1 * b.2
  let p3 : Int := a.2 * b.1
  let p4 : Int := a.2 * b.2
  let mInt : Int := min (min p1 p2) (min p3 p4)
  let MInt : Int := max (max p1 p2) (max p3 p4)
  have hm_le : (mInt : ℝ) ≤ X * Y := by
    have h1 : (mInt : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : (mInt : ℝ) ≤ (p2 : ℝ) := by exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
    have h3 : (mInt : ℝ) ≤ (p3 : ℝ) := by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
    have h4 : (mInt : ℝ) ≤ (p4 : ℝ) := by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
    have hap1 : (a.1 : ℝ) * (b.1 : ℝ) = (p1 : ℝ) := by dsimp only [p1]; push_cast; rfl
    have hap2 : (a.1 : ℝ) * (b.2 : ℝ) = (p2 : ℝ) := by dsimp only [p2]; push_cast; rfl
    have hap3 : (a.2 : ℝ) * (b.1 : ℝ) = (p3 : ℝ) := by dsimp only [p3]; push_cast; rfl
    have hap4 : (a.2 : ℝ) * (b.2 : ℝ) = (p4 : ℝ) := by dsimp only [p4]; push_cast; rfl
    by_cases hY : 0 ≤ Y
    · have hax := mul_le_mul_of_nonneg_right ha.1 hY
      by_cases ha1 : 0 ≤ (a.1 : ℝ)
      · exact h1.trans (hap1.symm ▸ (mul_le_mul_of_nonneg_left hb.1 ha1).trans hax)
      · have ha1' : (a.1 : ℝ) ≤ 0 := le_of_not_ge ha1
        exact h2.trans (hap2.symm ▸ (mul_le_mul_of_nonpos_left hb.2 ha1').trans hax)
    · have hY' : Y ≤ 0 := le_of_not_ge hY
      have hax := mul_le_mul_of_nonpos_right ha.2 hY'
      by_cases ha2 : 0 ≤ (a.2 : ℝ)
      · exact h3.trans (hap3.symm ▸ (mul_le_mul_of_nonneg_left hb.1 ha2).trans hax)
      · have ha2' : (a.2 : ℝ) ≤ 0 := le_of_not_ge ha2
        exact h4.trans (hap4.symm ▸ (mul_le_mul_of_nonpos_left hb.2 ha2').trans hax)
  have hM_ge : X * Y ≤ (MInt : ℝ) := by
    have h1 : (p1 : ℝ) ≤ (MInt : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : (p2 : ℝ) ≤ (MInt : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : (p3 : ℝ) ≤ (MInt : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
    have h4 : (p4 : ℝ) ≤ (MInt : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    have hap1 : (a.1 : ℝ) * (b.1 : ℝ) = (p1 : ℝ) := by dsimp only [p1]; push_cast; rfl
    have hap2 : (a.1 : ℝ) * (b.2 : ℝ) = (p2 : ℝ) := by dsimp only [p2]; push_cast; rfl
    have hap3 : (a.2 : ℝ) * (b.1 : ℝ) = (p3 : ℝ) := by dsimp only [p3]; push_cast; rfl
    have hap4 : (a.2 : ℝ) * (b.2 : ℝ) = (p4 : ℝ) := by dsimp only [p4]; push_cast; rfl
    by_cases hY : 0 ≤ Y
    · have hax := mul_le_mul_of_nonneg_right ha.2 hY
      by_cases ha2 : 0 ≤ (a.2 : ℝ)
      · exact (hax.trans (mul_le_mul_of_nonneg_left hb.2 ha2)).trans (hap4 ▸ h4)
      · have ha2' : (a.2 : ℝ) ≤ 0 := le_of_not_ge ha2
        exact (hax.trans (mul_le_mul_of_nonpos_left hb.1 ha2')).trans (hap3 ▸ h3)
    · have hY' : Y ≤ 0 := le_of_not_ge hY
      have hax := mul_le_mul_of_nonpos_right ha.1 hY'
      by_cases ha1 : 0 ≤ (a.1 : ℝ)
      · exact (hax.trans (mul_le_mul_of_nonneg_left hb.2 ha1)).trans (hap2 ▸ h2)
      · have ha1' : (a.1 : ℝ) ≤ 0 := le_of_not_ge ha1
        exact (hax.trans (mul_le_mul_of_nonpos_left hb.1 ha1')).trans (hap1 ▸ h1)
  have hf : (floorDiv mInt S_INT : ℝ) * S_INT ≤ mInt := by
    exact_mod_cast floorDiv_mul_le S_pos_int
  have hg : (MInt : ℝ) ≤ (ceilDiv MInt S_INT : ℝ) * S_INT := by
    exact_mod_cast le_ceilDiv_mul S_pos_int
  have hXY : X * Y = (x * y) * (S_INT : ℝ) * (S_INT : ℝ) := by
    simp only [X, Y]; ring
  unfold ivMul
  change (floorDiv mInt S_INT : ℝ) ≤ x * y * S_INT ∧ x * y * S_INT ≤ (ceilDiv MInt S_INT : ℝ)
  rw [hXY] at hm_le hM_ge
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

end IntInterval

section SmoothFunctions

/-- Linear-trig-exp function `f(x) = c0 + c1*x + ∑ (cc_i cos(w_i x) + cs_i sin(w_i x)) + ∑ ce_j exp(al_j x)`. -/
noncomputable def trigEval (x : ℝ) : List ℝ → List ℝ → List ℝ → ℝ
  | w :: ws, c :: cs, s :: ss => c * Real.cos (w * x) + s * Real.sin (w * x) + trigEval x ws cs ss
  | _, _, _ => 0

noncomputable def expEval (x : ℝ) : List ℝ → List ℝ → ℝ
  | al :: als, ce :: ces => ce * Real.exp (al * x) + expEval x als ces
  | _, _ => 0

noncomputable def fnVal (c0 c1 : ℝ) (w cc cs al ce : List ℝ) (x : ℝ) : ℝ :=
  c0 + c1 * x + trigEval x w cc cs + expEval x al ce

noncomputable def trigD1 (x : ℝ) : List ℝ → List ℝ → List ℝ → ℝ
  | w :: ws, c :: cs, s :: ss =>
      w * (s * Real.cos (w * x) - c * Real.sin (w * x)) + trigD1 x ws cs ss
  | _, _, _ => 0

noncomputable def trigD2 (x : ℝ) : List ℝ → List ℝ → List ℝ → ℝ
  | w :: ws, c :: cs, s :: ss =>
      -(w ^ 2 * (c * Real.cos (w * x) + s * Real.sin (w * x))) + trigD2 x ws cs ss
  | _, _, _ => 0

noncomputable def trigD3 (x : ℝ) : List ℝ → List ℝ → List ℝ → ℝ
  | w :: ws, c :: cs, s :: ss =>
      -(w ^ 3 * (s * Real.cos (w * x) - c * Real.sin (w * x))) + trigD3 x ws cs ss
  | _, _, _ => 0

noncomputable def trigD4 (x : ℝ) : List ℝ → List ℝ → List ℝ → ℝ
  | w :: ws, c :: cs, s :: ss =>
      w ^ 4 * (c * Real.cos (w * x) + s * Real.sin (w * x)) + trigD4 x ws cs ss
  | _, _, _ => 0

noncomputable def expD1 (x : ℝ) : List ℝ → List ℝ → ℝ
  | al :: als, ce :: ces => al * (ce * Real.exp (al * x)) + expD1 x als ces
  | _, _ => 0

noncomputable def expD2 (x : ℝ) : List ℝ → List ℝ → ℝ
  | al :: als, ce :: ces => al ^ 2 * (ce * Real.exp (al * x)) + expD2 x als ces
  | _, _ => 0

noncomputable def expD3 (x : ℝ) : List ℝ → List ℝ → ℝ
  | al :: als, ce :: ces => al ^ 3 * (ce * Real.exp (al * x)) + expD3 x als ces
  | _, _ => 0

noncomputable def expD4 (x : ℝ) : List ℝ → List ℝ → ℝ
  | al :: als, ce :: ces => al ^ 4 * (ce * Real.exp (al * x)) + expD4 x als ces
  | _, _ => 0

noncomputable def fnD1 (c1 : ℝ) (w cc cs al ce : List ℝ) (x : ℝ) : ℝ :=
  c1 + trigD1 x w cc cs + expD1 x al ce

noncomputable def fnD2 (w cc cs al ce : List ℝ) (x : ℝ) : ℝ :=
  trigD2 x w cc cs + expD2 x al ce

noncomputable def fnD3 (w cc cs al ce : List ℝ) (x : ℝ) : ℝ :=
  trigD3 x w cc cs + expD3 x al ce

noncomputable def fnD4 (w cc cs al ce : List ℝ) (x : ℝ) : ℝ :=
  trigD4 x w cc cs + expD4 x al ce

lemma trig_hasDerivAt (w cc cs : List ℝ) (x : ℝ) :
    HasDerivAt (trigEval · w cc cs) (trigD1 x w cc cs) x ∧
    HasDerivAt (trigD1 · w cc cs) (trigD2 x w cc cs) x ∧
    HasDerivAt (trigD2 · w cc cs) (trigD3 x w cc cs) x ∧
    HasDerivAt (trigD3 · w cc cs) (trigD4 x w cc cs) x := by
  induction w generalizing cc cs with
  | nil => simp [trigEval, trigD1, trigD2, trigD3, trigD4, hasDerivAt_const]
  | cons w0 ws ih =>
    cases cc with
    | nil => simp [trigEval, trigD1, trigD2, trigD3, trigD4, hasDerivAt_const]
    | cons c0 cs' =>
      cases cs with
      | nil => simp [trigEval, trigD1, trigD2, trigD3, trigD4, hasDerivAt_const]
      | cons s0 ss' =>
        rcases ih cs' ss' with ⟨ih0, ih1, ih2, ih3⟩
        have hw : HasDerivAt (fun t => w0 * t) w0 x := by
          simpa using (hasDerivAt_id x).const_mul w0
        have hc := hw.cos
        have hs := hw.sin
        have hd0 : HasDerivAt (fun t => c0 * Real.cos (w0 * t) + s0 * Real.sin (w0 * t))
            (w0 * (s0 * Real.cos (w0 * x) - c0 * Real.sin (w0 * x))) x :=
          ((hc.const_mul c0).add (hs.const_mul s0)).congr_deriv (by ring)
        have hd1 : HasDerivAt (fun t => w0 * (s0 * Real.cos (w0 * t) - c0 * Real.sin (w0 * t)))
            (-(w0 ^ 2 * (c0 * Real.cos (w0 * x) + s0 * Real.sin (w0 * x)))) x :=
          (((hc.const_mul s0).fun_sub (hs.const_mul c0)).const_mul w0).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun t => -(w0 ^ 2 * (c0 * Real.cos (w0 * t) + s0 * Real.sin (w0 * t))))
            (-(w0 ^ 3 * (s0 * Real.cos (w0 * x) - c0 * Real.sin (w0 * x)))) x :=
          (hd0.const_mul (w0 ^ 2)).neg.congr_deriv (by ring)
        have hd3 : HasDerivAt (fun t => -(w0 ^ 3 * (s0 * Real.cos (w0 * t) - c0 * Real.sin (w0 * t))))
            (w0 ^ 4 * (c0 * Real.cos (w0 * x) + s0 * Real.sin (w0 * x))) x :=
          ((((hc.const_mul s0).fun_sub (hs.const_mul c0)).const_mul (w0 ^ 3)).neg).congr_deriv (by ring)
        refine ⟨hd0.add ih0, hd1.add ih1, hd2.add ih2, hd3.add ih3⟩

lemma exp_hasDerivAt (al ce : List ℝ) (x : ℝ) :
    HasDerivAt (expEval · al ce) (expD1 x al ce) x ∧
    HasDerivAt (expD1 · al ce) (expD2 x al ce) x ∧
    HasDerivAt (expD2 · al ce) (expD3 x al ce) x ∧
    HasDerivAt (expD3 · al ce) (expD4 x al ce) x := by
  induction al generalizing ce with
  | nil => simp [expEval, expD1, expD2, expD3, expD4, hasDerivAt_const]
  | cons a0 als ih =>
    cases ce with
    | nil => simp [expEval, expD1, expD2, expD3, expD4, hasDerivAt_const]
    | cons e0 ces =>
      rcases ih ces with ⟨ih0, ih1, ih2, ih3⟩
      have ha : HasDerivAt (fun t => a0 * t) a0 x := by
        simpa using (hasDerivAt_id x).const_mul a0
      have he := ha.exp
      have hd0 : HasDerivAt (fun t => e0 * Real.exp (a0 * t)) (a0 * (e0 * Real.exp (a0 * x))) x :=
        (he.const_mul e0).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun t => a0 * (e0 * Real.exp (a0 * t)))
          (a0 ^ 2 * (e0 * Real.exp (a0 * x))) x :=
        (hd0.const_mul a0).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t => a0 ^ 2 * (e0 * Real.exp (a0 * t)))
          (a0 ^ 3 * (e0 * Real.exp (a0 * x))) x :=
        (hd0.const_mul (a0 ^ 2)).congr_deriv (by ring)
      have hd3 : HasDerivAt (fun t => a0 ^ 3 * (e0 * Real.exp (a0 * t)))
          (a0 ^ 4 * (e0 * Real.exp (a0 * x))) x :=
        (hd0.const_mul (a0 ^ 3)).congr_deriv (by ring)
      refine ⟨hd0.add ih0, hd1.add ih1, hd2.add ih2, hd3.add ih3⟩

lemma fn_hasDerivAt (c0 c1 : ℝ) (w cc cs al ce : List ℝ) (x : ℝ) :
    HasDerivAt (fnVal c0 c1 w cc cs al ce) (fnD1 c1 w cc cs al ce x) x ∧
    HasDerivAt (fnD1 c1 w cc cs al ce) (fnD2 w cc cs al ce x) x ∧
    HasDerivAt (fnD2 w cc cs al ce) (fnD3 w cc cs al ce x) x ∧
    HasDerivAt (fnD3 w cc cs al ce) (fnD4 w cc cs al ce x) x := by
  rcases trig_hasDerivAt w cc cs x with ⟨ht0, ht1, ht2, ht3⟩
  rcases exp_hasDerivAt al ce x with ⟨he0, he1, he2, he3⟩
  have hlin : HasDerivAt (fun t => c0 + c1 * t) c1 x :=
    (((hasDerivAt_id x).const_mul c1).const_add c0).congr_deriv (by ring)
  refine ⟨((hlin.add ht0).add he0).congr_deriv (by simp [fnD1]),
    ((ht1.const_add c1).add he1).congr_deriv (by simp [fnD2]),
    ht2.add he2, ht3.add he3⟩

noncomputable def cubicTaylor (c0 c1 : ℝ) (w cc cs al ce : List ℝ) (m x : ℝ) : ℝ :=
  fnVal c0 c1 w cc cs al ce m +
  fnD1 c1 w cc cs al ce m * (x - m) +
  fnD2 w cc cs al ce m / 2 * (x - m) ^ 2 +
  fnD3 w cc cs al ce m / 6 * (x - m) ^ 3

/-- 4th-order Taylor remainder bound via Cauchy's Mean Value Theorem. -/
lemma cubic_taylor_remainder (c0 c1 : ℝ) (w cc cs al ce : List ℝ)
    {a b m x D4 : ℝ} (hm : m ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hD4 : ∀ t ∈ Set.Icc a b, |fnD4 w cc cs al ce t| ≤ D4) :
    |fnVal c0 c1 w cc cs al ce x - cubicTaylor c0 c1 w cc cs al ce m x| ≤
      D4 * |x - m| ^ 4 / 24 := by
  rcases eq_or_ne x m with rfl | hxm
  · simp [cubicTaylor]
  let F := fnVal c0 c1 w cc cs al ce
  let F1 := fnD1 c1 w cc cs al ce
  let F2 := fnD2 w cc cs al ce
  let F3 := fnD3 w cc cs al ce
  let F4 := fnD4 w cc cs al ce
  let G : ℝ → ℝ := fun t =>
    F x - (F t + F1 t * (x - t) + F2 t / 2 * (x - t) ^ 2 + F3 t / 6 * (x - t) ^ 3)
  let P : ℝ → ℝ := fun t => (x - t) ^ 4
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (-(F4 t / 6 * (x - t) ^ 3)) t := by
    intro t
    rcases fn_hasDerivAt c0 c1 w cc cs al ce t with ⟨hd0, hd1, hd2, hd3⟩
    have hxm1 : HasDerivAt (fun s => x - s) (-1) t :=
      (hasDerivAt_id t).const_sub x
    have hxm2 : HasDerivAt (fun s => (x - s) ^ 2) (2 * (x - t) * (-1)) t :=
      (hxm1.fun_pow 2).congr_deriv (by ring)
    have hxm3 : HasDerivAt (fun s => (x - s) ^ 3) (3 * (x - t) ^ 2 * (-1)) t :=
      (hxm1.fun_pow 3).congr_deriv (by ring)
    have hd_all := (hasDerivAt_const t (F x)).sub
      ((((hd0.add (hd1.mul hxm1)).add ((hd2.div_const 2).mul hxm2)).add
        ((hd3.div_const 6).mul hxm3)))
    refine hd_all.congr_deriv ?_
    ring
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (-4 * (x - t) ^ 3) t := by
    intro t
    exact (((hasDerivAt_id t).const_sub x).fun_pow 4).congr_deriv (by simp only [id_eq]; ring)
  have hGm : G m = F x - cubicTaylor c0 c1 w cc cs al ce m x := by
    simp [G, cubicTaylor, F, F1, F2, F3]
  have hGx : G x = 0 := by simp [G]
  have hPx : P x = 0 := by simp [P]
  have hmid : ∃ c ∈ Set.Icc a b, G m = (F4 c / 24) * (x - m) ^ 4 := by
    rcases lt_or_gt_of_ne hxm with hlt | hgt
    · -- `x < m`
      have hsubIcc : Set.Icc x m ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc hx.1 hm.2
      rcases exists_ratio_hasDerivAt_eq_ratio_slope G _ hlt
        (fun t _ => (hG_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => hG_deriv t)
        P _ (fun t _ => (hP_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => hP_deriv t) with ⟨c, hc, hratio⟩
      have hxc : x - c ≠ 0 := sub_ne_zero.mpr hc.1.ne
      have hcm_eq : (x - m) ^ 4 * -(F4 c / 6 * (x - c) ^ 3) = G m * (-4 * (x - c) ^ 3) := by
        simpa [hPx, hGx, P] using hratio
      have hG_val : G m = F4 c / 24 * (x - m) ^ 4 := by
        have hc3 : (x - c) ^ 3 ≠ 0 := pow_ne_zero 3 hxc
        calc
          G m = (G m * (-4 * (x - c) ^ 3)) / (-4 * (x - c) ^ 3) := by
            field_simp [hc3]
          _ = ((x - m) ^ 4 * -(F4 c / 6 * (x - c) ^ 3)) / (-4 * (x - c) ^ 3) := by
            rw [← hcm_eq]
          _ = F4 c / 24 * (x - m) ^ 4 := by field_simp [hc3]; ring
      exact ⟨c, hsubIcc (Set.Ioo_subset_Icc_self hc), hG_val⟩
    · -- `m < x`
      have hsubIcc : Set.Icc m x ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc hm.1 hx.2
      rcases exists_ratio_hasDerivAt_eq_ratio_slope G _ hgt
        (fun t _ => (hG_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => hG_deriv t)
        P _ (fun t _ => (hP_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => hP_deriv t) with ⟨c, hc, hratio⟩
      have hxc : x - c ≠ 0 := sub_ne_zero.mpr hc.2.ne'
      have hcm_eq : -((x - m) ^ 4) * -(F4 c / 6 * (x - c) ^ 3) = -(G m) * (-4 * (x - c) ^ 3) := by
        simpa [hPx, hGx, P] using hratio
      have hG_val : G m = F4 c / 24 * (x - m) ^ 4 := by
        have hc3 : (x - c) ^ 3 ≠ 0 := pow_ne_zero 3 hxc
        calc
          G m = (-(G m) * (-4 * (x - c) ^ 3)) / (4 * (x - c) ^ 3) := by
            field_simp [hc3]
          _ = (-((x - m) ^ 4) * -(F4 c / 6 * (x - c) ^ 3)) / (4 * (x - c) ^ 3) := by
            rw [← hcm_eq]
          _ = F4 c / 24 * (x - m) ^ 4 := by field_simp [hc3]; ring
      exact ⟨c, hsubIcc (Set.Ioo_subset_Icc_self hc), hG_val⟩
  rcases hmid with ⟨c, hc_mem, hc_eq⟩
  rw [← hGm, hc_eq, abs_mul, abs_div, abs_pow]
  have h24 : |(24 : ℝ)| = 24 := by norm_num
  rw [h24]
  calc
    |F4 c| / 24 * |x - m| ^ 4 ≤ D4 / 24 * |x - m| ^ 4 := by
      gcongr; exact hD4 c hc_mem
    _ = D4 * |x - m| ^ 4 / 24 := by ring

end SmoothFunctions

section Checker

structure TrigNode where
  cs : List IV
  sn : List IV
  ex : List IV

inductive TrigTree where
  | empty
  | branch (v : Option TrigNode) (l r : TrigTree)

inductive Tree1D where
  | leaf (splitBp : Bool)
  | node (l r : Tree1D)

def listGetD {α : Type} (dflt : α) : List α → Nat → α
  | a :: _, 0 => a
  | _ :: as, n + 1 => listGetD dflt as n
  | [], _ => dflt

def checkQuadCubic (f0 f1 f2 f3 : IV) (mNum : Int) (mDen : Nat)
    (x0Num : Int) (x0Den : Nat) (x1Num : Int) (x1Den : Nat)
    (remHi stepLo floorS : Int) : Bool :=
  let mcNum := x0Num * (x1Den : Int) + x1Num * (x0Den : Int)
  let mcDen := 2 * x0Den * x1Den
  let rcNum := x1Num * (x0Den : Int) - x0Num * (x1Den : Int)
  let rcDen := 2 * x0Den * x1Den
  let dxNum := mcNum * (mDen : Int) - mNum * (mcDen : Int)
  let dxDen := mcDen * mDen
  let (g0, g1, g2) :=
    if dxNum == 0 then (f0, f1, f2)
    else
      let dxIV := ivRat dxNum dxDen
      let dx2IV := ivMul dxIV dxIV
      let dx3IV := ivMul dx2IV dxIV
      let g0 := ivAdd f0 (ivAdd (ivMul f1 dxIV)
        (ivAdd (ivScaleRat 1 2 (ivMul f2 dx2IV)) (ivScaleRat 1 6 (ivMul f3 dx3IV))))
      let g1 := ivAdd f1 (ivAdd (ivMul f2 dxIV) (ivScaleRat 1 2 (ivMul f3 dx2IV)))
      let g2 := ivAdd f2 (ivMul f3 dxIV)
      (g0, g1, g2)
  let rcIV := ivRat rcNum rcDen
  let rc2IV := ivMul rcIV rcIV
  let rc3IV := ivMul rc2IV rcIV
  let a0 := g0
  let a1 := ivMul g1 rcIV
  let a2 := ivScaleRat 1 2 (ivMul g2 rc2IV)
  let a3 := ivScaleRat 1 6 (ivMul f3 rc3IV)
  let a3Abs := ivAbsHi a3
  let tgt := floorS + remHi - stepLo + a3Abs
  let A1 := ivAbsHi a1
  if a0.1 + min 0 a2.1 - A1 ≥ tgt then true
  else if a2.1 > 0 && a0.1 ≥ tgt && 4 * a2.1 * (a0.1 - tgt) ≥ A1 * A1 then true
  else false

def evalTrigWalk : List IV → List IV → List IV → List IV → List IV → Nat →
    List (Nat × IV × IV) → IV → IV → IV → IV → IV × IV × IV × IV
  | _, _, _, _, _, _, [], f0, f1, f2, f3 => (f0, f1, f2, f3)
  | c :: cs, s :: ss, w :: ws, w2 :: w2s, w3 :: w3s, idx, (ki, cci, csi) :: rest, f0, f1, f2, f3 =>
    if idx == ki then
      let ct := ivAdd (ivMul cci c) (ivMul csi s)
      let st := ivSub (ivMul csi c) (ivMul cci s)
      evalTrigWalk cs ss ws w2s w3s (idx + 1) rest
        (ivAdd f0 ct) (ivAdd f1 (ivMul w st)) (ivSub f2 (ivMul w2 ct)) (ivSub f3 (ivMul w3 st))
    else
      evalTrigWalk cs ss ws w2s w3s (idx + 1) ((ki, cci, csi) :: rest) f0 f1 f2 f3
  | _, _, _, _, _, _, _, f0, f1, f2, f3 => (f0, f1, f2, f3)

def evalExpWalk : List IV → List IV → List IV → List IV → List Int → List Int → Nat →
    List (Nat × IV) → IV → IV → IV → IV → Int → IV × IV × IV × IV × Int
  | _, _, _, _, _, _, _, [], f0, f1, f2, f3, expD4 => (f0, f1, f2, f3, expD4)
  | e :: es, a1 :: a1s, a2 :: a2s, a3 :: a3s, a4 :: a4s, sx :: sxs, idx,
      (ai, cei) :: rest, f0, f1, f2, f3, expD4 =>
    if idx == ai then
      let et := ivMul cei e
      let t1 := ceilDiv (ivAbsHi cei * a4) S_INT
      let t2 := ceilDiv (t1 * max 0 e.2) S_INT
      let t3 := ceilDiv (t2 * sx) S_INT
      evalExpWalk es a1s a2s a3s a4s sxs (idx + 1) rest
        (ivAdd f0 et) (ivAdd f1 (ivMul a1 et)) (ivAdd f2 (ivMul a2 et))
        (ivAdd f3 (ivMul a3 et)) (expD4 + t3)
    else
      evalExpWalk es a1s a2s a3s a4s sxs (idx + 1) ((ai, cei) :: rest) f0 f1 f2 f3 expD4
  | _, _, _, _, _, _, _, _, f0, f1, f2, f3, expD4 => (f0, f1, f2, f3, expD4)

def checkSortedCovers (aC bC : Int) : List Int → Bool
  | [] => false
  | p :: rest => p == aC && go p rest
where
  go (prev : Int) : List Int → Bool
    | [] => prev == bC
    | q :: qs => prev < q && go q qs

def insSorted (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insSorted x ys

def allBpsIn (aC bC : Int) (L : Nat) (twoPow : Int)
    (leTerms geTerms : List (Nat × IV)) (bps : List Int) : Bool :=
  leTerms.all (fun (m6, _) =>
    let bpC : Int := (m6 : Int) * (L : Int) * twoPow
    if aC ≤ bpC && bpC ≤ bC then bps.contains bpC else true) &&
  geTerms.all (fun (m6, _) =>
    let bpC : Int := (m6 : Int) * (L : Int) * twoPow
    if aC ≤ bpC && bpC ≤ bC then bps.contains bpC else true)

def splitLeTerms (twoPow a600 m600 b600 bL bR : Int) (remL remR : List (Nat × IV)) :
    List (Nat × IV) → (Int × Int × List (Nat × IV) × List (Nat × IV))
  | [] => (bL, bR, remL, remR)
  | (m6, cf) :: rest =>
    let bpT := (m6 : Int) * twoPow
    let bL' := if bpT ≥ m600 then bL + cf.1 else bL
    let remL' := if a600 ≤ bpT && bpT < m600 then (m6, cf) :: remL else remL
    let bR' := if bpT ≥ b600 then bR + cf.1 else bR
    let remR' := if m600 ≤ bpT && bpT < b600 then (m6, cf) :: remR else remR
    splitLeTerms twoPow a600 m600 b600 bL' bR' remL' remR' rest

def splitGeTerms (twoPow a600 m600 b600 bL bR : Int) (remL remR : List (Nat × IV)) :
    List (Nat × IV) → (Int × Int × List (Nat × IV) × List (Nat × IV))
  | [] => (bL, bR, remL, remR)
  | (m6, cf) :: rest =>
    let bpT := (m6 : Int) * twoPow
    let bL' := if bpT ≤ a600 then bL + cf.1 else bL
    let remL' := if a600 < bpT && bpT ≤ m600 then (m6, cf) :: remL else remL
    let bR' := if bpT ≤ m600 then bR + cf.1 else bR
    let remR' := if m600 < bpT && bpT ≤ b600 then (m6, cf) :: remR else remR
    splitGeTerms twoPow a600 m600 b600 bL' bR' remL' remR' rest

def evalStepAt (L : Nat) (twoPow : Int) (baseLo : Int)
    (leTerms geTerms : List (Nat × IV)) (xC : Int) : Int :=
  let s1 := leTerms.foldl (fun acc (m6, cf) =>
    let bpC : Int := (m6 : Int) * (L : Int) * twoPow
    if xC ≤ bpC then acc + cf.1 else acc) baseLo
  geTerms.foldl (fun acc (m6, cf) =>
    let bpC : Int := (m6 : Int) * (L : Int) * twoPow
    if xC ≥ bpC then acc + cf.1 else acc) s1

def evalStepOpenMid (L : Nat) (twoPow : Int) (baseLo : Int)
    (leTerms geTerms : List (Nat × IV)) (p q : Int) : Int :=
  let s1 := leTerms.foldl (fun acc (m6, cf) =>
    let bpC : Int := (m6 : Int) * (L : Int) * twoPow
    if p + q < 2 * bpC then acc + cf.1 else acc) baseLo
  geTerms.foldl (fun acc (m6, cf) =>
    let bpC : Int := (m6 : Int) * (L : Int) * twoPow
    if p + q > 2 * bpC then acc + cf.1 else acc) s1

def verifyCheckPts (f0 f1 f2 f3 : IV) (mNum : Int) (twoPowNat : Nat)
    (remHi floorS baseLo : Int) (L denC : Nat)
    (leTerms geTerms : List (Nat × IV)) : List Int → Bool
  | [] => true
  | [p] =>
    let dxNum := p * (twoPowNat : Int) - mNum * (denC : Int)
    let dxDen := denC * twoPowNat
    let dxIV := ivRat dxNum dxDen
    let dx2IV := ivMul dxIV dxIV
    let dx3IV := ivMul dx2IV dxIV
    let valP := ivAdd f0 (ivAdd (ivMul f1 dxIV)
      (ivAdd (ivScaleRat 1 2 (ivMul f2 dx2IV)) (ivScaleRat 1 6 (ivMul f3 dx3IV))))
    valP.1 - remHi + evalStepAt L (twoPowNat : Int) baseLo leTerms geTerms p ≥ floorS
  | p :: q :: rest =>
    let dxNum := p * (twoPowNat : Int) - mNum * (denC : Int)
    let dxDen := denC * twoPowNat
    let dxIV := ivRat dxNum dxDen
    let dx2IV := ivMul dxIV dxIV
    let dx3IV := ivMul dx2IV dxIV
    let valP := ivAdd f0 (ivAdd (ivMul f1 dxIV)
      (ivAdd (ivScaleRat 1 2 (ivMul f2 dx2IV)) (ivScaleRat 1 6 (ivMul f3 dx3IV))))
    let okP := valP.1 - remHi + evalStepAt L (twoPowNat : Int) baseLo leTerms geTerms p ≥ floorS
    let stMid := evalStepOpenMid L (twoPowNat : Int) baseLo leTerms geTerms p q
    okP && checkQuadCubic f0 f1 f2 f3 mNum twoPowNat p denC q denC remHi stMid floorS &&
      verifyCheckPts f0 f1 f2 f3 mNum twoPowNat remHi floorS baseLo L denC leTerms geTerms (q :: rest)

def verifyTree1D
    (wIV w2IV w3IV alIV al2IV al3IV : List IV)
    (al4Hi : List Int)
    (stepExpAbs : List (List Int))
    (c0 c1 : IV) (nzCos : List (Nat × IV × IV)) (nzExp : List (Nat × IV))
    (trigD4 : Int) (L : Nat) (floorS : Int)
    (leTerms geTerms : List (Nat × IV)) : Tree1D → TrigTree → Nat → Nat → Int → Bool
  | Tree1D.node l r, TrigTree.branch _ tl tr, d, k, baseLo =>
    let twoPow : Int := (Nat.pow 2 (d + 1) : Nat)
    let a600 : Int := 2 * (k : Int) * 600
    let m600 : Int := (2 * (k : Int) + 1) * 600
    let b600 : Int := (2 * (k : Int) + 2) * 600
    let (bL1, bR1, leL, leR) := splitLeTerms twoPow a600 m600 b600 baseLo baseLo [] [] leTerms
    let (bL2, bR2, geL, geR) := splitGeTerms twoPow a600 m600 b600 bL1 bR1 [] [] geTerms
    verifyTree1D wIV w2IV w3IV alIV al2IV al3IV al4Hi stepExpAbs
      c0 c1 nzCos nzExp trigD4 L floorS leL geL l tl (d + 1) (2 * k) bL2 &&
    verifyTree1D wIV w2IV w3IV alIV al2IV al3IV al4Hi stepExpAbs
      c0 c1 nzCos nzExp trigD4 L floorS leR geR r tr (d + 1) (2 * k + 1) bR2
  | Tree1D.leaf false, TrigTree.branch (some tn) _ _, d, k, baseLo =>
    let twoPowNat := Nat.pow 2 (d + 1)
    let mNum : Int := (2 * (k : Int) + 1) * (L : Int)
    let aNum : Int := 2 * (k : Int) * (L : Int)
    let bNum : Int := (2 * (k : Int) + 2) * (L : Int)
    let mIV := ivRat mNum twoPowNat
    let stEx := listGetD [] stepExpAbs d
    let (f0a, f1a, f2a, f3a) :=
      evalTrigWalk tn.cs tn.sn wIV w2IV w3IV 0 nzCos (ivAdd c0 (ivMul c1 mIV)) c1 zIV zIV
    let (f0, f1, f2, f3, expD4) :=
      evalExpWalk tn.ex alIV al2IV al3IV al4Hi stEx 0 nzExp f0a f1a f2a f3a 0
    let rPow := Nat.pow twoPowNat 4 * 24
    let lPow : Int := (Nat.pow L 4 : Nat)
    let d4 := trigD4 + expD4
    let remHi := ceilDiv (lPow * d4) (rPow : Int)
    let remMin := leTerms.foldl (fun acc (_, cf) => acc + min 0 cf.1) 0 +
                  geTerms.foldl (fun acc (_, cf) => acc + min 0 cf.1) 0
    checkQuadCubic f0 f1 f2 f3 mNum twoPowNat aNum twoPowNat bNum twoPowNat
      remHi (baseLo + remMin) floorS
  | Tree1D.leaf true, TrigTree.branch (some tn) _ _, d, k, baseLo =>
    let twoPowNat := Nat.pow 2 (d + 1)
    let twoPow : Int := (twoPowNat : Int)
    let mNum : Int := (2 * (k : Int) + 1) * (L : Int)
    let aNum : Int := 2 * (k : Int) * (L : Int)
    let bNum : Int := (2 * (k : Int) + 2) * (L : Int)
    let mIV := ivRat mNum twoPowNat
    let stEx := listGetD [] stepExpAbs d
    let (f0a, f1a, f2a, f3a) :=
      evalTrigWalk tn.cs tn.sn wIV w2IV w3IV 0 nzCos (ivAdd c0 (ivMul c1 mIV)) c1 zIV zIV
    let (f0, f1, f2, f3, expD4) :=
      evalExpWalk tn.ex alIV al2IV al3IV al4Hi stEx 0 nzExp f0a f1a f2a f3a 0
    let rPow := Nat.pow twoPowNat 4 * 24
    let lPow : Int := (Nat.pow L 4 : Nat)
    let d4 := trigD4 + expD4
    let remHi := ceilDiv (lPow * d4) (rPow : Int)
    let denC := 600 * twoPowNat
    let aC := aNum * 600
    let bC := bNum * 600
    let rawBps : List Int := aC :: bC ::
      (leTerms.map (fun (t : Nat × IV) => (t.1 : Int) * (L : Int) * twoPow)) ++
      (geTerms.map (fun (t : Nat × IV) => (t.1 : Int) * (L : Int) * twoPow))
    let bps := rawBps.foldl (fun acc x => if aC ≤ x && x ≤ bC then insSorted x acc else acc) []
    checkSortedCovers aC bC bps && allBpsIn aC bC L twoPow leTerms geTerms bps &&
      verifyCheckPts f0 f1 f2 f3 mNum twoPowNat remHi floorS baseLo L denC leTerms geTerms bps
  | _, _, _, _, _ => false

end Checker

section Soundness

lemma checkQuadCubic_sound {f0 f1 f2 f3 : IV} {mNum : Int} {mDen : Nat}
    {x0Num : Int} {x0Den : Nat} {x1Num : Int} {x1Den : Nat}
    {remHi stepLo floorS : Int}
    {f0R f1R f2R f3R : ℝ}
    (hf0 : f0.Mem f0R) (hf1 : f1.Mem f1R) (hf2 : f2.Mem f2R) (hf3 : f3.Mem f3R)
    (hmD : 0 < mDen) (hx0D : 0 < x0Den) (hx1D : 0 < x1Den)
    (hchk : checkQuadCubic f0 f1 f2 f3 mNum mDen x0Num x0Den x1Num x1Den remHi stepLo floorS = true)
    {x : ℝ}
    (hx0 : (x0Num : ℝ) / (x0Den : ℝ) ≤ x) (hx1 : x ≤ (x1Num : ℝ) / (x1Den : ℝ)) :
    (floorS : ℝ) + (remHi : ℝ) - (stepLo : ℝ) ≤
      (f0R + f1R * (x - (mNum : ℝ) / mDen) +
       f2R / 2 * (x - (mNum : ℝ) / mDen) ^ 2 +
       f3R / 6 * (x - (mNum : ℝ) / mDen) ^ 3) * (S_INT : ℝ) := by
  let m : ℝ := (mNum : ℝ) / mDen
  let x0 : ℝ := (x0Num : ℝ) / x0Den
  let x1 : ℝ := (x1Num : ℝ) / x1Den
  let mcNum : Int := x0Num * (x1Den : Int) + x1Num * (x0Den : Int)
  let mcDen : Nat := 2 * x0Den * x1Den
  let rcNum : Int := x1Num * (x0Den : Int) - x0Num * (x1Den : Int)
  let rcDen : Nat := 2 * x0Den * x1Den
  let dxNum : Int := mcNum * (mDen : Int) - mNum * (mcDen : Int)
  let dxDen : Nat := mcDen * mDen
  have hmcD : 0 < mcDen := by positivity
  have hdxD : 0 < dxDen := by positivity
  let mc : ℝ := (x0 + x1) / 2
  let rc : ℝ := (x1 - x0) / 2
  let dx : ℝ := mc - m
  have hx0_ne : (x0Den : ℝ) ≠ 0 := by exact_mod_cast hx0D.ne'
  have hx1_ne : (x1Den : ℝ) ≠ 0 := by exact_mod_cast hx1D.ne'
  have hm_ne : (mDen : ℝ) ≠ 0 := by exact_mod_cast hmD.ne'
  have hmc_eq : mc = (mcNum : ℝ) / mcDen := by
    simp only [mc, x0, x1, mcNum, mcDen]
    push_cast; field_simp
  have hrc_eq : rc = (rcNum : ℝ) / rcDen := by
    simp only [rc, x0, x1, rcNum, rcDen]
    push_cast; field_simp
  have hdx_eq : dx = (dxNum : ℝ) / dxDen := by
    simp only [dx, hmc_eq, m, dxNum, dxDen]
    push_cast; field_simp [hm_ne, hx0_ne, hx1_ne]
  have hrc_nn : 0 ≤ rc := by simp only [rc]; linarith
  let g0R : ℝ := f0R + f1R * dx + (f2R * dx ^ 2) / 2 + (f3R * dx ^ 3) / 6
  let g1R : ℝ := f1R + f2R * dx + (f3R * dx ^ 2) / 2
  let g2R : ℝ := f2R + f3R * dx
  -- Extract `(g0, g1, g2)` from `checkQuadCubic`
  dsimp only [checkQuadCubic] at hchk
  let gTriple : IV × IV × IV := if dxNum == 0 then (f0, f1, f2) else
    let dxIV := ivRat dxNum dxDen
    let dx2IV := ivMul dxIV dxIV
    let dx3IV := ivMul dx2IV dxIV
    (ivAdd f0 (ivAdd (ivMul f1 dxIV)
      (ivAdd (ivScaleRat 1 2 (ivMul f2 dx2IV)) (ivScaleRat 1 6 (ivMul f3 dx3IV)))),
     ivAdd f1 (ivAdd (ivMul f2 dxIV) (ivScaleRat 1 2 (ivMul f3 dx2IV))),
     ivAdd f2 (ivMul f3 dxIV))
  have hg_mem : gTriple.1.Mem g0R ∧ gTriple.2.1.Mem g1R ∧ gTriple.2.2.Mem g2R := by
    by_cases h0 : dxNum = 0
    · have hdx0 : dx = 0 := by rw [hdx_eq, h0]; simp
      simp only [gTriple, h0, beq_self_eq_true, ↓reduceIte, g0R, g1R, g2R, hdx0, mul_zero,
        zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, add_zero]
      exact ⟨hf0, hf1, hf2⟩
    · have hbeq : (dxNum == 0) = false := beq_false_of_ne h0
      simp only [gTriple, hbeq, Bool.false_eq_true, ↓reduceIte]
      have hdxm : (ivRat dxNum dxDen).Mem dx := hdx_eq ▸ ivRat_mem hdxD
      have hdx2 : (ivMul (ivRat dxNum dxDen) (ivRat dxNum dxDen)).Mem (dx ^ 2) := by
        simpa [sq] using ivMul_mem hdxm hdxm
      have hdx3 : (ivMul (ivMul (ivRat dxNum dxDen) (ivRat dxNum dxDen)) (ivRat dxNum dxDen)).Mem (dx ^ 3) := by
        simpa [pow_succ] using ivMul_mem hdx2 hdxm
      refine ⟨?_, ?_, ?_⟩
      · have m1 := ivMul_mem hf1 hdxm
        have m2 := ivScaleRat_mem 1 (by norm_num : 0 < 2) (ivMul_mem hf2 hdx2)
        have m3 := ivScaleRat_mem 1 (by norm_num : 0 < 6) (ivMul_mem hf3 hdx3)
        have hg0_eq : g0R = f0R + (f1R * dx + ((1 : Int) / (2 : Nat) * (f2R * dx ^ 2) +
            (1 : Int) / (6 : Nat) * (f3R * dx ^ 3))) := by
          dsimp only [g0R]; norm_num; ring
        rw [hg0_eq]
        exact ivAdd_mem hf0 (ivAdd_mem m1 (ivAdd_mem m2 m3))
      · have m2 := ivMul_mem hf2 hdxm
        have m3 := ivScaleRat_mem 1 (by norm_num : 0 < 2) (ivMul_mem hf3 hdx2)
        have hg1_eq : g1R = f1R + (f2R * dx + (1 : Int) / (2 : Nat) * (f3R * dx ^ 2)) := by
          dsimp only [g1R]; norm_num; ring
        rw [hg1_eq]
        exact ivAdd_mem hf1 (ivAdd_mem m2 m3)
      · exact ivAdd_mem hf2 (ivMul_mem hf3 hdxm)
  -- Express `checkQuadCubic` outputs around `mc` with radius `rc`:
  let g := if dxNum == 0 then (f0, f1, f2) else
    let dxIV := ivRat dxNum dxDen
    let dx2IV := ivMul dxIV dxIV
    let dx3IV := ivMul dx2IV dxIV
    (ivAdd f0 (ivAdd (ivMul f1 dxIV)
      (ivAdd (ivScaleRat 1 2 (ivMul f2 dx2IV)) (ivScaleRat 1 6 (ivMul f3 dx3IV)))),
     ivAdd f1 (ivAdd (ivMul f2 dxIV) (ivScaleRat 1 2 (ivMul f3 dx2IV))),
     ivAdd f2 (ivMul f3 dxIV))
  have hg0 : g.1.Mem g0R := hg_mem.1
  have hg1 : g.2.1.Mem g1R := hg_mem.2.1
  have hg2 : g.2.2.Mem g2R := hg_mem.2.2
  let rcIV := ivRat rcNum rcDen
  let rc2IV := ivMul rcIV rcIV
  let rc3IV := ivMul rc2IV rcIV
  have hrcm : rcIV.Mem rc := hrc_eq ▸ ivRat_mem hmcD
  have hrc2m : rc2IV.Mem (rc ^ 2) := by simpa [sq] using ivMul_mem hrcm hrcm
  have hrc3m : rc3IV.Mem (rc ^ 3) := by simpa [pow_succ] using ivMul_mem hrc2m hrcm
  let a0 := g.1
  let a1 := ivMul g.2.1 rcIV
  let a2 := ivScaleRat 1 2 (ivMul g.2.2 rc2IV)
  let a3 := ivScaleRat 1 6 (ivMul f3 rc3IV)
  let a0R : ℝ := g0R
  let a1R : ℝ := g1R * rc
  let a2R : ℝ := (1 / 2 : ℝ) * (g2R * rc ^ 2)
  let a3R : ℝ := (1 / 6 : ℝ) * (f3R * rc ^ 3)
  have ha0 : a0.Mem a0R := hg0
  have ha1 : a1.Mem a1R := ivMul_mem hg1 hrcm
  have ha2 : a2.Mem a2R := ivScaleRat_mem 1 (by norm_num) (ivMul_mem hg2 hrc2m)
  have ha3 : a3.Mem a3R := ivScaleRat_mem 1 (by norm_num) (ivMul_mem hf3 hrc3m)
  have hS := S_pos_real
  -- Express `T3(m, x)` in terms of `(a0R, a1R, a2R, a3R)` and `θ ∈ [-1, 1]`:
  have hpoly_theta : ∃ θ : ℝ, |θ| ≤ 1 ∧
      f0R + f1R * (x - m) + f2R / 2 * (x - m) ^ 2 + f3R / 6 * (x - m) ^ 3 =
      a0R + a1R * θ + a2R * θ ^ 2 + a3R * θ ^ 3 := by
    by_cases hrc0 : rc = 0
    · have hmcx : x = mc := by
        simp only [rc, mc] at hrc0 ⊢
        linarith
      refine ⟨0, by norm_num, ?_⟩
      simp only [a0R, g0R, a1R, a2R, a3R, mul_zero, add_zero]
      have hxm_dx : x - m = dx := by simp only [dx, hmcx]
      rw [hxm_dx]; ring
    · have hrc_pos : 0 < rc := lt_of_le_of_ne hrc_nn (Ne.symm hrc0)
      let θ := (x - mc) / rc
      have hθ : |θ| ≤ 1 := by
        rw [abs_div, abs_of_pos hrc_pos, div_le_one hrc_pos, abs_le]
        simp only [mc, rc]
        constructor <;> linarith
      have hx_eq : x - m = dx + rc * θ := by
        simp only [dx, θ]
        field_simp [hrc0]; ring
      refine ⟨θ, hθ, ?_⟩
      rw [hx_eq]
      simp only [a0R, a1R, a2R, a3R, g0R, g1R, g2R]
      ring
  rcases hpoly_theta with ⟨θ, hθ, hpoly_eq⟩
  rw [hpoly_eq]
  have ha3_bd : -(ivAbsHi a3 : ℝ) ≤ a3R * θ ^ 3 * (S_INT : ℝ) := by
    have h1 : |a3R| * (S_INT : ℝ) ≤ (ivAbsHi a3 : ℝ) := ivAbsHi_mem ha3
    have hθ3 : |θ ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hθ
    have h2 : |a3R * θ ^ 3 * (S_INT : ℝ)| ≤ (ivAbsHi a3 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos hS]
      calc
        |a3R| * |θ ^ 3| * (S_INT : ℝ) = (|a3R| * (S_INT : ℝ)) * |θ ^ 3| := by ring
        _ ≤ (ivAbsHi a3 : ℝ) * 1 := mul_le_mul h1 hθ3 (abs_nonneg _) (by exact_mod_cast ivAbsHi_nonneg a3)
        _ = (ivAbsHi a3 : ℝ) := mul_one _
    have h2' := (abs_le.mp h2).1
    linarith
  have hA1_bd : -(ivAbsHi a1 : ℝ) * |θ| ≤ a1R * θ * (S_INT : ℝ) := by
    have h1 : |a1R| * (S_INT : ℝ) ≤ (ivAbsHi a1 : ℝ) := ivAbsHi_mem ha1
    have h2 : |a1R * θ * (S_INT : ℝ)| ≤ (ivAbsHi a1 : ℝ) * |θ| := by
      rw [abs_mul, abs_mul, abs_of_pos hS]
      calc
        |a1R| * |θ| * (S_INT : ℝ) = (|a1R| * (S_INT : ℝ)) * |θ| := by ring
        _ ≤ (ivAbsHi a1 : ℝ) * |θ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have h2' := (abs_le.mp h2).1
    linarith
  have hA1_bd1 : -(ivAbsHi a1 : ℝ) ≤ a1R * θ * (S_INT : ℝ) := by
    have hnn : 0 ≤ (ivAbsHi a1 : ℝ) := by exact_mod_cast ivAbsHi_nonneg a1
    nlinarith
  have ha0_lo : (a0.1 : ℝ) ≤ a0R * (S_INT : ℝ) := ha0.1
  have ha2_lo : (a2.1 : ℝ) ≤ a2R * (S_INT : ℝ) := ha2.1
  have hθ2_le : θ ^ 2 ≤ 1 := by
    have : |θ| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hθ 2
    simpa [sq_abs] using this
  let tgt : Int := floorS + remHi - stepLo + ivAbsHi a3
  let A1 : Int := ivAbsHi a1
  have hbranches : (tgt ≤ a0.1 + min 0 a2.1 - A1) ∨
      (0 < a2.1 ∧ tgt ≤ a0.1 ∧ A1 * A1 ≤ 4 * a2.1 * (a0.1 - tgt)) := by
    revert hchk
    change (if a0.1 + min 0 a2.1 - A1 ≥ tgt then true
      else if a2.1 > 0 && a0.1 ≥ tgt && 4 * a2.1 * (a0.1 - tgt) ≥ A1 * A1 then true else false) = true → _
    split_ifs with h1 h2
    · intro _; left; exact_mod_cast h1
    · intro _
      right
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨h2.1.1, h2.1.2, h2.2⟩
    · intro h; contradiction
  have hmin_quad : (tgt : ℝ) ≤ a0R * (S_INT : ℝ) + a1R * θ * (S_INT : ℝ) + a2R * θ ^ 2 * (S_INT : ℝ) := by
    rcases hbranches with hb1 | ⟨ha2pos, ha0tgt, hdisc⟩
    · have hb1R : (tgt : ℝ) ≤ (a0.1 : ℝ) + (min 0 a2.1 : Int) - (A1 : ℝ) := by
        exact_mod_cast hb1
      have ha2_theta : (min 0 a2.1 : Int) ≤ a2R * θ ^ 2 * (S_INT : ℝ) := by
        by_cases hneg : a2.1 ≤ 0
        · have hm : (min 0 a2.1 : Int) = a2.1 := min_eq_right hneg
          rw [hm]
          have ha2_le0 : (a2.1 : ℝ) ≤ 0 := by exact_mod_cast hneg
          nlinarith [sq_nonneg θ]
        · have hpos : 0 ≤ a2.1 := by omega
          have hm : (min 0 a2.1 : Int) = 0 := min_eq_left hpos
          rw [hm, Int.cast_zero]
          have ha2_nn : 0 ≤ a2R * (S_INT : ℝ) := le_trans (by exact_mod_cast hpos) ha2_lo
          have hid : a2R * θ ^ 2 * (S_INT : ℝ) = (a2R * (S_INT : ℝ)) * θ ^ 2 := by ring
          rw [hid]
          exact mul_nonneg ha2_nn (sq_nonneg θ)
      linarith
    · have ha2posR : (0 : ℝ) < (a2.1 : ℝ) := by exact_mod_cast ha2pos
      have ha0tgtR : (tgt : ℝ) ≤ (a0.1 : ℝ) := by exact_mod_cast ha0tgt
      have hdiscR : (A1 : ℝ) ^ 2 ≤ 4 * (a2.1 : ℝ) * ((a0.1 : ℝ) - (tgt : ℝ)) := by
        have : ((A1 * A1 : Int) : ℝ) ≤ ((4 * a2.1 * (a0.1 - tgt) : Int) : ℝ) := by
          exact_mod_cast hdisc
        push_cast at this; linarith
      have ha2t : (a2.1 : ℝ) * θ ^ 2 ≤ a2R * θ ^ 2 * (S_INT : ℝ) := by
        have hid : a2R * θ ^ 2 * (S_INT : ℝ) = (a2R * (S_INT : ℝ)) * θ ^ 2 := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right ha2_lo (sq_nonneg θ)
      have hquad_pos : 0 ≤ 4 * (a2.1 : ℝ) * ((a0.1 : ℝ) - (tgt : ℝ) - (A1 : ℝ) * |θ| + (a2.1 : ℝ) * θ ^ 2) := by
        have hsq : |θ| ^ 2 = θ ^ 2 := sq_abs θ
        have hid : 4 * (a2.1 : ℝ) * ((a0.1 : ℝ) - (tgt : ℝ) - (A1 : ℝ) * |θ| + (a2.1 : ℝ) * θ ^ 2) =
            (2 * (a2.1 : ℝ) * |θ| - (A1 : ℝ)) ^ 2 +
            (4 * (a2.1 : ℝ) * ((a0.1 : ℝ) - (tgt : ℝ)) - (A1 : ℝ) ^ 2) := by
          rw [← hsq]; ring
        rw [hid]
        linarith [sq_nonneg (2 * (a2.1 : ℝ) * |θ| - (A1 : ℝ)), hdiscR]
      have hstep : (tgt : ℝ) ≤ (a0.1 : ℝ) - (A1 : ℝ) * |θ| + (a2.1 : ℝ) * θ ^ 2 := by
        nlinarith [ha2posR]
      linarith
  have htgtR : (tgt : ℝ) = (floorS : ℝ) + (remHi : ℝ) - (stepLo : ℝ) + (ivAbsHi a3 : ℝ) := by
    simp only [tgt]; push_cast; ring
  have hcomb : (a0R + a1R * θ + a2R * θ ^ 2 + a3R * θ ^ 3) * (S_INT : ℝ) =
      (a0R * (S_INT : ℝ) + a1R * θ * (S_INT : ℝ) + a2R * θ ^ 2 * (S_INT : ℝ)) +
        a3R * θ ^ 3 * (S_INT : ℝ) := by ring
  rw [hcomb]
  linarith [hmin_quad, ha3_bd, htgtR]

/-- Specification linking a `TrigTree` to exact real values `w` and `al` at scale `L`. -/
def TrigNodeValid (L : Nat) (w al : List ℝ) (stExRow : List Int) (d k : Nat) (tn : TrigNode) : Prop :=
  let m : ℝ := ((2 * k + 1) * L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)
  let r : ℝ := (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)
  List.Forall₂ (fun iv wi => iv.Mem (Real.cos (wi * m))) tn.cs w ∧
  List.Forall₂ (fun iv wi => iv.Mem (Real.sin (wi * m))) tn.sn w ∧
  List.Forall₂ (fun iv ai => iv.Mem (Real.exp (ai * m)) ∧ 0 ≤ iv.2) tn.ex al ∧
  List.Forall₂ (fun (sHi : Int) (ai : ℝ) => Real.exp (|ai| * r) * (S_INT : ℝ) ≤ (sHi : ℝ) ∧ 0 ≤ sHi) stExRow al

def TrigTreeValid (L : Nat) (w al : List ℝ) (stepExpAbs : List (List Int)) :
    TrigTree → Nat → Nat → Prop
  | TrigTree.empty, _, _ => True
  | TrigTree.branch vo tl tr, d, k =>
    (match vo with
      | none => True
      | some tn => TrigNodeValid L w al (listGetD [] stepExpAbs d) d k tn) ∧
    TrigTreeValid L w al stepExpAbs tl (d + 1) (2 * k) ∧
    TrigTreeValid L w al stepExpAbs tr (d + 1) (2 * k + 1)

/-- Build sparse nonzero `(idx, cc_idx, cs_idx)` list in ascending index order. -/
def mkNzCos (idx : Nat) : List IV → List IV → List (Nat × IV × IV)
  | c :: cs, s :: ss =>
    if c == zIV && s == zIV then mkNzCos (idx + 1) cs ss
    else (idx, c, s) :: mkNzCos (idx + 1) cs ss
  | _, _ => []

/-- Build sparse nonzero `(idx, ce_idx)` list in ascending index order. -/
def mkNzExp (idx : Nat) : List IV → List (Nat × IV)
  | [] => []
  | e :: es =>
    if e == zIV then mkNzExp (idx + 1) es
    else (idx, e) :: mkNzExp (idx + 1) es

lemma IV.mem_zero_of_eq_zIV {v : IV} {x : ℝ} (hv : v = zIV) (hx : v.Mem x) : x = 0 := by
  subst hv
  have hS := S_pos_real
  have h0 : x * (S_INT : ℝ) = 0 :=
    le_antisymm (by simpa [IV.Mem, zIV] using hx.2) (by simpa [IV.Mem, zIV] using hx.1)
  exact (mul_eq_zero.mp h0).resolve_right hS.ne'

private lemma evalTrigWalk_nil (idx : Nat) (nz : List (Nat × IV × IV)) (f0 f1 f2 f3 : IV) :
    evalTrigWalk [] [] [] [] [] idx nz f0 f1 f2 f3 = (f0, f1, f2, f3) := by
  cases nz <;> rfl

private lemma evalExpWalk_nil (idx : Nat) (nz : List (Nat × IV)) (f0 f1 f2 f3 : IV) (d4 : Int) :
    evalExpWalk [] [] [] [] [] [] idx nz f0 f1 f2 f3 d4 = (f0, f1, f2, f3, d4) := by
  cases nz <;> rfl

lemma mkNzCos_nil_zero {idx : Nat} {cc cs : List ℝ} {ccIV csIV : List IV}
    (hcc : List.Forall₂ IV.Mem ccIV cc) (hcs : List.Forall₂ IV.Mem csIV cs)
    (hnil : mkNzCos idx ccIV csIV = []) (x : ℝ) (w : List ℝ) :
    trigEval x w cc cs = 0 ∧ trigD1 x w cc cs = 0 ∧
    trigD2 x w cc cs = 0 ∧ trigD3 x w cc cs = 0 := by
  induction ccIV generalizing idx w cc cs csIV with
  | nil =>
    cases hcc
    cases w <;> simp [trigEval, trigD1, trigD2, trigD3]
  | cons c0 cc' ih =>
    cases hcc with | cons hc0 hcc' =>
    cases csIV with
    | nil =>
      cases hcs
      cases w <;> simp [trigEval, trigD1, trigD2, trigD3]
    | cons s0 cs' =>
      cases hcs with | cons hs0 hcs' =>
      cases hb : (c0 == zIV && s0 == zIV) with
      | true =>
        simp only [mkNzCos, hb, ↓reduceIte] at hnil
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        have hc00 := IV.mem_zero_of_eq_zIV hb.1 hc0
        have hs00 := IV.mem_zero_of_eq_zIV hb.2 hs0
        rcases ih (idx := idx + 1) hcc' hcs' hnil w.tail with ⟨h0, h1, h2, h3⟩
        cases w with
        | nil => simp [trigEval, trigD1, trigD2, trigD3]
        | cons w0 ws =>
          simp only [List.tail_cons] at h0 h1 h2 h3
          simp [trigEval, trigD1, trigD2, trigD3, hc00, hs00, h0, h1, h2, h3]
      | false =>
        simp only [mkNzCos, hb, Bool.false_eq_true, ↓reduceIte] at hnil
        cases hnil

lemma mkNzCos_head_ge {idx ki : Nat} {cci csi : IV} {rest : List (Nat × IV × IV)}
    {ccIV csIV : List IV} (heq : mkNzCos idx ccIV csIV = (ki, cci, csi) :: rest) :
    idx ≤ ki := by
  induction ccIV generalizing idx csIV with
  | nil => cases csIV <;> simp [mkNzCos] at heq
  | cons c0 cc' ih =>
    cases csIV with
    | nil => simp [mkNzCos] at heq
    | cons s0 cs' =>
      cases hb : (c0 == zIV && s0 == zIV) with
      | true =>
        simp only [mkNzCos, hb, ↓reduceIte] at heq
        exact Nat.le_trans (Nat.le_succ idx) (ih heq)
      | false =>
        simp only [mkNzCos, hb, Bool.false_eq_true, ↓reduceIte] at heq
        cases heq; exact le_rfl

lemma evalTrigWalk_sound {m : ℝ} {idx : Nat} {w cc cs : List ℝ}
    {cIs sIs wIs w2Is w3Is ccIV csIV : List IV}
    {f0I f1I f2I f3I : IV} {f0R f1R f2R f3R : ℝ}
    (hc : List.Forall₂ (fun iv wi => iv.Mem (Real.cos (wi * m))) cIs w)
    (hs : List.Forall₂ (fun iv wi => iv.Mem (Real.sin (wi * m))) sIs w)
    (hw : List.Forall₂ IV.Mem wIs w)
    (hw2 : List.Forall₂ (fun iv wi => iv.Mem (wi ^ 2)) w2Is w)
    (hw3 : List.Forall₂ (fun iv wi => iv.Mem (wi ^ 3)) w3Is w)
    (hcc : List.Forall₂ IV.Mem ccIV cc)
    (hcs : List.Forall₂ IV.Mem csIV cs)
    (hf0 : f0I.Mem f0R) (hf1 : f1I.Mem f1R) (hf2 : f2I.Mem f2R) (hf3 : f3I.Mem f3R) :
    let res := evalTrigWalk cIs sIs wIs w2Is w3Is idx (mkNzCos idx ccIV csIV) f0I f1I f2I f3I
    res.1.Mem (f0R + trigEval m w cc cs) ∧
    res.2.1.Mem (f1R + trigD1 m w cc cs) ∧
    res.2.2.1.Mem (f2R + trigD2 m w cc cs) ∧
    res.2.2.2.Mem (f3R + trigD3 m w cc cs) := by
  induction ccIV generalizing idx w cc cs cIs sIs wIs w2Is w3Is csIV f0I f1I f2I f3I f0R f1R f2R f3R with
  | nil =>
    cases hcc
    simp only [mkNzCos, evalTrigWalk, trigEval, trigD1, trigD2, trigD3, add_zero]
    exact ⟨hf0, hf1, hf2, hf3⟩
  | cons c0 ccIV' ih =>
    cases hcc with | cons hc0 hcc' =>
    cases csIV with
    | nil =>
      cases hcs
      simp only [mkNzCos, evalTrigWalk, trigEval, trigD1, trigD2, trigD3, add_zero]
      exact ⟨hf0, hf1, hf2, hf3⟩
    | cons s0 csIV' =>
      cases hcs with | cons hs0 hcs' =>
      cases w with
      | nil =>
        rcases List.forall₂_nil_right_iff.mp hc with rfl
        rcases List.forall₂_nil_right_iff.mp hs with rfl
        rcases List.forall₂_nil_right_iff.mp hw with rfl
        rcases List.forall₂_nil_right_iff.mp hw2 with rfl
        rcases List.forall₂_nil_right_iff.mp hw3 with rfl
        dsimp only
        rw [evalTrigWalk_nil]
        simp only [trigEval, trigD1, trigD2, trigD3, add_zero]
        exact ⟨hf0, hf1, hf2, hf3⟩
      | cons w0 ws =>
        rcases List.forall₂_cons_right_iff.mp hc with ⟨cI, cIs', hcI, hc', rfl⟩
        rcases List.forall₂_cons_right_iff.mp hs with ⟨sI, sIs', hsI, hs', rfl⟩
        rcases List.forall₂_cons_right_iff.mp hw with ⟨hwI, hwIs', hwl, hw', rfl⟩
        rcases List.forall₂_cons_right_iff.mp hw2 with ⟨hw2I, hw2Is', hw2l, hw2', rfl⟩
        rcases List.forall₂_cons_right_iff.mp hw3 with ⟨hw3I, hw3Is', hw3l, hw3', rfl⟩
        dsimp only
        rename_i c0R cc' s0R cs'
        cases hb : (c0 == zIV && s0 == zIV) with
        | true =>
          simp only [mkNzCos, hb, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          have hc00 := IV.mem_zero_of_eq_zIV hb.1 hc0
          have hs00 := IV.mem_zero_of_eq_zIV hb.2 hs0
          cases hnz : mkNzCos (idx + 1) ccIV' csIV' with
          | nil =>
            rcases mkNzCos_nil_zero hcc' hcs' hnz m ws with ⟨h0, h1, h2, h3⟩
            simp only [evalTrigWalk, trigEval, trigD1, trigD2, trigD3, hc00, hs00, h0, h1, h2, h3]
            simpa using ⟨hf0, hf1, hf2, hf3⟩
          | cons hd tl =>
            rcases hd with ⟨ki, cci, csi⟩
            have hlt : idx < ki := Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) (mkNzCos_head_ge hnz)
            have hne : (idx == ki) = false := beq_false_of_ne hlt.ne
            simp only [evalTrigWalk, hne, Bool.false_eq_true, ↓reduceIte]
            have hrec := ih hc' hs' hw' hw2' hw3' hcc' hcs' hf0 hf1 hf2 hf3 (idx := idx + 1)
            rw [hnz] at hrec
            simp only [trigEval, trigD1, trigD2, trigD3, hc00, hs00, zero_mul, mul_zero,
              add_zero, sub_zero, neg_zero, zero_add]
            exact hrec
        | false =>
          simp only [mkNzCos, hb, Bool.false_eq_true, ↓reduceIte, evalTrigWalk, beq_self_eq_true]
          have hct : (ivAdd (ivMul c0 cI) (ivMul s0 sI)).Mem
              (c0R * Real.cos (w0 * m) + s0R * Real.sin (w0 * m)) :=
            ivAdd_mem (ivMul_mem hc0 hcI) (ivMul_mem hs0 hsI)
          have hst : (ivSub (ivMul s0 cI) (ivMul c0 sI)).Mem
              (s0R * Real.cos (w0 * m) - c0R * Real.sin (w0 * m)) :=
            ivSub_mem (ivMul_mem hs0 hcI) (ivMul_mem hc0 hsI)
          have nf0 := ivAdd_mem hf0 hct
          have nf1 := ivAdd_mem hf1 (ivMul_mem hwl hst)
          have nf2 := ivSub_mem hf2 (ivMul_mem hw2l hct)
          have nf3 := ivSub_mem hf3 (ivMul_mem hw3l hst)
          have hrec := ih hc' hs' hw' hw2' hw3' hcc' hcs' nf0 nf1 nf2 nf3 (idx := idx + 1)
          simp only [trigEval, trigD1, trigD2, trigD3]
          simpa [add_assoc, sub_eq_add_neg, pow_succ, mul_assoc] using hrec

lemma mkNzExp_nil_zero {idx : Nat} {ce : List ℝ} {ceIV : List IV}
    (hce : List.Forall₂ IV.Mem ceIV ce) (hnil : mkNzExp idx ceIV = [])
    (x : ℝ) (al : List ℝ) :
    expEval x al ce = 0 ∧ expD1 x al ce = 0 ∧ expD2 x al ce = 0 ∧
    expD3 x al ce = 0 ∧ expD4 x al ce = 0 := by
  induction ceIV generalizing idx al ce with
  | nil =>
    cases hce
    cases al <;> simp [expEval, expD1, expD2, expD3, expD4]
  | cons e0 ce' ih =>
    cases hce with | cons he0 hce' =>
    cases hb : (e0 == zIV) with
    | true =>
      simp only [mkNzExp, hb, ↓reduceIte] at hnil
      have he00 := IV.mem_zero_of_eq_zIV (beq_iff_eq.mp hb) he0
      rcases ih hce' hnil al.tail with ⟨h0, h1, h2, h3, h4⟩
      cases al with
      | nil => simp [expEval, expD1, expD2, expD3, expD4]
      | cons a0 als =>
        simp only [List.tail_cons] at h0 h1 h2 h3 h4
        simp [expEval, expD1, expD2, expD3, expD4, he00, h0, h1, h2, h3, h4]
    | false =>
      simp only [mkNzExp, hb, Bool.false_eq_true, ↓reduceIte] at hnil
      cases hnil

lemma mkNzExp_head_ge {idx ai : Nat} {cei : IV} {rest : List (Nat × IV)}
    {ceIV : List IV} (heq : mkNzExp idx ceIV = (ai, cei) :: rest) :
    idx ≤ ai := by
  induction ceIV generalizing idx with
  | nil => simp [mkNzExp] at heq
  | cons e0 ce' ih =>
    cases hb : (e0 == zIV) with
    | true =>
      simp only [mkNzExp, hb, ↓reduceIte] at heq
      exact Nat.le_trans (Nat.le_succ idx) (ih heq)
    | false =>
      simp only [mkNzExp, hb, Bool.false_eq_true, ↓reduceIte] at heq
      cases heq; exact le_rfl

lemma evalExpWalk_sound {m r : ℝ} (hr : 0 ≤ r) {idx : Nat} {al ce : List ℝ}
    {eIs a1Is a2Is a3Is : List IV} {a4His stExs : List Int} {ceIV : List IV}
    {f0I f1I f2I f3I : IV} {expD4I : Int}
    {f0R f1R f2R f3R expD4R : ℝ}
    (he : List.Forall₂ (fun iv ai => iv.Mem (Real.exp (ai * m)) ∧ 0 ≤ iv.2) eIs al)
    (ha1 : List.Forall₂ IV.Mem a1Is al)
    (ha2 : List.Forall₂ (fun iv ai => iv.Mem (ai ^ 2)) a2Is al)
    (ha3 : List.Forall₂ (fun iv ai => iv.Mem (ai ^ 3)) a3Is al)
    (ha4 : List.Forall₂ (fun (hi : Int) (ai : ℝ) => ai ^ 4 * (S_INT : ℝ) ≤ (hi : ℝ) ∧ 0 ≤ hi) a4His al)
    (hst : List.Forall₂ (fun (sx : Int) (ai : ℝ) => Real.exp (|ai| * r) * (S_INT : ℝ) ≤ (sx : ℝ) ∧ 0 ≤ sx) stExs al)
    (hce : List.Forall₂ IV.Mem ceIV ce)
    (hf0 : f0I.Mem f0R) (hf1 : f1I.Mem f1R) (hf2 : f2I.Mem f2R) (hf3 : f3I.Mem f3R)
    (hd4_rel : expD4R ≤ (expD4I : ℝ)) :
    let res := evalExpWalk eIs a1Is a2Is a3Is a4His stExs idx (mkNzExp idx ceIV) f0I f1I f2I f3I expD4I
    res.1.Mem (f0R + expEval m al ce) ∧
    res.2.1.Mem (f1R + expD1 m al ce) ∧
    res.2.2.1.Mem (f2R + expD2 m al ce) ∧
    res.2.2.2.1.Mem (f3R + expD3 m al ce) ∧
    (∀ t : ℝ, |t - m| ≤ r → |expD4 t al ce| * (S_INT : ℝ) + expD4R ≤ (res.2.2.2.2 : ℝ)) := by
  induction ceIV generalizing idx al ce eIs a1Is a2Is a3Is a4His stExs f0I f1I f2I f3I expD4I f0R f1R f2R f3R expD4R with
  | nil =>
    cases hce
    refine ⟨by simpa [mkNzExp, evalExpWalk, expEval] using hf0,
      by simpa [mkNzExp, evalExpWalk, expD1] using hf1,
      by simpa [mkNzExp, evalExpWalk, expD2] using hf2,
      by simpa [mkNzExp, evalExpWalk, expD3] using hf3, ?_⟩
    intro t _
    simpa [mkNzExp, evalExpWalk, expD4] using hd4_rel
  | cons ce0 ceIV' ih =>
    cases hce with | cons hce0 hce' =>
    cases al with
    | nil =>
      rcases List.forall₂_nil_right_iff.mp he with rfl
      rcases List.forall₂_nil_right_iff.mp ha1 with rfl
      rcases List.forall₂_nil_right_iff.mp ha2 with rfl
      rcases List.forall₂_nil_right_iff.mp ha3 with rfl
      rcases List.forall₂_nil_right_iff.mp ha4 with rfl
      rcases List.forall₂_nil_right_iff.mp hst with rfl
      dsimp only
      rw [evalExpWalk_nil]
      refine ⟨by simpa [expEval] using hf0, by simpa [expD1] using hf1,
        by simpa [expD2] using hf2, by simpa [expD3] using hf3, ?_⟩
      intro t _
      simpa [expD4] using hd4_rel
    | cons a0 als =>
      rcases List.forall₂_cons_right_iff.mp he with ⟨eI, eIs', heI, he', rfl⟩
      rcases List.forall₂_cons_right_iff.mp ha1 with ⟨a1I, a1Is', ha1I, ha1', rfl⟩
      rcases List.forall₂_cons_right_iff.mp ha2 with ⟨a2I, a2Is', ha2I, ha2', rfl⟩
      rcases List.forall₂_cons_right_iff.mp ha3 with ⟨a3I, a3Is', ha3I, ha3', rfl⟩
      rcases List.forall₂_cons_right_iff.mp ha4 with ⟨a4I, a4His', ha4I, ha4', rfl⟩
      rcases List.forall₂_cons_right_iff.mp hst with ⟨sxI, stExs', hstI, hst', rfl⟩
      dsimp only
      rename_i ce0R ce'
      cases hb : (ce0 == zIV) with
      | true =>
        simp only [mkNzExp, hb, ↓reduceIte]
        have hce00 := IV.mem_zero_of_eq_zIV (beq_iff_eq.mp hb) hce0
        cases hnz : mkNzExp (idx + 1) ceIV' with
        | nil =>
          rcases mkNzExp_nil_zero hce' hnz m als with ⟨h0, h1, h2, h3, _⟩
          have h4t : ∀ t, expD4 t (a0 :: als) (ce0R :: ce') = 0 := by
            intro t
            rcases mkNzExp_nil_zero hce' hnz t als with ⟨_, _, _, _, h4⟩
            simp [expD4, hce00, h4]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp [evalExpWalk, expEval, hce00, h0]; exact hf0
          · simp [evalExpWalk, expD1, hce00, h1]; exact hf1
          · simp [evalExpWalk, expD2, hce00, h2]; exact hf2
          · simp [evalExpWalk, expD3, hce00, h3]; exact hf3
          · intro t _; simp only [evalExpWalk, h4t, abs_zero, zero_mul, zero_add]
            exact hd4_rel
        | cons hd tl =>
          rcases hd with ⟨ai, cei⟩
          have hlt : idx < ai := Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) (mkNzExp_head_ge hnz)
          have hne : (idx == ai) = false := beq_false_of_ne hlt.ne
          simp only [evalExpWalk, hne, Bool.false_eq_true, ↓reduceIte]
          have hrec := ih he' ha1' ha2' ha3' ha4' hst' hce' hf0 hf1 hf2 hf3 hd4_rel (idx := idx + 1)
          rw [hnz] at hrec
          simp only [expEval, expD1, expD2, expD3, expD4, hce00, zero_mul, mul_zero, zero_add]
          exact hrec
      | false =>
        simp only [mkNzExp, hb, Bool.false_eq_true, ↓reduceIte, evalExpWalk, beq_self_eq_true, ↓reduceIte]
        have het := ivMul_mem hce0 heI.1
        have nf0 := ivAdd_mem hf0 het
        have nf1 := ivAdd_mem hf1 (ivMul_mem ha1I het)
        have nf2 := ivAdd_mem hf2 (ivMul_mem ha2I het)
        have nf3 := ivAdd_mem hf3 (ivMul_mem ha3I het)
        let t1 := ceilDiv (ivAbsHi ce0 * a4I) S_INT
        let t2 := ceilDiv (t1 * max 0 eI.2) S_INT
        let t3 := ceilDiv (t2 * sxI) S_INT
        have ht3_bd : ∀ t : ℝ, |t - m| ≤ r → |a0 ^ 4 * (ce0R * Real.exp (a0 * t))| * (S_INT : ℝ) ≤ (t3 : ℝ) := by
          intro t htm
          have hS := S_pos_real
          have ha4_nn : 0 ≤ a0 ^ 4 := by positivity
          have hexp_tm : Real.exp (a0 * t) ≤ Real.exp (a0 * m) * Real.exp (|a0| * r) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h1 : a0 * (t - m) ≤ |a0 * (t - m)| := le_abs_self _
            rw [abs_mul] at h1
            have h2 : |a0| * |t - m| ≤ |a0| * r := mul_le_mul_of_nonneg_left htm (abs_nonneg _)
            linarith
          have ht1_le : |ce0R| * a0 ^ 4 * (S_INT : ℝ) ≤ (t1 : ℝ) := by
            have hceil : (ivAbsHi ce0 * a4I : ℝ) ≤ (t1 : ℝ) * S_INT := by
              exact_mod_cast le_ceilDiv_mul S_pos_int
            have hce_bd := ivAbsHi_mem hce0
            have ha4_bd := ha4I.1
            have hprod := mul_le_mul hce_bd ha4_bd (by positivity) (by exact_mod_cast ivAbsHi_nonneg ce0)
            have h12 : (|ce0R| * a0 ^ 4 * (S_INT : ℝ)) * (S_INT : ℝ) ≤ (t1 : ℝ) * (S_INT : ℝ) := by
              calc (|ce0R| * a0 ^ 4 * (S_INT : ℝ)) * (S_INT : ℝ)
                  = (|ce0R| * (S_INT : ℝ)) * (a0 ^ 4 * (S_INT : ℝ)) := by ring
                _ ≤ (ivAbsHi ce0 : ℝ) * (a4I : ℝ) := by simpa using hprod
                _ ≤ (t1 : ℝ) * (S_INT : ℝ) := hceil
            exact le_of_mul_le_mul_right h12 hS
          have ht1_nn : 0 ≤ (t1 : ℝ) :=
            le_trans (mul_nonneg (mul_nonneg (abs_nonneg _) ha4_nn) hS.le) ht1_le
          have ht2_le : |ce0R| * a0 ^ 4 * Real.exp (a0 * m) * (S_INT : ℝ) ≤ (t2 : ℝ) := by
            have hceil : (t1 * max 0 eI.2 : ℝ) ≤ (t2 : ℝ) * S_INT := by
              exact_mod_cast le_ceilDiv_mul S_pos_int
            have hex_bd : Real.exp (a0 * m) * (S_INT : ℝ) ≤ (max 0 eI.2 : Int) := by
              have he2 : (Real.exp (a0 * m) * (S_INT : ℝ)) ≤ (eI.2 : ℝ) := heI.1.2
              have hm : (eI.2 : ℝ) ≤ (max 0 eI.2 : Int) := by exact_mod_cast le_max_right (0 : Int) eI.2
              exact he2.trans hm
            have hex_nn : (0 : ℝ) ≤ (max 0 eI.2 : Int) := by exact_mod_cast le_max_left (0 : Int) eI.2
            have hprod := mul_le_mul ht1_le hex_bd (mul_nonneg (Real.exp_pos _).le hS.le) ht1_nn
            have h12 : (|ce0R| * a0 ^ 4 * Real.exp (a0 * m) * (S_INT : ℝ)) * (S_INT : ℝ) ≤
                (t2 : ℝ) * (S_INT : ℝ) := by
              calc (|ce0R| * a0 ^ 4 * Real.exp (a0 * m) * (S_INT : ℝ)) * (S_INT : ℝ)
                  = (|ce0R| * a0 ^ 4 * (S_INT : ℝ)) * (Real.exp (a0 * m) * (S_INT : ℝ)) := by ring
                _ ≤ (t1 : ℝ) * ((max 0 eI.2 : Int) : ℝ) := hprod
                _ ≤ (t2 : ℝ) * (S_INT : ℝ) := by exact_mod_cast hceil
            exact le_of_mul_le_mul_right h12 hS
          have ht2_nn : 0 ≤ (t2 : ℝ) :=
            le_trans (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) ha4_nn) (Real.exp_pos _).le) hS.le) ht2_le
          have ht3_le : |ce0R| * a0 ^ 4 * Real.exp (a0 * m) * Real.exp (|a0| * r) * (S_INT : ℝ) ≤ (t3 : ℝ) := by
            have hceil : (t2 * sxI : ℝ) ≤ (t3 : ℝ) * S_INT := by
              exact_mod_cast le_ceilDiv_mul S_pos_int
            have hsx_bd := hstI.1
            have hprod := mul_le_mul ht2_le hsx_bd (mul_nonneg (Real.exp_pos _).le hS.le) ht2_nn
            have h12 : (|ce0R| * a0 ^ 4 * Real.exp (a0 * m) * Real.exp (|a0| * r) * (S_INT : ℝ)) * (S_INT : ℝ) ≤
                (t3 : ℝ) * (S_INT : ℝ) := by
              calc (|ce0R| * a0 ^ 4 * Real.exp (a0 * m) * Real.exp (|a0| * r) * (S_INT : ℝ)) * (S_INT : ℝ)
                  = (|ce0R| * a0 ^ 4 * Real.exp (a0 * m) * (S_INT : ℝ)) * (Real.exp (|a0| * r) * (S_INT : ℝ)) := by ring
                _ ≤ (t2 : ℝ) * (sxI : ℝ) := hprod
                _ ≤ (t3 : ℝ) * (S_INT : ℝ) := hceil
            exact le_of_mul_le_mul_right h12 hS
          have habs_eq : |a0 ^ 4 * (ce0R * Real.exp (a0 * t))| = |ce0R| * a0 ^ 4 * Real.exp (a0 * t) := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha4_nn, abs_of_pos (Real.exp_pos _)]
            ring
          rw [habs_eq]
          have hstep : |ce0R| * a0 ^ 4 * Real.exp (a0 * t) * (S_INT : ℝ) ≤
              |ce0R| * a0 ^ 4 * Real.exp (a0 * m) * Real.exp (|a0| * r) * (S_INT : ℝ) := by
            have hnn : 0 ≤ |ce0R| * a0 ^ 4 * (S_INT : ℝ) :=
              mul_nonneg (mul_nonneg (abs_nonneg _) ha4_nn) hS.le
            nlinarith
          exact hstep.trans ht3_le
        have ht3_nn : (0 : ℝ) ≤ (t3 : ℝ) :=
          le_trans (mul_nonneg (abs_nonneg _) S_pos_real.le) (ht3_bd m (by simpa using hr))
        have hrec := ih he' ha1' ha2' ha3' ha4' hst' hce' nf0 nf1 nf2 nf3
          (expD4I := expD4I + t3) (expD4R := expD4R + (t3 : ℝ))
          (by push_cast; linarith) (idx := idx + 1)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [expEval]; simpa [add_assoc] using hrec.1
        · simp only [expD1]; simpa [add_assoc, mul_assoc] using hrec.2.1
        · simp only [expD2]; simpa [add_assoc, pow_succ, mul_assoc] using hrec.2.2.1
        · simp only [expD3]; simpa [add_assoc, pow_succ, mul_assoc] using hrec.2.2.2.1
        · intro t htm
          have hrec4 := hrec.2.2.2.2 t htm
          have htri : |expD4 t (a0 :: als) (ce0R :: ce')| ≤
              |a0 ^ 4 * (ce0R * Real.exp (a0 * t))| + |expD4 t als ce'| := by
            simp only [expD4]; exact abs_add_le _ _
          have hmul : |expD4 t (a0 :: als) (ce0R :: ce')| * (S_INT : ℝ) ≤
              |a0 ^ 4 * (ce0R * Real.exp (a0 * t))| * (S_INT : ℝ) + |expD4 t als ce'| * (S_INT : ℝ) := by
            have := mul_le_mul_of_nonneg_right htri S_pos_real.le
            linarith
          have hup := ht3_bd t htm
          linarith

/-! ### Step-function accounting and `verifyTree1D_sound` -/

noncomputable def stepIntLeReal (L : Nat) (x : ℝ) : List (Nat × IV) → ℝ
  | [] => 0
  | (m6, cf) :: rest =>
    (if x ≤ (m6 : ℝ) * (L : ℝ) / 600 then (cf.1 : ℝ) else 0) + stepIntLeReal L x rest

noncomputable def stepIntGeReal (L : Nat) (x : ℝ) : List (Nat × IV) → ℝ
  | [] => 0
  | (m6, cf) :: rest =>
    (if (m6 : ℝ) * (L : ℝ) / 600 ≤ x then (cf.1 : ℝ) else 0) + stepIntGeReal L x rest

private lemma stepIntLeReal_foldl_min (L : Nat) (x : ℝ) (terms : List (Nat × IV)) (init : Int) :
    (terms.foldl (fun acc (_, cf) => acc + min 0 cf.1) init : Int) ≤
      (init : ℝ) + stepIntLeReal L x terms := by
  induction terms generalizing init with
  | nil => simp [stepIntLeReal]
  | cons hd tl ih =>
    rcases hd with ⟨m6, cf⟩
    simp only [List.foldl_cons, stepIntLeReal]
    have hrec := ih (init + min 0 cf.1)
    have hle : ((min 0 cf.1 : Int) : ℝ) ≤ (if x ≤ (m6 : ℝ) * (L : ℝ) / 600 then (cf.1 : ℝ) else 0) := by
      split_ifs
      · exact_mod_cast min_le_right 0 cf.1
      · exact_mod_cast min_le_left 0 cf.1
    push_cast at hle hrec ⊢
    linarith

private lemma stepIntGeReal_foldl_min (L : Nat) (x : ℝ) (terms : List (Nat × IV)) (init : Int) :
    (terms.foldl (fun acc (_, cf) => acc + min 0 cf.1) init : Int) ≤
      (init : ℝ) + stepIntGeReal L x terms := by
  induction terms generalizing init with
  | nil => simp [stepIntGeReal]
  | cons hd tl ih =>
    rcases hd with ⟨m6, cf⟩
    simp only [List.foldl_cons, stepIntGeReal]
    have hrec := ih (init + min 0 cf.1)
    have hle : ((min 0 cf.1 : Int) : ℝ) ≤ (if (m6 : ℝ) * (L : ℝ) / 600 ≤ x then (cf.1 : ℝ) else 0) := by
      split_ifs
      · exact_mod_cast min_le_right 0 cf.1
      · exact_mod_cast min_le_left 0 cf.1
    push_cast at hle hrec ⊢
    linarith

private lemma stepLe_foldl_eq (L : Nat) (twoPowNat : Nat) {xC : Int} {x : ℝ}
    (hx : x = (xC : ℝ) / ((600 * twoPowNat : Nat) : ℝ))
    (htp : 0 < twoPowNat) (terms : List (Nat × IV)) (init : Int) :
    ((terms.foldl (fun acc (m6, cf) =>
      let bpC : Int := (m6 : Int) * (L : Int) * (twoPowNat : Int)
      if xC ≤ bpC then acc + cf.1 else acc) init : Int) : ℝ) =
    (init : ℝ) + stepIntLeReal L x terms := by
  induction terms generalizing init with
  | nil => simp [stepIntLeReal]
  | cons hd tl ih =>
    rcases hd with ⟨m6, cf⟩
    simp only [List.foldl_cons, stepIntLeReal]
    have hden : (0 : ℝ) < ((600 * twoPowNat : Nat) : ℝ) := by positivity
    have hiff : xC ≤ (m6 : Int) * (L : Int) * (twoPowNat : Int) ↔ x ≤ (m6 : ℝ) * (L : ℝ) / 600 := by
      rw [hx, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 600)]
      have hid : (m6 : ℝ) * (L : ℝ) * ((600 * twoPowNat : Nat) : ℝ) =
          ((m6 : Int) * (L : Int) * (twoPowNat : Int) : Int) * (600 : ℝ) := by
        push_cast; ring
      rw [hid, mul_le_mul_iff_left₀ (by norm_num : (0 : ℝ) < 600)]
      exact_mod_cast Iff.rfl
    by_cases hc : xC ≤ (m6 : Int) * (L : Int) * (twoPowNat : Int)
    · have hcR := hiff.mp hc
      simp only [hc, ↓reduceIte, hcR]
      rw [ih (init + cf.1)]; push_cast; ring
    · have hcR := mt hiff.mpr hc
      simp only [hc, ↓reduceIte, hcR]
      rw [ih init]; ring

private lemma stepGe_foldl_eq (L : Nat) (twoPowNat : Nat) {xC : Int} {x : ℝ}
    (hx : x = (xC : ℝ) / ((600 * twoPowNat : Nat) : ℝ))
    (htp : 0 < twoPowNat) (terms : List (Nat × IV)) (init : Int) :
    ((terms.foldl (fun acc (m6, cf) =>
      let bpC : Int := (m6 : Int) * (L : Int) * (twoPowNat : Int)
      if bpC ≤ xC then acc + cf.1 else acc) init : Int) : ℝ) =
    (init : ℝ) + stepIntGeReal L x terms := by
  induction terms generalizing init with
  | nil => simp [stepIntGeReal]
  | cons hd tl ih =>
    rcases hd with ⟨m6, cf⟩
    simp only [List.foldl_cons, stepIntGeReal]
    have hden : (0 : ℝ) < ((600 * twoPowNat : Nat) : ℝ) := by positivity
    have hiff : (m6 : Int) * (L : Int) * (twoPowNat : Int) ≤ xC ↔ (m6 : ℝ) * (L : ℝ) / 600 ≤ x := by
      rw [hx, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 600) hden]
      have hid : (m6 : ℝ) * (L : ℝ) * ((600 * twoPowNat : Nat) : ℝ) =
          ((m6 : Int) * (L : Int) * (twoPowNat : Int) : Int) * (600 : ℝ) := by
        push_cast; ring
      rw [hid, mul_le_mul_iff_left₀ (by norm_num : (0 : ℝ) < 600)]
      exact_mod_cast Iff.rfl
    by_cases hc : (m6 : Int) * (L : Int) * (twoPowNat : Int) ≤ xC
    · have hcR := hiff.mp hc
      simp only [hc, ↓reduceIte, hcR]
      rw [ih (init + cf.1)]; push_cast; ring
    · have hcR := mt hiff.mpr hc
      simp only [hc, ↓reduceIte, hcR]
      rw [ih init]; ring

private lemma stepLe_foldl_open_eq (L : Nat) (twoPowNat : Nat) {p q : Int} {x : ℝ}
    (htp : 0 < twoPowNat) (hp : (p : ℝ) / ((600 * twoPowNat : Nat) : ℝ) < x)
    (hq : x < (q : ℝ) / ((600 * twoPowNat : Nat) : ℝ))
    (terms : List (Nat × IV))
    (hNoMid : ∀ t ∈ terms, let bpC : Int := (t.1 : Int) * (L : Int) * (twoPowNat : Int); bpC ≤ p ∨ q ≤ bpC)
    (init : Int) :
    ((terms.foldl (fun acc (m6, cf) =>
      let bpC : Int := (m6 : Int) * (L : Int) * (twoPowNat : Int)
      if p + q < 2 * bpC then acc + cf.1 else acc) init : Int) : ℝ) =
    (init : ℝ) + stepIntLeReal L x terms := by
  induction terms generalizing init with
  | nil => simp [stepIntLeReal]
  | cons hd tl ih =>
    rcases hd with ⟨m6, cf⟩
    simp only [List.foldl_cons, stepIntLeReal]
    have hden : (0 : ℝ) < ((600 * twoPowNat : Nat) : ℝ) := by positivity
    have hbp_eq : (m6 : ℝ) * (L : ℝ) / 600 =
        ((m6 : Int) * (L : Int) * (twoPowNat : Int) : Int) / ((600 * twoPowNat : Nat) : ℝ) := by
      push_cast; field_simp [show (twoPowNat : ℝ) ≠ 0 by positivity]
    have hsplit := hNoMid (m6, cf) (by simp)
    dsimp only at hsplit
    have hrec := ih (fun t ht => hNoMid t (List.mem_cons_of_mem _ ht))
    rcases hsplit with hle_p | hq_le
    · have h1 : ¬ p + q < 2 * ((m6 : Int) * (L : Int) * (twoPowNat : Int)) := by
        have hpq : (p : ℝ) / ((600 * twoPowNat : Nat) : ℝ) < (q : ℝ) / ((600 * twoPowNat : Nat) : ℝ) :=
          hp.trans hq
        have hpqI : p < q := by exact_mod_cast (div_lt_div_iff_of_pos_right hden).mp hpq
        omega
      have h2 : ¬ x ≤ (m6 : ℝ) * (L : ℝ) / 600 := by
        rw [hbp_eq]
        have : (((m6 : Int) * (L : Int) * (twoPowNat : Int) : Int) : ℝ) / ((600 * twoPowNat : Nat) : ℝ) ≤
            (p : ℝ) / ((600 * twoPowNat : Nat) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle_p) hden.le
        linarith
      simp only [h1, ↓reduceIte, h2]
      rw [hrec init]; ring
    · have h1 : p + q < 2 * ((m6 : Int) * (L : Int) * (twoPowNat : Int)) := by
        have hpq : (p : ℝ) / ((600 * twoPowNat : Nat) : ℝ) < (q : ℝ) / ((600 * twoPowNat : Nat) : ℝ) :=
          hp.trans hq
        have hpqI : p < q := by exact_mod_cast (div_lt_div_iff_of_pos_right hden).mp hpq
        omega
      have h2 : x ≤ (m6 : ℝ) * (L : ℝ) / 600 := by
        rw [hbp_eq]
        have : (q : ℝ) / ((600 * twoPowNat : Nat) : ℝ) ≤
            (((m6 : Int) * (L : Int) * (twoPowNat : Int) : Int) : ℝ) / ((600 * twoPowNat : Nat) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hq_le) hden.le
        linarith
      simp only [h1, ↓reduceIte, h2]
      rw [hrec (init + cf.1)]; push_cast; ring

private lemma stepGe_foldl_open_eq (L : Nat) (twoPowNat : Nat) {p q : Int} {x : ℝ}
    (htp : 0 < twoPowNat) (hp : (p : ℝ) / ((600 * twoPowNat : Nat) : ℝ) < x)
    (hq : x < (q : ℝ) / ((600 * twoPowNat : Nat) : ℝ))
    (terms : List (Nat × IV))
    (hNoMid : ∀ t ∈ terms, let bpC : Int := (t.1 : Int) * (L : Int) * (twoPowNat : Int); bpC ≤ p ∨ q ≤ bpC)
    (init : Int) :
    ((terms.foldl (fun acc (m6, cf) =>
      let bpC : Int := (m6 : Int) * (L : Int) * (twoPowNat : Int)
      if p + q > 2 * bpC then acc + cf.1 else acc) init : Int) : ℝ) =
    (init : ℝ) + stepIntGeReal L x terms := by
  induction terms generalizing init with
  | nil => simp [stepIntGeReal]
  | cons hd tl ih =>
    rcases hd with ⟨m6, cf⟩
    simp only [List.foldl_cons, stepIntGeReal]
    have hden : (0 : ℝ) < ((600 * twoPowNat : Nat) : ℝ) := by positivity
    have hbp_eq : (m6 : ℝ) * (L : ℝ) / 600 =
        ((m6 : Int) * (L : Int) * (twoPowNat : Int) : Int) / ((600 * twoPowNat : Nat) : ℝ) := by
      push_cast; field_simp [show (twoPowNat : ℝ) ≠ 0 by positivity]
    have hsplit := hNoMid (m6, cf) (by simp)
    dsimp only at hsplit
    have hrec := ih (fun t ht => hNoMid t (List.mem_cons_of_mem _ ht))
    rcases hsplit with hle_p | hq_le
    · have h1 : p + q > 2 * ((m6 : Int) * (L : Int) * (twoPowNat : Int)) := by
        have hpqI : p < q := by exact_mod_cast (div_lt_div_iff_of_pos_right hden).mp (hp.trans hq)
        omega
      have h2 : (m6 : ℝ) * (L : ℝ) / 600 ≤ x := by
        rw [hbp_eq]
        have : (((m6 : Int) * (L : Int) * (twoPowNat : Int) : Int) : ℝ) / ((600 * twoPowNat : Nat) : ℝ) ≤
            (p : ℝ) / ((600 * twoPowNat : Nat) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle_p) hden.le
        linarith
      simp only [h1, ↓reduceIte, h2]
      rw [hrec (init + cf.1)]; push_cast; ring
    · have h1 : ¬ p + q > 2 * ((m6 : Int) * (L : Int) * (twoPowNat : Int)) := by
        have hpqI : p < q := by exact_mod_cast (div_lt_div_iff_of_pos_right hden).mp (hp.trans hq)
        omega
      have h2 : ¬ (m6 : ℝ) * (L : ℝ) / 600 ≤ x := by
        rw [hbp_eq]
        have : (q : ℝ) / ((600 * twoPowNat : Nat) : ℝ) ≤
            (((m6 : Int) * (L : Int) * (twoPowNat : Int) : Int) : ℝ) / ((600 * twoPowNat : Nat) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hq_le) hden.le
        linarith
      simp only [h1, ↓reduceIte, h2]
      rw [hrec init]; ring

private lemma splitLe_preserves (L : Nat) (hL : 0 < L) (twoPow : Int) (htp : 0 < twoPow)
    (a600 m600 b600 : Int) :
    ∀ (terms : List (Nat × IV)) (bL bR : Int) (rL rR : List (Nat × IV)),
      let res := splitLeTerms twoPow a600 m600 b600 bL bR rL rR terms
      (∀ t ∈ res.2.2.1, t ∈ rL ∨ (a600 ≤ (t.1 : Int) * twoPow ∧ (t.1 : Int) * twoPow ≤ m600)) ∧
      (∀ t ∈ res.2.2.2, t ∈ rR ∨ (m600 ≤ (t.1 : Int) * twoPow ∧ (t.1 : Int) * twoPow ≤ b600)) ∧
      (∀ x : ℝ, (a600 : ℝ) * L / (600 * twoPow) ≤ x → x ≤ (m600 : ℝ) * L / (600 * twoPow) →
        (res.1 : ℝ) + stepIntLeReal L x res.2.2.1 =
        (bL : ℝ) + stepIntLeReal L x rL + stepIntLeReal L x terms) ∧
      (∀ x : ℝ, (m600 : ℝ) * L / (600 * twoPow) ≤ x → x ≤ (b600 : ℝ) * L / (600 * twoPow) →
        (res.2.1 : ℝ) + stepIntLeReal L x res.2.2.2 =
        (bR : ℝ) + stepIntLeReal L x rR + stepIntLeReal L x terms) := by
  intro terms
  induction terms with
  | nil =>
    intro bL bR rL rR
    refine ⟨fun _ ht => Or.inl ht, fun _ ht => Or.inl ht, ?_, ?_⟩ <;>
      · intro x _ _; simp [splitLeTerms, stepIntLeReal]
  | cons hd tl ih =>
    rcases hd with ⟨m6, cf⟩
    intro bL bR rL rR
    dsimp only [splitLeTerms]
    let bpT : Int := (m6 : Int) * twoPow
    let bL' := if bpT ≥ m600 then bL + cf.1 else bL
    let rL' := if a600 ≤ bpT && bpT < m600 then (m6, cf) :: rL else rL
    let bR' := if bpT ≥ b600 then bR + cf.1 else bR
    let rR' := if m600 ≤ bpT && bpT < b600 then (m6, cf) :: rR else rR
    rcases ih bL' bR' rL' rR' with ⟨hmL, hmR, heqL, heqR⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases hmL t ht with hmem | hbd
      · by_cases hc : a600 ≤ bpT && bpT < m600
        · simp only [rL', hc, ↓reduceIte, List.mem_cons] at hmem
          rcases hmem with rfl | hrl
          · right; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.1, hc.2.le⟩
          · exact Or.inl hrl
        · simp only [rL', hc] at hmem; exact Or.inl hmem
      · exact Or.inr hbd
    · intro t ht
      rcases hmR t ht with hmem | hbd
      · by_cases hc : m600 ≤ bpT && bpT < b600
        · simp only [rR', hc, ↓reduceIte, List.mem_cons] at hmem
          rcases hmem with rfl | hrr
          · right; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.1, hc.2.le⟩
          · exact Or.inl hrr
        · simp only [rR', hc] at hmem; exact Or.inl hmem
      · exact Or.inr hbd
    · intro x hxa hxm
      have hrec := heqL x hxa hxm
      rw [hrec]
      have hden : (0 : ℝ) < (600 * (twoPow : ℝ)) := by positivity
      have hbp_eq : (bpT : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) = (m6 : ℝ) * (L : ℝ) / 600 := by
        simp only [bpT]; push_cast; field_simp [show (twoPow : ℝ) ≠ 0 by positivity]
      have hstep_single : (bL' : ℝ) + stepIntLeReal L x rL' =
          (bL : ℝ) + stepIntLeReal L x rL +
            (if x ≤ (m6 : ℝ) * (L : ℝ) / 600 then (cf.1 : ℝ) else 0) := by
        by_cases hm : bpT ≥ m600
        · have hle : x ≤ (m6 : ℝ) * (L : ℝ) / 600 := by
            rw [← hbp_eq]
            refine hxm.trans ?_
            have : (m600 : ℝ) ≤ bpT := by exact_mod_cast hm
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hden.le
          have hc : (a600 ≤ bpT && bpT < m600) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
          simp [bL', rL', hm, hc, hle, Int.cast_add]; ring
        · have hc_ge : bpT < m600 := by omega
          by_cases ha_le : a600 ≤ bpT
          · have hc : (a600 ≤ bpT && bpT < m600) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨ha_le, hc_ge⟩
            simp [bL', rL', hm, hc, stepIntLeReal]; ring
          · have hlt : (m6 : ℝ) * (L : ℝ) / 600 < x := by
              rw [← hbp_eq]
              refine lt_of_lt_of_le ?_ hxa
              have : (bpT : ℝ) < a600 := by exact_mod_cast (by omega : bpT < a600)
              have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
              exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right this hLpos) hden
            have hc : (a600 ≤ bpT && bpT < m600) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
            simp [bL', rL', hm, hc, not_le_of_gt hlt]
      simp only [stepIntLeReal]; linarith
    · intro x hxm hxb
      have hrec := heqR x hxm hxb
      rw [hrec]
      have hden : (0 : ℝ) < (600 * (twoPow : ℝ)) := by positivity
      have hbp_eq : (bpT : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) = (m6 : ℝ) * (L : ℝ) / 600 := by
        simp only [bpT]; push_cast; field_simp [show (twoPow : ℝ) ≠ 0 by positivity]
      have hstep_single : (bR' : ℝ) + stepIntLeReal L x rR' =
          (bR : ℝ) + stepIntLeReal L x rR +
            (if x ≤ (m6 : ℝ) * (L : ℝ) / 600 then (cf.1 : ℝ) else 0) := by
        by_cases hm : bpT ≥ b600
        · have hle : x ≤ (m6 : ℝ) * (L : ℝ) / 600 := by
            rw [← hbp_eq]
            refine hxb.trans ?_
            have : (b600 : ℝ) ≤ bpT := by exact_mod_cast hm
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hden.le
          have hc : (m600 ≤ bpT && bpT < b600) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
          simp [bR', rR', hm, hc, hle, Int.cast_add]; ring
        · have hc_ge : bpT < b600 := by omega
          by_cases hm_le : m600 ≤ bpT
          · have hc : (m600 ≤ bpT && bpT < b600) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hm_le, hc_ge⟩
            simp [bR', rR', hm, hc, stepIntLeReal]; ring
          · have hlt : (m6 : ℝ) * (L : ℝ) / 600 < x := by
              rw [← hbp_eq]
              refine lt_of_lt_of_le ?_ hxm
              have : (bpT : ℝ) < m600 := by exact_mod_cast (by omega : bpT < m600)
              have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
              exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right this hLpos) hden
            have hc : (m600 ≤ bpT && bpT < b600) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
            simp [bR', rR', hm, hc, not_le_of_gt hlt]
      simp only [stepIntLeReal]; linarith

private lemma splitGe_preserves (L : Nat) (hL : 0 < L) (twoPow : Int) (htp : 0 < twoPow)
    (a600 m600 b600 : Int) :
    ∀ (terms : List (Nat × IV)) (bL bR : Int) (rL rR : List (Nat × IV)),
      let res := splitGeTerms twoPow a600 m600 b600 bL bR rL rR terms
      (∀ t ∈ res.2.2.1, t ∈ rL ∨ (a600 ≤ (t.1 : Int) * twoPow ∧ (t.1 : Int) * twoPow ≤ m600)) ∧
      (∀ t ∈ res.2.2.2, t ∈ rR ∨ (m600 ≤ (t.1 : Int) * twoPow ∧ (t.1 : Int) * twoPow ≤ b600)) ∧
      (∀ x : ℝ, (a600 : ℝ) * L / (600 * twoPow) ≤ x → x ≤ (m600 : ℝ) * L / (600 * twoPow) →
        (res.1 : ℝ) + stepIntGeReal L x res.2.2.1 =
        (bL : ℝ) + stepIntGeReal L x rL + stepIntGeReal L x terms) ∧
      (∀ x : ℝ, (m600 : ℝ) * L / (600 * twoPow) ≤ x → x ≤ (b600 : ℝ) * L / (600 * twoPow) →
        (res.2.1 : ℝ) + stepIntGeReal L x res.2.2.2 =
        (bR : ℝ) + stepIntGeReal L x rR + stepIntGeReal L x terms) := by
  intro terms
  induction terms with
  | nil =>
    intro bL bR rL rR
    refine ⟨fun _ ht => Or.inl ht, fun _ ht => Or.inl ht, ?_, ?_⟩ <;>
      · intro x _ _; simp [splitGeTerms, stepIntGeReal]
  | cons hd tl ih =>
    rcases hd with ⟨m6, cf⟩
    intro bL bR rL rR
    dsimp only [splitGeTerms]
    let bpT : Int := (m6 : Int) * twoPow
    let bL' := if bpT ≤ a600 then bL + cf.1 else bL
    let rL' := if a600 < bpT && bpT ≤ m600 then (m6, cf) :: rL else rL
    let bR' := if bpT ≤ m600 then bR + cf.1 else bR
    let rR' := if m600 < bpT && bpT ≤ b600 then (m6, cf) :: rR else rR
    rcases ih bL' bR' rL' rR' with ⟨hmL, hmR, heqL, heqR⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases hmL t ht with hmem | hbd
      · by_cases hc : a600 < bpT && bpT ≤ m600
        · simp only [rL', hc, ↓reduceIte, List.mem_cons] at hmem
          rcases hmem with rfl | hrl
          · right; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.1.le, hc.2⟩
          · exact Or.inl hrl
        · simp only [rL', hc] at hmem; exact Or.inl hmem
      · exact Or.inr hbd
    · intro t ht
      rcases hmR t ht with hmem | hbd
      · by_cases hc : m600 < bpT && bpT ≤ b600
        · simp only [rR', hc, ↓reduceIte, List.mem_cons] at hmem
          rcases hmem with rfl | hrr
          · right; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.1.le, hc.2⟩
          · exact Or.inl hrr
        · simp only [rR', hc] at hmem; exact Or.inl hmem
      · exact Or.inr hbd
    · intro x hxa hxm
      have hrec := heqL x hxa hxm
      rw [hrec]
      have hden : (0 : ℝ) < (600 * (twoPow : ℝ)) := by positivity
      have hbp_eq : (bpT : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) = (m6 : ℝ) * (L : ℝ) / 600 := by
        simp only [bpT]; push_cast; field_simp [show (twoPow : ℝ) ≠ 0 by positivity]
      have hstep_single : (bL' : ℝ) + stepIntGeReal L x rL' =
          (bL : ℝ) + stepIntGeReal L x rL +
            (if (m6 : ℝ) * (L : ℝ) / 600 ≤ x then (cf.1 : ℝ) else 0) := by
        by_cases ha_le : bpT ≤ a600
        · have hle : (m6 : ℝ) * (L : ℝ) / 600 ≤ x := by
            rw [← hbp_eq]
            refine le_trans ?_ hxa
            have : (bpT : ℝ) ≤ a600 := by exact_mod_cast ha_le
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hden.le
          have hc : (a600 < bpT && bpT ≤ m600) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
          simp [bL', rL', ha_le, hc, hle, Int.cast_add]; ring
        · have hlt_a : a600 < bpT := by omega
          by_cases hm_le : bpT ≤ m600
          · have hc : (a600 < bpT && bpT ≤ m600) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlt_a, hm_le⟩
            simp [bL', rL', ha_le, hc, stepIntGeReal]; ring
          · have hlt : x < (m6 : ℝ) * (L : ℝ) / 600 := by
              rw [← hbp_eq]
              refine lt_of_le_of_lt hxm ?_
              have : (m600 : ℝ) < bpT := by exact_mod_cast (by omega : m600 < bpT)
              have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
              exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right this hLpos) hden
            have hc : (a600 < bpT && bpT ≤ m600) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
            simp [bL', rL', ha_le, hc, not_le_of_gt hlt]
      simp only [stepIntGeReal]; linarith
    · intro x hxm hxb
      have hrec := heqR x hxm hxb
      rw [hrec]
      have hden : (0 : ℝ) < (600 * (twoPow : ℝ)) := by positivity
      have hbp_eq : (bpT : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) = (m6 : ℝ) * (L : ℝ) / 600 := by
        simp only [bpT]; push_cast; field_simp [show (twoPow : ℝ) ≠ 0 by positivity]
      have hstep_single : (bR' : ℝ) + stepIntGeReal L x rR' =
          (bR : ℝ) + stepIntGeReal L x rR +
            (if (m6 : ℝ) * (L : ℝ) / 600 ≤ x then (cf.1 : ℝ) else 0) := by
        by_cases hm_le : bpT ≤ m600
        · have hle : (m6 : ℝ) * (L : ℝ) / 600 ≤ x := by
            rw [← hbp_eq]
            refine le_trans ?_ hxm
            have : (bpT : ℝ) ≤ m600 := by exact_mod_cast hm_le
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hden.le
          have hc : (m600 < bpT && bpT ≤ b600) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
          simp [bR', rR', hm_le, hc, hle, Int.cast_add]; ring
        · have hlt_m : m600 < bpT := by omega
          by_cases hb_le : bpT ≤ b600
          · have hc : (m600 < bpT && bpT ≤ b600) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlt_m, hb_le⟩
            simp [bR', rR', hm_le, hc, stepIntGeReal]; ring
          · have hlt : x < (m6 : ℝ) * (L : ℝ) / 600 := by
              rw [← hbp_eq]
              refine lt_of_le_of_lt hxb ?_
              have : (b600 : ℝ) < bpT := by exact_mod_cast (by omega : b600 < bpT)
              have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
              exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right this hLpos) hden
            have hc : (m600 < bpT && bpT ≤ b600) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
            simp [bR', rR', hm_le, hc, not_le_of_gt hlt]
      simp only [stepIntGeReal]; linarith

private lemma checkSortedCovers_go_bd (bC : Int) :
    ∀ (prev : Int) (rest : List Int),
      checkSortedCovers.go bC prev rest = true →
      ∀ x ∈ prev :: rest, prev ≤ x ∧ x ≤ bC := by
  intro prev rest
  induction rest generalizing prev with
  | nil =>
    intro h x hx
    simp only [checkSortedCovers.go, beq_iff_eq] at h
    subst h
    simp_all
  | cons q qs ih =>
    intro h x hx
    simp only [checkSortedCovers.go, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨le_rfl, h.1.le.trans (ih q h.2 q (by simp)).2⟩
    · have hbd := ih q h.2 x hx'
      exact ⟨h.1.le.trans hbd.1, hbd.2⟩

private lemma verifyCheckPts_sound
    {w cc cs al ce : List ℝ} {c0R c1R : ℝ}
    {f0 f1 f2 f3 : IV} {mNum : Int} {twoPowNat : Nat}
    {remHi floorS baseLo : Int} {L : Nat}
    {leTerms geTerms : List (Nat × IV)}
    {stepR : ℝ → ℝ}
    (_hL : 0 < L) (htp : 0 < twoPowNat)
    (hf0 : f0.Mem (fnVal c0R c1R w cc cs al ce ((mNum : ℝ) / twoPowNat)))
    (hf1 : f1.Mem (fnD1 c1R w cc cs al ce ((mNum : ℝ) / twoPowNat)))
    (hf2 : f2.Mem (fnD2 w cc cs al ce ((mNum : ℝ) / twoPowNat)))
    (hf3 : f3.Mem (fnD3 w cc cs al ce ((mNum : ℝ) / twoPowNat)))
    (bC : Int)
    (aC : Int)
    (hRemRange : ∀ x ∈ Set.Icc ((aC : ℝ) / ((600 * twoPowNat : Nat) : ℝ))
        ((bC : ℝ) / ((600 * twoPowNat : Nat) : ℝ)),
      |fnVal c0R c1R w cc cs al ce x - cubicTaylor c0R c1R w cc cs al ce ((mNum : ℝ) / twoPowNat) x| *
        (S_INT : ℝ) ≤ (remHi : ℝ))
    (hStepRange : ∀ x ∈ Set.Icc ((aC : ℝ) / ((600 * twoPowNat : Nat) : ℝ))
        ((bC : ℝ) / ((600 * twoPowNat : Nat) : ℝ)),
      (baseLo : ℝ) + stepIntLeReal L x leTerms + stepIntGeReal L x geTerms ≤
        stepR x * (S_INT : ℝ)) :
    ∀ (prev : Int) (rest : List Int),
      aC ≤ prev →
      checkSortedCovers.go bC prev rest = true →
      (∀ t ∈ leTerms, (t.1 : Int) * (L : Int) * (twoPowNat : Int) ≤ prev ∨
        (t.1 : Int) * (L : Int) * (twoPowNat : Int) ∈ prev :: rest) →
      (∀ t ∈ geTerms, (t.1 : Int) * (L : Int) * (twoPowNat : Int) ≤ prev ∨
        (t.1 : Int) * (L : Int) * (twoPowNat : Int) ∈ prev :: rest) →
      verifyCheckPts f0 f1 f2 f3 mNum twoPowNat remHi floorS baseLo L (600 * twoPowNat)
        leTerms geTerms (prev :: rest) = true →
      ∀ x ∈ Set.Icc ((prev : ℝ) / ((600 * twoPowNat : Nat) : ℝ))
          ((bC : ℝ) / ((600 * twoPowNat : Nat) : ℝ)),
        (floorS : ℝ) ≤ (fnVal c0R c1R w cc cs al ce x + stepR x) * (S_INT : ℝ) := by
  let denC := 600 * twoPowNat
  have hdenC_pos : 0 < denC := by positivity
  have hdenR_pos : (0 : ℝ) < denC := by exact_mod_cast hdenC_pos
  let m : ℝ := (mNum : ℝ) / twoPowNat
  intro prev rest
  induction rest generalizing prev with
  | nil =>
    intro hap hgo _ _ hchk x hx
    simp only [checkSortedCovers.go, beq_iff_eq] at hgo
    subst hgo
    have hxeq : x = (prev : ℝ) / (denC : ℝ) := le_antisymm hx.2 hx.1
    have hx_sub : x ∈ Set.Icc ((aC : ℝ) / (denC : ℝ)) ((prev : ℝ) / (denC : ℝ)) := by
      refine ⟨le_trans ?_ hx.1, hx.2⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast hap) hdenR_pos.le
    simp only [verifyCheckPts, decide_eq_true_eq] at hchk
    let dxNum := prev * (twoPowNat : Int) - mNum * (denC : Int)
    let dxDen := denC * twoPowNat
    have hdxD : 0 < dxDen := by positivity
    have hdx_eq : x - m = (dxNum : ℝ) / dxDen := by
      rw [hxeq]
      simp only [m, dxNum, dxDen]
      have h1 : (twoPowNat : ℝ) ≠ 0 := by positivity
      have h2 : (denC : ℝ) ≠ 0 := hdenR_pos.ne'
      push_cast; field_simp [h1, h2]
    have hdxm := hdx_eq ▸ ivRat_mem (num := dxNum) (den := dxDen) hdxD
    have hdx2m := by simpa [sq] using ivMul_mem hdxm hdxm
    have hdx3m := by simpa [pow_succ] using ivMul_mem hdx2m hdxm
    have hval := ivAdd_mem hf0 (ivAdd_mem (ivMul_mem hf1 hdxm)
      (ivAdd_mem (ivScaleRat_mem 1 (by norm_num : 0 < 2) (ivMul_mem hf2 hdx2m))
        (ivScaleRat_mem 1 (by norm_num : 0 < 6) (ivMul_mem hf3 hdx3m))))
    have hT_eq : fnVal c0R c1R w cc cs al ce m +
        (fnD1 c1R w cc cs al ce m * (x - m) +
         (1 / 2 * (fnD2 w cc cs al ce m * (x - m) ^ 2) +
          1 / 6 * (fnD3 w cc cs al ce m * (x - m) ^ 3))) =
        cubicTaylor c0R c1R w cc cs al ce m x := by
      simp only [cubicTaylor]; ring
    let dxIV := ivRat dxNum dxDen
    let valP := ivAdd f0 (ivAdd (ivMul f1 dxIV)
      (ivAdd (ivScaleRat 1 2 (ivMul f2 (ivMul dxIV dxIV)))
        (ivScaleRat 1 6 (ivMul f3 (ivMul (ivMul dxIV dxIV) dxIV)))))
    have hval_lo : ((valP.1 : Int) : ℝ) ≤
        cubicTaylor c0R c1R w cc cs al ce m x * (S_INT : ℝ) := by
      convert hval.1 using 2
      simp only [cubicTaylor, m]; ring
    have hstep_at : (evalStepAt L (twoPowNat : Int) baseLo leTerms geTerms prev : ℝ) =
        (baseLo : ℝ) + stepIntLeReal L x leTerms + stepIntGeReal L x geTerms := by
      unfold evalStepAt
      have h1 := stepLe_foldl_eq L twoPowNat hxeq htp leTerms baseLo
      have h2 := stepGe_foldl_eq L twoPowNat hxeq htp geTerms
        (leTerms.foldl (fun acc (m6, cf) =>
          let bpC : Int := (m6 : Int) * (L : Int) * (twoPowNat : Int)
          if prev ≤ bpC then acc + cf.1 else acc) baseLo)
      rw [h2, h1]
    have hrem : -(remHi : ℝ) ≤ (fnVal c0R c1R w cc cs al ce x - cubicTaylor c0R c1R w cc cs al ce m x) * (S_INT : ℝ) := by
      have h0 := hRemRange x hx_sub
      have h1 := mul_le_mul_of_nonneg_right (neg_le_abs (fnVal c0R c1R w cc cs al ce x - cubicTaylor c0R c1R w cc cs al ce m x)) S_pos_real.le
      dsimp only [m]; linarith
    have hst := hStepRange x hx_sub
    have hchkR : (floorS : ℝ) ≤ ((valP.1 : Int) : ℝ) -
        (remHi : ℝ) + (evalStepAt L (twoPowNat : Int) baseLo leTerms geTerms prev : ℝ) := by
      exact_mod_cast hchk
    linarith
  | cons q qs ih =>
    intro hap hgo hle_in hge_in hchk x hx
    simp only [checkSortedCovers.go, Bool.and_eq_true, decide_eq_true_eq] at hgo
    have hpq : prev < q := hgo.1
    have hgo_q : checkSortedCovers.go bC q qs = true := hgo.2
    simp only [verifyCheckPts, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hokP := hchk.1.1
    have hqc := hchk.1.2
    have hrec_chk := hchk.2
    have haq : aC ≤ q := hap.trans hpq.le
    have hle_in' : ∀ t ∈ leTerms, (t.1 : Int) * (L : Int) * (twoPowNat : Int) ≤ q ∨
        (t.1 : Int) * (L : Int) * (twoPowNat : Int) ∈ q :: qs := by
      intro t ht
      rcases hle_in t ht with h1 | h2
      · left; omega
      · rcases List.mem_cons.mp h2 with heq | hmem
        · left; omega
        · right; exact hmem
    have hge_in' : ∀ t ∈ geTerms, (t.1 : Int) * (L : Int) * (twoPowNat : Int) ≤ q ∨
        (t.1 : Int) * (L : Int) * (twoPowNat : Int) ∈ q :: qs := by
      intro t ht
      rcases hge_in t ht with h1 | h2
      · left; omega
      · rcases List.mem_cons.mp h2 with heq | hmem
        · left; omega
        · right; exact hmem
    by_cases hxq : (q : ℝ) / (denC : ℝ) ≤ x
    · exact ih q haq hgo_q hle_in' hge_in' hrec_chk x ⟨hxq, hx.2⟩
    · have hx_lt_q : x < (q : ℝ) / (denC : ℝ) := lt_of_not_ge hxq
      have hqb : q ≤ bC := (checkSortedCovers_go_bd bC q qs hgo_q q (by simp)).2
      have hx_sub : x ∈ Set.Icc ((aC : ℝ) / (denC : ℝ)) ((bC : ℝ) / (denC : ℝ)) := by
        refine ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hap) hdenR_pos.le) hx.1, hx.2⟩
      by_cases hxp : x = (prev : ℝ) / (denC : ℝ)
      · let dxNum := prev * (twoPowNat : Int) - mNum * (denC : Int)
        let dxDen := denC * twoPowNat
        have hdxD : 0 < dxDen := by positivity
        have hdx_eq : x - m = (dxNum : ℝ) / dxDen := by
          rw [hxp]
          simp only [m, dxNum, dxDen]
          have h1 : (twoPowNat : ℝ) ≠ 0 := by positivity
          have h2 : (denC : ℝ) ≠ 0 := hdenR_pos.ne'
          push_cast; field_simp [h1, h2]
        have hdxm := hdx_eq ▸ ivRat_mem (num := dxNum) (den := dxDen) hdxD
        have hdx2m := by simpa [sq] using ivMul_mem hdxm hdxm
        have hdx3m := by simpa [pow_succ] using ivMul_mem hdx2m hdxm
        have hval := ivAdd_mem hf0 (ivAdd_mem (ivMul_mem hf1 hdxm)
          (ivAdd_mem (ivScaleRat_mem 1 (by norm_num : 0 < 2) (ivMul_mem hf2 hdx2m))
            (ivScaleRat_mem 1 (by norm_num : 0 < 6) (ivMul_mem hf3 hdx3m))))
        have hT_eq : fnVal c0R c1R w cc cs al ce m +
            (fnD1 c1R w cc cs al ce m * (x - m) +
             (1 / 2 * (fnD2 w cc cs al ce m * (x - m) ^ 2) +
              1 / 6 * (fnD3 w cc cs al ce m * (x - m) ^ 3))) =
            cubicTaylor c0R c1R w cc cs al ce m x := by
          simp only [cubicTaylor]; ring
        let dxIV := ivRat dxNum dxDen
        let valP := ivAdd f0 (ivAdd (ivMul f1 dxIV)
          (ivAdd (ivScaleRat 1 2 (ivMul f2 (ivMul dxIV dxIV)))
            (ivScaleRat 1 6 (ivMul f3 (ivMul (ivMul dxIV dxIV) dxIV)))))
        have hval_lo : ((valP.1 : Int) : ℝ) ≤
            cubicTaylor c0R c1R w cc cs al ce m x * (S_INT : ℝ) := by
          convert hval.1 using 2
          simp only [cubicTaylor, m]; ring
        have hstep_at : (evalStepAt L (twoPowNat : Int) baseLo leTerms geTerms prev : ℝ) =
            (baseLo : ℝ) + stepIntLeReal L x leTerms + stepIntGeReal L x geTerms := by
          unfold evalStepAt
          have h1 := stepLe_foldl_eq L twoPowNat hxp htp leTerms baseLo
          have h2 := stepGe_foldl_eq L twoPowNat hxp htp geTerms
            (leTerms.foldl (fun acc (m6, cf) =>
              let bpC : Int := (m6 : Int) * (L : Int) * (twoPowNat : Int)
              if prev ≤ bpC then acc + cf.1 else acc) baseLo)
          rw [h2, h1]
        have hrem : -(remHi : ℝ) ≤ (fnVal c0R c1R w cc cs al ce x - cubicTaylor c0R c1R w cc cs al ce m x) * (S_INT : ℝ) := by
          have h0 := hRemRange x hx_sub
          have h1 := mul_le_mul_of_nonneg_right (neg_le_abs (fnVal c0R c1R w cc cs al ce x - cubicTaylor c0R c1R w cc cs al ce m x)) S_pos_real.le
          dsimp only [m]; linarith
        have hst := hStepRange x hx_sub
        have hchkR : (floorS : ℝ) ≤ ((valP.1 : Int) : ℝ) -
            (remHi : ℝ) + (evalStepAt L (twoPowNat : Int) baseLo leTerms geTerms prev : ℝ) := by
          exact_mod_cast hokP
        linarith
      · have hp_lt_x : (prev : ℝ) / (denC : ℝ) < x := lt_of_le_of_ne hx.1 (Ne.symm hxp)
        have hq_bd : ∀ bp : Int, bp ∈ q :: qs → q ≤ bp := fun bp hbp =>
          (checkSortedCovers_go_bd bC q qs hgo_q bp hbp).1
        have hle_no : ∀ t ∈ leTerms,
            (t.1 : Int) * (L : Int) * (twoPowNat : Int) ≤ prev ∨
            q ≤ (t.1 : Int) * (L : Int) * (twoPowNat : Int) := by
          intro t ht
          rcases hle_in t ht with h1 | h2
          · exact Or.inl h1
          · rcases List.mem_cons.mp h2 with heq | hmem
            · exact Or.inl (le_of_eq heq)
            · exact Or.inr (hq_bd _ hmem)
        have hge_no : ∀ t ∈ geTerms,
            (t.1 : Int) * (L : Int) * (twoPowNat : Int) ≤ prev ∨
            q ≤ (t.1 : Int) * (L : Int) * (twoPowNat : Int) := by
          intro t ht
          rcases hge_in t ht with h1 | h2
          · exact Or.inl h1
          · rcases List.mem_cons.mp h2 with heq | hmem
            · exact Or.inl (le_of_eq heq)
            · exact Or.inr (hq_bd _ hmem)
        have hopen_eq : (evalStepOpenMid L (twoPowNat : Int) baseLo leTerms geTerms prev q : ℝ) =
            (baseLo : ℝ) + stepIntLeReal L x leTerms + stepIntGeReal L x geTerms := by
          unfold evalStepOpenMid
          have h1 := stepLe_foldl_open_eq L twoPowNat htp hp_lt_x hx_lt_q leTerms hle_no baseLo
          have h2 := stepGe_foldl_open_eq L twoPowNat htp hp_lt_x hx_lt_q geTerms hge_no
            (leTerms.foldl (fun acc (m6, cf) =>
              let bpC : Int := (m6 : Int) * (L : Int) * (twoPowNat : Int)
              if prev + q < 2 * bpC then acc + cf.1 else acc) baseLo)
          rw [h2, h1]
        have hqc_bnd := checkQuadCubic_sound hf0 hf1 hf2 hf3 htp hdenC_pos hdenC_pos hqc
          hp_lt_x.le hx_lt_q.le
        change (floorS : ℝ) + (remHi : ℝ) -
            ((evalStepOpenMid L (twoPowNat : Int) baseLo leTerms geTerms prev q : Int) : ℝ) ≤
            cubicTaylor c0R c1R w cc cs al ce m x * (S_INT : ℝ) at hqc_bnd
        have hrem : -(remHi : ℝ) ≤ (fnVal c0R c1R w cc cs al ce x - cubicTaylor c0R c1R w cc cs al ce m x) * (S_INT : ℝ) := by
          have h0 := hRemRange x hx_sub
          have h1 := mul_le_mul_of_nonneg_right (neg_le_abs (fnVal c0R c1R w cc cs al ce x - cubicTaylor c0R c1R w cc cs al ce m x)) S_pos_real.le
          dsimp only [m]; linarith
        have hst := hStepRange x hx_sub
        linarith

private lemma nat_pow2_succ (n : Nat) : Nat.pow 2 (n + 1) = 2 * Nat.pow 2 n := by
  change 2 ^ (n + 1) = 2 * 2 ^ n
  rw [pow_succ, mul_comm]

/-- Top-level soundness theorem for `verifyTree1D`: if the Boolean checker returns
`true` and all hypotheses on `TrigTree`, coefficients, and step terms hold, then
`floorS ≤ (fnVal x + stepR x) * S` everywhere on `[2k * L / 2^(d+1), (2k+2) * L / 2^(d+1)]`. -/
lemma verifyTree1D_sound
    {w al : List ℝ} {wIV w2IV w3IV alIV al2IV al3IV : List IV}
    {al4Hi : List Int} {stepExpAbs : List (List Int)}
    {c0I c1I : IV} {c0R c1R : ℝ}
    {cc cs ce : List ℝ} {ccIV csIV ceIV : List IV}
    {trigD4Int : Int} {L : Nat} {floorS : Int}
    {stepR : ℝ → ℝ}
    (hL : 0 < L)
    (hw : List.Forall₂ IV.Mem wIV w)
    (hw2 : List.Forall₂ (fun iv wi => iv.Mem (wi ^ 2)) w2IV w)
    (hw3 : List.Forall₂ (fun iv wi => iv.Mem (wi ^ 3)) w3IV w)
    (hal1 : List.Forall₂ IV.Mem alIV al)
    (hal2 : List.Forall₂ (fun iv ai => iv.Mem (ai ^ 2)) al2IV al)
    (hal3 : List.Forall₂ (fun iv ai => iv.Mem (ai ^ 3)) al3IV al)
    (hal4 : List.Forall₂ (fun (hi : Int) (ai : ℝ) => ai ^ 4 * (S_INT : ℝ) ≤ (hi : ℝ) ∧ 0 ≤ hi) al4Hi al)
    (hc0 : c0I.Mem c0R) (hc1 : c1I.Mem c1R)
    (hcc : List.Forall₂ IV.Mem ccIV cc) (hcs : List.Forall₂ IV.Mem csIV cs)
    (hce : List.Forall₂ IV.Mem ceIV ce)
    (htrigD4 : ∀ t : ℝ, |trigD4 t w cc cs| * (S_INT : ℝ) ≤ (trigD4Int : ℝ))
    {tt : TrigTree} {t1d : Tree1D} {d k : Nat} {baseLo : Int}
    {leTerms geTerms : List (Nat × IV)}
    (htt : TrigTreeValid L w al stepExpAbs tt d k)
    (hle_bd : ∀ t ∈ leTerms,
      2 * (k : Int) * 600 ≤ (t.1 : Int) * (Nat.pow 2 (d + 1) : Nat) ∧
      (t.1 : Int) * (Nat.pow 2 (d + 1) : Nat) ≤ (2 * (k : Int) + 2) * 600)
    (hge_bd : ∀ t ∈ geTerms,
      2 * (k : Int) * 600 ≤ (t.1 : Int) * (Nat.pow 2 (d + 1) : Nat) ∧
      (t.1 : Int) * (Nat.pow 2 (d + 1) : Nat) ≤ (2 * (k : Int) + 2) * 600)
    (hStep : ∀ x ∈ Set.Icc
        (((2 * (k : Int)) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ))
        (((2 * (k : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)),
      (baseLo : ℝ) + stepIntLeReal L x leTerms + stepIntGeReal L x geTerms ≤
        stepR x * (S_INT : ℝ))
    (hchk : verifyTree1D wIV w2IV w3IV alIV al2IV al3IV al4Hi stepExpAbs
      c0I c1I (mkNzCos 0 ccIV csIV) (mkNzExp 0 ceIV) trigD4Int L floorS
      leTerms geTerms t1d tt d k baseLo = true) :
    ∀ x ∈ Set.Icc
        (((2 * (k : Int)) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ))
        (((2 * (k : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)),
      (floorS : ℝ) ≤ (fnVal c0R c1R w cc cs al ce x + stepR x) * (S_INT : ℝ) := by
  induction t1d generalizing tt d k baseLo leTerms geTerms with
  | node l r ihl ihr =>
    cases tt with
    | empty => simp [verifyTree1D] at hchk
    | branch vo tl tr =>
      simp only [verifyTree1D, Bool.and_eq_true] at hchk
      rcases htt with ⟨_, httL, httR⟩
      let twoPowNat := Nat.pow 2 (d + 1)
      let twoPow : Int := (twoPowNat : Int)
      have htp_pos : (0 : Int) < twoPow := by
        dsimp only [twoPow, twoPowNat]
        exact_mod_cast Nat.pow_pos (by norm_num : 0 < 2)
      let a600 : Int := 2 * (k : Int) * 600
      let m600 : Int := (2 * (k : Int) + 1) * 600
      let b600 : Int := (2 * (k : Int) + 2) * 600
      have hspL := splitLe_preserves L hL twoPow htp_pos a600 m600 b600 leTerms baseLo baseLo [] []
      let spl := splitLeTerms twoPow a600 m600 b600 baseLo baseLo [] [] leTerms
      have hspG := splitGe_preserves L hL twoPow htp_pos a600 m600 b600 geTerms spl.1 spl.2.1 [] []
      let spg := splitGeTerms twoPow a600 m600 b600 spl.1 spl.2.1 [] [] geTerms
      have hp2N : Nat.pow 2 (d + 2) = 2 * twoPowNat := nat_pow2_succ (d + 1)
      have hp2 : (Nat.pow 2 (d + 2) : Int) = 2 * twoPow := by
        dsimp only [twoPow]
        rw [hp2N]; push_cast; rfl
      have hle_L : ∀ t ∈ spl.2.2.1,
          2 * ((2 * k : Nat) : Int) * 600 ≤ (t.1 : Int) * (Nat.pow 2 (d + 2) : Nat) ∧
          (t.1 : Int) * (Nat.pow 2 (d + 2) : Nat) ≤ (2 * ((2 * k : Nat) : Int) + 2) * 600 := by
        intro t ht
        rcases hspL.1 t ht with hnil | hbd
        · simp at hnil
        · have htmul : (t.1 : Int) * (Nat.pow 2 (d + 2) : Nat) = 2 * ((t.1 : Int) * twoPow) := by
            rw [hp2]; ring
          rw [htmul]
          dsimp only [a600, m600] at hbd
          push_cast at *; omega
      have hle_R : ∀ t ∈ spl.2.2.2,
          2 * ((2 * k + 1 : Nat) : Int) * 600 ≤ (t.1 : Int) * (Nat.pow 2 (d + 2) : Nat) ∧
          (t.1 : Int) * (Nat.pow 2 (d + 2) : Nat) ≤ (2 * ((2 * k + 1 : Nat) : Int) + 2) * 600 := by
        intro t ht
        rcases hspL.2.1 t ht with hnil | hbd
        · simp at hnil
        · have htmul : (t.1 : Int) * (Nat.pow 2 (d + 2) : Nat) = 2 * ((t.1 : Int) * twoPow) := by
            rw [hp2]; ring
          rw [htmul]
          dsimp only [m600, b600] at hbd
          push_cast at *; omega
      have hge_L : ∀ t ∈ spg.2.2.1,
          2 * ((2 * k : Nat) : Int) * 600 ≤ (t.1 : Int) * (Nat.pow 2 (d + 2) : Nat) ∧
          (t.1 : Int) * (Nat.pow 2 (d + 2) : Nat) ≤ (2 * ((2 * k : Nat) : Int) + 2) * 600 := by
        intro t ht
        rcases hspG.1 t ht with hnil | hbd
        · simp at hnil
        · have htmul : (t.1 : Int) * (Nat.pow 2 (d + 2) : Nat) = 2 * ((t.1 : Int) * twoPow) := by
            rw [hp2]; ring
          rw [htmul]
          dsimp only [a600, m600] at hbd
          push_cast at *; omega
      have hge_R : ∀ t ∈ spg.2.2.2,
          2 * ((2 * k + 1 : Nat) : Int) * 600 ≤ (t.1 : Int) * (Nat.pow 2 (d + 2) : Nat) ∧
          (t.1 : Int) * (Nat.pow 2 (d + 2) : Nat) ≤ (2 * ((2 * k + 1 : Nat) : Int) + 2) * 600 := by
        intro t ht
        rcases hspG.2.1 t ht with hnil | hbd
        · simp at hnil
        · have htmul : (t.1 : Int) * (Nat.pow 2 (d + 2) : Nat) = 2 * ((t.1 : Int) * twoPow) := by
            rw [hp2]; ring
          rw [htmul]
          dsimp only [m600, b600] at hbd
          push_cast at *; omega
      have htpR_pos : (0 : ℝ) < (twoPow : ℝ) := by exact_mod_cast htp_pos
      have hp2R : ((Nat.pow 2 (d + 2) : Nat) : ℝ) = 2 * (twoPow : ℝ) := by
        rw [hp2N]; dsimp only [twoPow, twoPowNat]; push_cast; ring
      have hSubL : ∀ x ∈ Set.Icc
          (((2 * ((2 * k : Nat) : Int)) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 2) : Nat) : ℝ))
          (((2 * ((2 * k : Nat) : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 2) : Nat) : ℝ)),
          (spg.1 : ℝ) + stepIntLeReal L x spl.2.2.1 + stepIntGeReal L x spg.2.2.1 ≤
            stepR x * (S_INT : ℝ) := by
        intro x hx
        have hax : (a600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) ≤ x := by
          have : (a600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) =
              ((2 * ((2 * k : Nat) : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 2) : Nat) : ℝ)) := by
            rw [hp2R]; dsimp only [a600]; push_cast; field_simp [htpR_pos.ne']
          linarith [hx.1]
        have hmx : x ≤ (m600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) := by
          have : (m600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) =
              (((2 * ((2 * k : Nat) : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 2) : Nat) : ℝ)) := by
            rw [hp2R]; dsimp only [m600]; push_cast; field_simp [htpR_pos.ne']
          linarith [hx.2]
        have hxP : x ∈ Set.Icc
            (((2 * (k : Int)) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ))
            (((2 * (k : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)) := by
          refine ⟨by
            have : (a600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) =
                ((2 * (k : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)) := by
              simp only [a600, twoPow, twoPowNat]; push_cast; field_simp [htpR_pos.ne']
            linarith,
            hmx.trans (by
              have hmb : (m600 : ℝ) ≤ (b600 : ℝ) := by exact_mod_cast (by omega : m600 ≤ b600)
              have h1 : (m600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) ≤
                  (b600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmb (by positivity)) (by positivity)
              have h2 : (b600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) =
                  (((2 * (k : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)) := by
                simp only [b600, twoPow, twoPowNat]; push_cast; field_simp [htpR_pos.ne']
              linarith)⟩
        have heq1 := hspL.2.2.1 x hax hmx
        have heq2 := hspG.2.2.1 x hax hmx
        simp only [stepIntLeReal, stepIntGeReal, add_zero] at heq1 heq2
        have hstep := hStep x hxP
        linarith
      have hSubR : ∀ x ∈ Set.Icc
          (((2 * ((2 * k + 1 : Nat) : Int)) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 2) : Nat) : ℝ))
          (((2 * ((2 * k + 1 : Nat) : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 2) : Nat) : ℝ)),
          (spg.2.1 : ℝ) + stepIntLeReal L x spl.2.2.2 + stepIntGeReal L x spg.2.2.2 ≤
            stepR x * (S_INT : ℝ) := by
        intro x hx
        have hmx : (m600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) ≤ x := by
          have : (m600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) =
              ((2 * ((2 * k + 1 : Nat) : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 2) : Nat) : ℝ)) := by
            rw [hp2R]; dsimp only [m600]; push_cast; field_simp [htpR_pos.ne']
          linarith [hx.1]
        have hbx : x ≤ (b600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) := by
          have : (b600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) =
              (((2 * ((2 * k + 1 : Nat) : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 2) : Nat) : ℝ)) := by
            rw [hp2R]; dsimp only [b600]; push_cast; field_simp [htpR_pos.ne']; ring
          linarith [hx.2]
        have hxP : x ∈ Set.Icc
            (((2 * (k : Int)) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ))
            (((2 * (k : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)) := by
          refine ⟨le_trans (by
            have ham : (a600 : ℝ) ≤ (m600 : ℝ) := by exact_mod_cast (by omega : a600 ≤ m600)
            have h1 : (a600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) ≤
                (m600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ham (by positivity)) (by positivity)
            have h2 : (a600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) =
                ((2 * (k : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)) := by
              simp only [a600, twoPow, twoPowNat]; push_cast; field_simp [htpR_pos.ne']
            linarith) hmx,
            by
              have : (b600 : ℝ) * (L : ℝ) / (600 * (twoPow : ℝ)) =
                  (((2 * (k : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)) := by
                simp only [b600, twoPow, twoPowNat]; push_cast; field_simp [htpR_pos.ne']
              linarith⟩
        have heq1 := hspL.2.2.2 x hmx hbx
        have heq2 := hspG.2.2.2 x hmx hbx
        simp only [stepIntLeReal, stepIntGeReal, add_zero] at heq1 heq2
        have hstep := hStep x hxP
        linarith
      have hresL := ihl httL hle_L hge_L hSubL hchk.1
      have hresR := ihr httR hle_R hge_R hSubR hchk.2
      intro x hx
      let mid : ℝ := ((2 * (k : Int) + 1 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)
      by_cases hxm : x ≤ mid
      · refine hresL x ⟨?_, ?_⟩
        · have heq : ((2 * ((2 * k : Nat) : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 2) : Nat) : ℝ)) =
              ((2 * (k : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)) := by
            rw [hp2R]; dsimp only [twoPow, twoPowNat]; push_cast; field_simp [htpR_pos.ne']
          linarith [hx.1]
        · have heq : (((2 * ((2 * k : Nat) : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 2) : Nat) : ℝ)) = mid := by
            rw [hp2R]; dsimp only [mid, twoPow, twoPowNat]; push_cast; field_simp [htpR_pos.ne']
          linarith
      · have hmx : mid ≤ x := le_of_not_ge hxm
        refine hresR x ⟨?_, ?_⟩
        · have heq : ((2 * ((2 * k + 1 : Nat) : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 2) : Nat) : ℝ)) = mid := by
            rw [hp2R]; dsimp only [mid, twoPow, twoPowNat]; push_cast; field_simp [htpR_pos.ne']
          linarith
        · have heq : (((2 * ((2 * k + 1 : Nat) : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 2) : Nat) : ℝ)) =
              (((2 * (k : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)) := by
            rw [hp2R]; dsimp only [twoPow, twoPowNat]; push_cast; field_simp [htpR_pos.ne']; ring
          linarith [hx.2]
  | leaf splitBp =>
    cases tt with
    | empty =>
      cases splitBp <;> simp [verifyTree1D] at hchk
    | branch vo _ _ =>
      cases vo with
      | none =>
        cases splitBp <;> simp [verifyTree1D] at hchk
      | some tn =>
        rcases htt with ⟨htn, _, _⟩
        rcases htn with ⟨htn_cs, htn_sn, htn_ex, hst_ex⟩
        let twoPowNat := Nat.pow 2 (d + 1)
        let twoPow : Int := (twoPowNat : Int)
        have htp_pos : 0 < twoPowNat := Nat.pow_pos (by norm_num : 0 < 2)
        let mNum : Int := (2 * (k : Int) + 1) * (L : Int)
        let aNum : Int := 2 * (k : Int) * (L : Int)
        let bNum : Int := (2 * (k : Int) + 2) * (L : Int)
        let m : ℝ := (mNum : ℝ) / twoPowNat
        let r : ℝ := (L : ℝ) / twoPowNat
        have hr_nn : 0 ≤ r := by positivity
        have hm_eq : m = ((2 * k + 1) * L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ) := by
          dsimp only [m, mNum, twoPowNat]; push_cast; rfl
        have hr_eq : r = (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ) := rfl
        have htn_cs' : List.Forall₂ (fun iv wi => iv.Mem (Real.cos (wi * m))) tn.cs w := by
          rw [hm_eq]; exact htn_cs
        have htn_sn' : List.Forall₂ (fun iv wi => iv.Mem (Real.sin (wi * m))) tn.sn w := by
          rw [hm_eq]; exact htn_sn
        have htn_ex' : List.Forall₂ (fun iv ai => iv.Mem (Real.exp (ai * m)) ∧ 0 ≤ iv.2) tn.ex al := by
          rw [hm_eq]; exact htn_ex
        have hst_ex' : List.Forall₂ (fun (sHi : Int) (ai : ℝ) => Real.exp (|ai| * r) * (S_INT : ℝ) ≤ (sHi : ℝ) ∧ 0 ≤ sHi)
            (listGetD [] stepExpAbs d) al := by
          rw [hr_eq]; exact hst_ex
        let mIV := ivRat mNum twoPowNat
        have hmIV : mIV.Mem m := ivRat_mem htp_pos
        have hinit0 : (ivAdd c0I (ivMul c1I mIV)).Mem (c0R + c1R * m) :=
          ivAdd_mem hc0 (ivMul_mem hc1 hmIV)
        have htw := evalTrigWalk_sound (idx := 0) htn_cs' htn_sn' hw hw2 hw3 hcc hcs
          hinit0 hc1 zIV_mem zIV_mem
        let ta := evalTrigWalk tn.cs tn.sn wIV w2IV w3IV 0 (mkNzCos 0 ccIV csIV)
          (ivAdd c0I (ivMul c1I mIV)) c1I zIV zIV
        have hew := evalExpWalk_sound (idx := 0) hr_nn htn_ex' hal1 hal2 hal3 hal4 hst_ex' hce
          htw.1 htw.2.1 htw.2.2.1 htw.2.2.2 (expD4I := (0 : Int)) (expD4R := (0 : ℝ))
          (hd4_rel := by norm_num)
        let resE := evalExpWalk tn.ex alIV al2IV al3IV al4Hi (listGetD [] stepExpAbs d) 0
          (mkNzExp 0 ceIV) ta.1 ta.2.1 ta.2.2.1 ta.2.2.2 0
        have hf0 : resE.1.Mem (fnVal c0R c1R w cc cs al ce m) := by
          simpa [fnVal, add_assoc] using hew.1
        have hf1 : resE.2.1.Mem (fnD1 c1R w cc cs al ce m) := by
          simpa [fnD1, add_assoc] using hew.2.1
        have hf2 : resE.2.2.1.Mem (fnD2 w cc cs al ce m) := by
          simpa [fnD2, zero_add] using hew.2.2.1
        have hf3 : resE.2.2.2.1.Mem (fnD3 w cc cs al ce m) := by
          simpa [fnD3, zero_add] using hew.2.2.2.1
        let aReal : ℝ := (aNum : ℝ) / twoPowNat
        let bReal : ℝ := (bNum : ℝ) / twoPowNat
        have haReal_eq : aReal = (((2 * (k : Int)) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)) := by
          simp only [aReal, aNum]; push_cast; rfl
        have hbReal_eq : bReal = (((2 * (k : Int) + 2 : Int) : ℝ) * (L : ℝ) / ((Nat.pow 2 (d + 1) : Nat) : ℝ)) := by
          simp only [bReal, bNum]; push_cast; rfl
        have hm_mem : m ∈ Set.Icc aReal bReal := by
          simp only [m, aReal, bReal, mNum, aNum, bNum, Set.mem_Icc]
          constructor <;> refine div_le_div_of_nonneg_right ?_ (by positivity) <;>
            · push_cast; nlinarith [show (0 : ℝ) ≤ L by positivity]
        let rPow := Nat.pow twoPowNat 4 * 24
        let lPow : Int := (Nat.pow L 4 : Nat)
        let d4 := trigD4Int + resE.2.2.2.2
        let remHi := ceilDiv (lPow * d4) (rPow : Int)
        have hRemBound : ∀ x ∈ Set.Icc aReal bReal,
            |fnVal c0R c1R w cc cs al ce x - cubicTaylor c0R c1R w cc cs al ce m x| * (S_INT : ℝ) ≤
              (remHi : ℝ) := by
          intro x hx
          have htm_bd : ∀ t ∈ Set.Icc aReal bReal, |t - m| ≤ r := by
            intro t ht
            rw [abs_le]
            simp only [m, aReal, bReal, r, mNum, aNum, bNum] at ht ⊢
            constructor
            · have hma : ((mNum : ℝ) - (L : ℝ)) / twoPowNat = (aNum : ℝ) / twoPowNat := by
                simp only [mNum, aNum]; push_cast; ring
              have ht1 := ht.1
              rw [sub_div] at hma
              linarith
            · have hmb : ((mNum : ℝ) + (L : ℝ)) / twoPowNat = (bNum : ℝ) / twoPowNat := by
                simp only [mNum, bNum]; push_cast; ring
              have ht2 := ht.2
              rw [add_div] at hmb
              linarith
          have hD4 : ∀ t ∈ Set.Icc aReal bReal,
              |fnD4 w cc cs al ce t| ≤ (d4 : ℝ) / (S_INT : ℝ) := by
            intro t ht
            have he4 := hew.2.2.2.2 t (htm_bd t ht)
            simp only [add_zero] at he4
            have ht4 := htrigD4 t
            have htri : |fnD4 w cc cs al ce t| * (S_INT : ℝ) ≤ (d4 : ℝ) := by
              have h1 : |fnD4 w cc cs al ce t| ≤ |trigD4 t w cc cs| + |expD4 t al ce| := by
                simpa [fnD4] using abs_add_le _ _
              have h2 := mul_le_mul_of_nonneg_right h1 S_pos_real.le
              push_cast [d4]
              linarith
            exact (le_div_iff₀ S_pos_real).mpr htri
          have htay := cubic_taylor_remainder c0R c1R w cc cs al ce hm_mem hx hD4
          have hxm_r4 : |x - m| ^ 4 ≤ r ^ 4 :=
            pow_le_pow_left₀ (abs_nonneg _) (htm_bd x hx) 4
          have hd4_nn : 0 ≤ (d4 : ℝ) / (S_INT : ℝ) :=
            le_trans (abs_nonneg _) (hD4 m hm_mem)
          have hrPow_pos_nat : 0 < rPow := Nat.mul_pos (Nat.pow_pos htp_pos) (by norm_num : 0 < 24)
          have hrPow_pos : (0 : ℝ) < (rPow : ℝ) := by exact_mod_cast hrPow_pos_nat
          have hr4_div : r ^ 4 / 24 = (lPow : ℝ) / (rPow : ℝ) := by
            have hlP : (lPow : ℝ) = (L : ℝ) ^ 4 := by
              dsimp only [lPow]; change ((L ^ 4 : Nat) : ℝ) = _; push_cast; rfl
            have hrP : (rPow : ℝ) = (twoPowNat : ℝ) ^ 4 * 24 := by
              dsimp only [rPow]; change ((twoPowNat ^ 4 * 24 : Nat) : ℝ) = _; push_cast; rfl
            rw [hlP, hrP]
            dsimp only [r]
            have htpR : (twoPowNat : ℝ) ≠ 0 := by exact_mod_cast htp_pos.ne'
            field_simp [htpR]
          have hceil : (lPow * d4 : ℝ) ≤ (remHi : ℝ) * (rPow : ℝ) := by
            exact_mod_cast le_ceilDiv_mul (by exact_mod_cast hrPow_pos_nat : (0 : Int) < (rPow : Int))
          calc
            |fnVal c0R c1R w cc cs al ce x - cubicTaylor c0R c1R w cc cs al ce m x| * (S_INT : ℝ)
              ≤ ((d4 : ℝ) / (S_INT : ℝ) * |x - m| ^ 4 / 24) * (S_INT : ℝ) :=
                mul_le_mul_of_nonneg_right htay S_pos_real.le
            _ ≤ ((d4 : ℝ) / (S_INT : ℝ) * r ^ 4 / 24) * (S_INT : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxm_r4 hd4_nn) (by norm_num))
                  S_pos_real.le
            _ = (d4 : ℝ) * (r ^ 4 / 24) := by
                have := S_pos_real.ne'; field_simp
            _ = (lPow : ℝ) * (d4 : ℝ) / (rPow : ℝ) := by rw [hr4_div]; ring
            _ ≤ (remHi : ℝ) := by
                rw [div_le_iff₀ hrPow_pos]; simpa using hceil
        cases splitBp with
        | false =>
          dsimp only [verifyTree1D] at hchk
          intro x hx
          have hx_ab : x ∈ Set.Icc aReal bReal := by
            rw [haReal_eq, hbReal_eq]; exact hx
          let remMin := leTerms.foldl (fun acc (_, cf) => acc + min 0 cf.1) 0 +
                        geTerms.foldl (fun acc (_, cf) => acc + min 0 cf.1) 0
          have hqc := checkQuadCubic_sound hf0 hf1 hf2 hf3 htp_pos htp_pos htp_pos hchk hx_ab.1 hx_ab.2
          have hT_eq : (fnVal c0R c1R w cc cs al ce m +
              fnD1 c1R w cc cs al ce m * (x - m) +
              fnD2 w cc cs al ce m / 2 * (x - m) ^ 2 +
              fnD3 w cc cs al ce m / 6 * (x - m) ^ 3) =
              cubicTaylor c0R c1R w cc cs al ce m x := rfl
          change (floorS : ℝ) + (remHi : ℝ) - ((baseLo + remMin : Int) : ℝ) ≤
              cubicTaylor c0R c1R w cc cs al ce m x * (S_INT : ℝ) at hqc
          have hrem : -(remHi : ℝ) ≤ (fnVal c0R c1R w cc cs al ce x - cubicTaylor c0R c1R w cc cs al ce m x) * (S_INT : ℝ) := by
            have h0 := hRemBound x hx_ab
            have h1 := mul_le_mul_of_nonneg_right (neg_le_abs (fnVal c0R c1R w cc cs al ce x - cubicTaylor c0R c1R w cc cs al ce m x)) S_pos_real.le
            linarith
          have hst_le := stepIntLeReal_foldl_min L x leTerms 0
          have hst_ge := stepIntGeReal_foldl_min L x geTerms 0
          have hst_tot : ((baseLo + remMin : Int) : ℝ) ≤
              (baseLo : ℝ) + stepIntLeReal L x leTerms + stepIntGeReal L x geTerms := by
            simp only [remMin]; push_cast at *; linarith
          have hStep' := hStep x hx
          linarith
        | true =>
          dsimp only [verifyTree1D] at hchk
          rcases Bool.and_eq_true _ _ |>.mp hchk with ⟨hsc_all, hpts⟩
          rcases Bool.and_eq_true _ _ |>.mp hsc_all with ⟨hsc, hall⟩
          let denC := 600 * twoPowNat
          let aC := aNum * 600
          let bC := bNum * 600
          let rawBps : List Int := aC :: bC ::
            (leTerms.map (fun (t : Nat × IV) => (t.1 : Int) * (L : Int) * twoPow)) ++
            (geTerms.map (fun (t : Nat × IV) => (t.1 : Int) * (L : Int) * twoPow))
          let bps := rawBps.foldl
            (fun acc x => if aC ≤ x && x ≤ bC then insSorted x acc else acc) []
          cases hbps : bps with
          | nil =>
            dsimp only [bps, rawBps, aC, bC, aNum, bNum, twoPow, twoPowNat] at hbps
            rw [hbps] at hsc; simp [checkSortedCovers] at hsc
          | cons prev rest =>
            dsimp only [bps, rawBps, aC, bC, aNum, bNum, twoPow, twoPowNat] at hbps
            rw [hbps] at hsc hall hpts
            change checkSortedCovers aC bC (prev :: rest) = true at hsc
            change allBpsIn aC bC L twoPow leTerms geTerms (prev :: rest) = true at hall
            simp only [checkSortedCovers, Bool.and_eq_true, beq_iff_eq] at hsc
            have hprev_eq : prev = aC := hsc.1
            subst hprev_eq
            have hall_le : ∀ t ∈ leTerms,
                (t.1 : Int) * (L : Int) * twoPow ∈ aC :: rest := by
              intro t ht
              have hbd := hle_bd t ht
              have hLpos : (0 : Int) < (L : Int) := by exact_mod_cast hL
              have hbp_ab : aC ≤ (t.1 : Int) * (L : Int) * twoPow ∧
                  (t.1 : Int) * (L : Int) * twoPow ≤ bC := by
                have h1 : aNum * 600 = 2 * (k : Int) * 600 * (L : Int) := by simp [aNum]; ring
                have h2 : bNum * 600 = (2 * (k : Int) + 2) * 600 * (L : Int) := by simp [bNum]; ring
                have h3 : (t.1 : Int) * (L : Int) * twoPow = ((t.1 : Int) * (twoPowNat : Int)) * (L : Int) := by
                  simp [twoPow]; ring
                simp only [aC, bC, h1, h2, h3]
                constructor <;> exact mul_le_mul_of_nonneg_right (by dsimp only [twoPowNat] at *; omega) hLpos.le
              simp only [allBpsIn, Bool.and_eq_true, List.all_eq_true] at hall
              have hmem := hall.1 t ht
              simp only [hbp_ab.1, hbp_ab.2, decide_true, and_self, ↓reduceIte,
                List.contains_iff_mem] at hmem
              exact hmem
            have hall_ge : ∀ t ∈ geTerms,
                (t.1 : Int) * (L : Int) * twoPow ∈ aC :: rest := by
              intro t ht
              have hbd := hge_bd t ht
              have hLpos : (0 : Int) < (L : Int) := by exact_mod_cast hL
              have hbp_ab : aC ≤ (t.1 : Int) * (L : Int) * twoPow ∧
                  (t.1 : Int) * (L : Int) * twoPow ≤ bC := by
                have h1 : aNum * 600 = 2 * (k : Int) * 600 * (L : Int) := by simp [aNum]; ring
                have h2 : bNum * 600 = (2 * (k : Int) + 2) * 600 * (L : Int) := by simp [bNum]; ring
                have h3 : (t.1 : Int) * (L : Int) * twoPow = ((t.1 : Int) * (twoPowNat : Int)) * (L : Int) := by
                  simp [twoPow]; ring
                simp only [aC, bC, h1, h2, h3]
                constructor <;> exact mul_le_mul_of_nonneg_right (by dsimp only [twoPowNat] at *; omega) hLpos.le
              simp only [allBpsIn, Bool.and_eq_true, List.all_eq_true] at hall
              have hmem := hall.2 t ht
              simp only [hbp_ab.1, hbp_ab.2, decide_true, and_self, ↓reduceIte,
                List.contains_iff_mem] at hmem
              exact hmem
            have haC_eq : (aC : ℝ) / ((600 * twoPowNat : Nat) : ℝ) = aReal := by
              simp only [aC, aReal]; push_cast; field_simp
            have hbC_eq : (bC : ℝ) / ((600 * twoPowNat : Nat) : ℝ) = bReal := by
              simp only [bC, bReal]; push_cast; field_simp
            have hRem' : ∀ x ∈ Set.Icc ((aC : ℝ) / ((600 * twoPowNat : Nat) : ℝ))
                ((bC : ℝ) / ((600 * twoPowNat : Nat) : ℝ)),
                |fnVal c0R c1R w cc cs al ce x - cubicTaylor c0R c1R w cc cs al ce m x| *
                  (S_INT : ℝ) ≤ (remHi : ℝ) := by
              intro x hx; apply hRemBound; rw [← haC_eq, ← hbC_eq]; exact hx
            have hStep' : ∀ x ∈ Set.Icc ((aC : ℝ) / ((600 * twoPowNat : Nat) : ℝ))
                ((bC : ℝ) / ((600 * twoPowNat : Nat) : ℝ)),
                (baseLo : ℝ) + stepIntLeReal L x leTerms + stepIntGeReal L x geTerms ≤
                  stepR x * (S_INT : ℝ) := by
              intro x hx
              apply hStep
              rw [← haReal_eq, ← hbReal_eq, ← haC_eq, ← hbC_eq]
              exact hx
            have hvs := verifyCheckPts_sound hL htp_pos hf0 hf1 hf2 hf3
              bC aC hRem' hStep' aC rest le_rfl hsc.2
              (fun t ht => Or.inr (hall_le t ht))
              (fun t ht => Or.inr (hall_ge t ht))
              hpts
            intro x hx
            apply hvs
            rw [haC_eq, hbC_eq, haReal_eq, hbReal_eq]
            exact hx

end Soundness

end Erdos791





