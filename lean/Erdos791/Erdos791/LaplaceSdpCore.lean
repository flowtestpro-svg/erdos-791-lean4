/-
  Erdős Problem #791 — Exact Rational Laplace-Fourier-SDP Certificate Core
  ========================================================================

  This module formalizes the core algebraic, analytic, and semidefinite programming
  soundness infrastructure for the upgraded Period-6, Horizon-72 rational Laplace-tilted
  Fourier-SDP dual certificate establishing:
    For every integer n ≥ 10,000,000 and every finite additive 2-basis A ⊆ {0, ..., n}
    covering {0, ..., n},
      1,000,000 * n ≤ 422,777 * |A|^2 + 9,780,000 * |A|.

  Key methodological components formalized herein:
  1. Universal dimension-independent zero-pivot-safe exact integer sum-of-squares (SOS)
     congruence positive semidefiniteness certification (`psd_congruence_quadForm_nonneg`),
     completely eliminating leading Sylvester-minor pivot assumptions.
  2. Exact rational stereographic rotation `zetaN` of period P = 6, rational Padé Laplace
     decay `rhoN(n) = (8n - 5)/(8n + 5)` (corresponding to tilt parameter λ = 5/4),
     truncated factorial Taylor remainder bounds, and the R = 72 Laplace integral table.
  3. Degree-12 discrete-derivative Fejér-Riesz-Lukács trigonometric lower envelope `funcE`
     certified via 32 outward-rounded integer interval-box anchors (`rho_mul_funcE_le_one`).
  4. Hybrid dual frequency chain combining adaptive Pythagorean dual-cone inequalities,
     3×3 Gram-matrix PSD blocks (keeping `L_r^2` distinct from `|L_r|^2`), leaf-paired
     finite-error retention (`K_min = 4472`), and inductive phase-cone partition coverage.

  ------------------------------------------------------------------------
  Attribution & License Notice for Adapted Algebraic / Fejér-Riesz SOS Primitives:

  Portions of the Gaussian rational (`Qi`), polynomial interval arithmetic, and 1D
  Fejér-Riesz-Lukács trigonometric arc checker primitives are adapted and generalized
  from the open-source Lean 4 formalization by Micael Zaretsky under the MIT License:

  MIT License

  Copyright (c) 2026 Micael Zaretsky

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the "Software"), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.
  ------------------------------------------------------------------------
-/

namespace Erdos791.LaplaceSdp

/-! ## Section 1: Exact Rational (`Rat`) & Gaussian Rational (`Qi`) Algebra -/

theorem intCast_nonneg {a : Int} (h : (0 : Int) ≤ a) : (0 : Rat) ≤ (a : Rat) := by
  have h0 : ((0 : Int) : Rat) = (0 : Rat) := rfl
  rw [← h0]
  exact Rat.intCast_le_intCast.mpr h

theorem intCast_pos {a : Int} (h : (0 : Int) < a) : (0 : Rat) < (a : Rat) := by
  have hle : (1 : Int) ≤ a := by omega
  have h1 : ((1 : Int) : Rat) ≤ (a : Rat) := Rat.intCast_le_intCast.mpr hle
  have h01 : (0 : Rat) < ((1 : Int) : Rat) := by decide
  grind

theorem natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  have h : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
  have heq : ((Int.ofNat n) : Rat) = (n : Rat) := rfl
  rw [← heq]
  exact intCast_nonneg h

theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  have h : (0 : Int) < Int.ofNat n := Int.ofNat_lt.mpr hn
  have heq : ((Int.ofNat n) : Rat) = (n : Rat) := rfl
  rw [← heq]
  exact intCast_pos h

theorem natCast_le_natCast {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have hi : Int.ofNat a ≤ Int.ofNat b := Int.ofNat_le.mpr h
  exact Rat.intCast_le_intCast.mpr hi

theorem natCast_le_of_rat_le {a b : Nat} (h : (a : Rat) ≤ (b : Rat)) : a ≤ b := by
  have hi : Int.ofNat a ≤ Int.ofNat b := Rat.intCast_le_intCast.mp h
  exact Int.ofNat_le.mp hi

theorem natCast_succ_rat (n : Nat) : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
  have h1 : ((n + 1 : Nat) : Rat) = ((Int.ofNat (n + 1)) : Rat) := rfl
  have h2 : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
  rw [h1, h2, Rat.intCast_add]
  rfl

theorem natCast_add_rat (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  have h1 : ((a + b : Nat) : Rat) = ((Int.ofNat (a + b)) : Rat) := rfl
  have h2 : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl
  rw [h1, h2, Rat.intCast_add]
  rfl

theorem natCast_mul_rat (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  have h1 : ((a * b : Nat) : Rat) = ((Int.ofNat (a * b)) : Rat) := rfl
  have h2 : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl
  rw [h1, h2, Rat.intCast_mul]
  rfl

def ratPow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => x * ratPow x n

theorem ratPow_zero (x : Rat) : ratPow x 0 = 1 := rfl
theorem ratPow_succ (x : Rat) (n : Nat) : ratPow x (n + 1) = x * ratPow x n := rfl

theorem ratPow_nonneg {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ ratPow x n
  | 0 => by unfold ratPow; grind
  | n + 1 => Rat.mul_nonneg hx (ratPow_nonneg hx n)

theorem ratPow_pos {x : Rat} (hx : 0 < x) : ∀ n : Nat, 0 < ratPow x n
  | 0 => by unfold ratPow; grind
  | n + 1 => Rat.mul_pos hx (ratPow_pos hx n)

theorem ratPow_le_one {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ n : Nat, ratPow x n ≤ 1
  | 0 => by unfold ratPow; grind
  | n + 1 => by
    rw [ratPow_succ]
    have ih := ratPow_le_one h0 h1 n
    have hn := ratPow_nonneg h0 n
    have := Rat.mul_le_mul_of_nonneg_left h1 hn
    grind

theorem ratPow_mono {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ n : Nat, ratPow x n ≤ ratPow y n
  | 0 => by unfold ratPow; grind
  | n + 1 => by
    rw [ratPow_succ, ratPow_succ]
    have ih := ratPow_mono hx hxy n
    have hy : 0 ≤ y := by grind
    have h1 : x * ratPow x n ≤ x * ratPow y n := Rat.mul_le_mul_of_nonneg_left ih hx
    have hyn := ratPow_nonneg hy n
    have h2 : x * ratPow y n ≤ y * ratPow y n := by
      have := Rat.mul_le_mul_of_nonneg_left hxy hyn
      grind
    exact Rat.le_trans h1 h2

theorem ratPow_add (x : Rat) : ∀ m n : Nat, ratPow x (m + n) = ratPow x m * ratPow x n
  | 0, _ => by simp [ratPow]
  | m + 1, n => by
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h, ratPow_succ, ratPow_succ, ratPow_add x m n]
    grind

theorem rat_le_refl (a : Rat) : a ≤ a := by grind

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hlt : x < 0 := Rat.not_le.mp h
    have hneg : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hneg hneg
    grind

theorem rat_le_of_sq_le {x y : Rat} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : y < x := Rat.not_le.mp hxy
    have h1 : 0 < x - y := by grind
    have h2 : 0 < x + y := by grind
    have h3 : 0 < (x - y) * (x + y) := Rat.mul_pos h1 h2
    grind

theorem rat_abs_le_of_sq_le {x y : Rat} (hy : 0 ≤ y) (h : x * x ≤ y * y) : -y ≤ x ∧ x ≤ y := by
  constructor
  · have hneg : (-x) * (-x) ≤ y * y := by grind
    have := rat_le_of_sq_le hy hneg
    grind
  · exact rat_le_of_sq_le hy h

theorem rat_sq_le_of_abs_le {x y : Rat} (h1 : -y ≤ x) (h2 : x ≤ y) : x * x ≤ y * y := by
  have ha : 0 ≤ y - x := by grind
  have hb : 0 ≤ y + x := by grind
  have hc : 0 ≤ (y - x) * (y + x) := Rat.mul_nonneg ha hb
  grind

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have := Rat.mul_le_mul_of_nonneg_left h hc
  grind

theorem rat_mul_le_mul {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  Rat.le_trans (rat_mul_le_mul_of_nonneg_right hab hc) (Rat.mul_le_mul_of_nonneg_left hcd hb)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  exact Rat.mul_nonneg ha (by grind)

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_div_le_div_of_pos {a b c : Rat} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  have hinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
  exact rat_mul_le_mul_of_nonneg_right h (by grind)

theorem rat_div_le_iff_le_mul {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hcne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right h (by grind : 0 ≤ c)
    have h2 : a / c * c = a := by rw [Rat.div_def]; have := Rat.inv_mul_cancel c hcne; grind
    grind
  · intro h
    have h1 := rat_div_le_div_of_pos h hc
    have h2 : b * c / c = b := by rw [Rat.div_def]; have := Rat.mul_inv_cancel c hcne; grind
    grind

theorem rat_le_div_iff_mul_le {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hcne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right h (by grind : 0 ≤ c)
    have h2 : b / c * c = b := by rw [Rat.div_def]; have := Rat.inv_mul_cancel c hcne; grind
    grind
  · intro h
    have h1 := rat_div_le_div_of_pos h hc
    have h2 : a * c / c = a := by rw [Rat.div_def]; have := Rat.mul_inv_cancel c hcne; grind
    grind

theorem rat_le_of_mul_le_mul_left {c a b : Rat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have h1 := rat_div_le_div_of_pos h hc
  have hcne : c ≠ 0 := by grind
  have hinv := Rat.mul_inv_cancel c hcne
  have hL : c * a / c = a := by rw [Rat.div_def]; grind
  have hR : c * b / c = b := by rw [Rat.div_def]; grind
  rw [hL, hR] at h1
  exact h1

theorem rat_le_of_mul_le_mul_right {c a b : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b :=
  rat_le_of_mul_le_mul_left hc (by grind)

theorem rat_frac_nonneg {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) < b) :
    (0 : Rat) ≤ (a : Rat) / (b : Rat) :=
  rat_div_nonneg (intCast_nonneg ha) (intCast_pos hb)

theorem rat_frac_pos {a b : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b) :
    (0 : Rat) < (a : Rat) / (b : Rat) :=
  rat_div_pos (intCast_pos ha) (intCast_pos hb)

theorem rat_frac_le {a b c d : Int} (hb : (0 : Int) < b) (hd : (0 : Int) < d)
    (h : a * d ≤ c * b) : (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  have hbp : (0 : Rat) < (b : Rat) := intCast_pos hb
  have hdp : (0 : Rat) < (d : Rat) := intCast_pos hd
  have hR := Rat.intCast_le_intCast.mpr h
  rw [Rat.intCast_mul, Rat.intCast_mul] at hR
  have hbd_pos : (0 : Rat) < (b : Rat) * (d : Rat) := Rat.mul_pos hbp hdp
  have hbne : (b : Rat) ≠ 0 := by grind
  have hdne : (d : Rat) ≠ 0 := by grind
  have hcb := Rat.inv_mul_cancel (b : Rat) hbne
  have hcd := Rat.inv_mul_cancel (d : Rat) hdne
  have hL : ((a : Rat) / (b : Rat)) * ((b : Rat) * (d : Rat)) = (a : Rat) * (d : Rat) := by
    rw [Rat.div_def]; grind
  have hRR : ((c : Rat) / (d : Rat)) * ((b : Rat) * (d : Rat)) = (c : Rat) * (b : Rat) := by
    rw [Rat.div_def]; grind
  exact rat_le_of_mul_le_mul_right hbd_pos (by rw [hL, hRR]; exact hR)

theorem int_sq_eq_natAbs_sq (a : Int) : a * a = Int.ofNat a.natAbs * Int.ofNat a.natAbs := by
  cases a with
  | ofNat _ => rfl
  | negSucc _ => simp [Int.natAbs]; grind

structure Qi where
  re : Rat
  im : Rat
deriving DecidableEq

namespace Qi

def zero : Qi := ⟨0, 0⟩
def one : Qi := ⟨1, 0⟩
def I : Qi := ⟨0, 1⟩
def add (a b : Qi) : Qi := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : Qi) : Qi := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : Qi) : Qi := ⟨-a.re, -a.im⟩
def mul (a b : Qi) : Qi := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : Qi) : Qi := ⟨a.re, -a.im⟩
def smul (q : Rat) (a : Qi) : Qi := ⟨q * a.re, q * a.im⟩
def normSq (a : Qi) : Rat := a.re * a.re + a.im * a.im
def dot (a b : Qi) : Rat := a.re * b.re + a.im * b.im

def pow (z : Qi) : Nat → Qi
  | 0 => one
  | n + 1 => mul z (pow z n)

instance : Add Qi := ⟨add⟩
instance : Sub Qi := ⟨sub⟩
instance : Neg Qi := ⟨neg⟩
instance : Mul Qi := ⟨mul⟩

theorem ext {a b : Qi} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp at h1 h2; subst h1; subst h2; rfl

theorem add_re (a b : Qi) : (a + b).re = a.re + b.re := rfl
theorem add_im (a b : Qi) : (a + b).im = a.im + b.im := rfl
theorem sub_re (a b : Qi) : (a - b).re = a.re - b.re := rfl
theorem sub_im (a b : Qi) : (a - b).im = a.im - b.im := rfl
theorem neg_re (a : Qi) : (-a).re = -a.re := rfl
theorem neg_im (a : Qi) : (-a).im = -a.im := rfl
theorem mul_re (a b : Qi) : (a * b).re = a.re * b.re - a.im * b.im := rfl
theorem mul_im (a b : Qi) : (a * b).im = a.re * b.im + a.im * b.re := rfl

theorem add_comm (a b : Qi) : a + b = b + a := ext (by rw [add_re, add_re]; grind) (by rw [add_im, add_im]; grind)
theorem add_assoc (a b c : Qi) : a + b + c = a + (b + c) := ext (by rw [add_re, add_re, add_re, add_re]; grind) (by rw [add_im, add_im, add_im, add_im]; grind)
theorem add_zero (a : Qi) : a + zero = a := ext (by rw [add_re]; change a.re + 0 = a.re; grind) (by rw [add_im]; change a.im + 0 = a.im; grind)
theorem zero_add (a : Qi) : zero + a = a := ext (by rw [add_re]; change 0 + a.re = a.re; grind) (by rw [add_im]; change 0 + a.im = a.im; grind)
theorem mul_comm (a b : Qi) : a * b = b * a := ext (by rw [mul_re, mul_re]; grind) (by rw [mul_im, mul_im]; grind)
theorem mul_assoc (a b c : Qi) : a * b * c = a * (b * c) :=
  ext (by rw [mul_re, mul_re, mul_im, mul_re, mul_re, mul_im]; grind)
      (by rw [mul_im, mul_re, mul_im, mul_im, mul_re, mul_im]; grind)
theorem one_mul (a : Qi) : one * a = a := ext (by rw [mul_re]; change 1 * a.re - 0 * a.im = a.re; grind) (by rw [mul_im]; change 1 * a.im + 0 * a.re = a.im; grind)
theorem mul_one (a : Qi) : a * one = a := ext (by rw [mul_re]; change a.re * 1 - a.im * 0 = a.re; grind) (by rw [mul_im]; change a.re * 0 + a.im * 1 = a.im; grind)
theorem mul_zero (a : Qi) : a * zero = zero := ext (by rw [mul_re]; change a.re * 0 - a.im * 0 = 0; grind) (by rw [mul_im]; change a.re * 0 + a.im * 0 = 0; grind)
theorem zero_mul (a : Qi) : zero * a = zero := ext (by rw [mul_re]; change 0 * a.re - 0 * a.im = 0; grind) (by rw [mul_im]; change 0 * a.im + 0 * a.re = 0; grind)
theorem mul_add (a b c : Qi) : a * (b + c) = a * b + a * c :=
  ext (by rw [mul_re, add_re, add_im, add_re, mul_re, mul_re]; grind)
      (by rw [mul_im, add_re, add_im, add_im, mul_im, mul_im]; grind)
theorem add_mul (a b c : Qi) : (a + b) * c = a * c + b * c :=
  ext (by rw [mul_re, add_re, add_im, add_re, mul_re, mul_re]; grind)
      (by rw [mul_im, add_re, add_im, add_im, mul_im, mul_im]; grind)
theorem mul_sub (a b c : Qi) : a * (b - c) = a * b - a * c :=
  ext (by rw [mul_re, sub_re, sub_im, sub_re, mul_re, mul_re]; grind)
      (by rw [mul_im, sub_re, sub_im, sub_im, mul_im, mul_im]; grind)
theorem sub_mul (a b c : Qi) : (a - b) * c = a * c - b * c :=
  ext (by rw [mul_re, sub_re, sub_im, sub_re, mul_re, mul_re]; grind)
      (by rw [mul_im, sub_re, sub_im, sub_im, mul_im, mul_im]; grind)

theorem smul_add (q : Rat) (a b : Qi) : smul q (a + b) = smul q a + smul q b :=
  ext (by unfold smul; rw [add_re, add_re]; simp; grind) (by unfold smul; rw [add_im, add_im]; simp; grind)
theorem add_smul (q r : Rat) (a : Qi) : smul (q + r) a = smul q a + smul r a :=
  ext (by unfold smul; rw [add_re]; simp; grind) (by unfold smul; rw [add_im]; simp; grind)
theorem sub_smul (q r : Rat) (a : Qi) : smul (q - r) a = smul q a - smul r a :=
  ext (by unfold smul; rw [sub_re]; simp; grind) (by unfold smul; rw [sub_im]; simp; grind)
theorem zero_smul (a : Qi) : smul 0 a = zero :=
  ext (by unfold smul zero; simp) (by unfold smul zero; simp)
theorem one_smul (a : Qi) : smul 1 a = a :=
  ext (by unfold smul; simp) (by unfold smul; simp)
theorem smul_zero (q : Rat) : smul q zero = zero :=
  ext (by unfold smul zero; simp) (by unfold smul zero; simp)

theorem pow_zero (z : Qi) : z.pow 0 = one := rfl
theorem pow_succ (z : Qi) (n : Nat) : z.pow (n + 1) = z * z.pow n := rfl

theorem one_pow : ∀ n : Nat, one.pow n = one
  | 0 => rfl
  | n + 1 => by rw [pow_succ, one_pow n, one_mul]

theorem pow_add (z : Qi) : ∀ m n : Nat, z.pow (m + n) = z.pow m * z.pow n
  | 0, _ => by simp [pow_zero, one_mul]
  | m + 1, n => by
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h, pow_succ, pow_succ, pow_add z m n, mul_assoc]

theorem pow_mul (z : Qi) : ∀ m n : Nat, z.pow (m * n) = (z.pow m).pow n
  | _, 0 => by simp [pow_zero]
  | m, n + 1 => by
    have h : m * (n + 1) = m + m * n := by rw [Nat.mul_succ, Nat.add_comm]
    rw [h, pow_add, pow_succ, pow_mul z m n]

theorem normSq_nonneg (a : Qi) : 0 ≤ a.normSq := by
  unfold normSq
  have h1 := rat_sq_nonneg a.re
  have h2 := rat_sq_nonneg a.im
  grind

theorem normSq_mul (a b : Qi) : (a * b).normSq = a.normSq * b.normSq := by
  unfold normSq; rw [mul_re, mul_im]; grind

theorem normSq_neg (a : Qi) : (-a).normSq = a.normSq := by
  unfold normSq; rw [neg_re, neg_im]; grind

theorem normSq_smul (q : Rat) (a : Qi) : (smul q a).normSq = (q * q) * a.normSq := by
  unfold normSq smul; simp; grind

theorem normSq_pow_one {z : Qi} (hz : z.normSq = 1) : ∀ n : Nat, (z.pow n).normSq = 1
  | 0 => by unfold pow one normSq; grind
  | n + 1 => by rw [pow_succ, normSq_mul, hz, normSq_pow_one hz n]; grind

theorem cauchy_schwarz_sq (a b : Qi) : (dot a b) * (dot a b) ≤ a.normSq * b.normSq := by
  unfold dot normSq
  have h : 0 ≤ (a.re * b.im - a.im * b.re) * (a.re * b.im - a.im * b.re) := rat_sq_nonneg _
  grind

theorem dot_le_of_normSq {a b : Qi} {A B : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) : dot a b ≤ A * B := by
  have hAB : 0 ≤ A * B := Rat.mul_nonneg hA hB
  have h1 : (dot a b) * (dot a b) ≤ a.normSq * b.normSq := cauchy_schwarz_sq a b
  have h2 : a.normSq * b.normSq ≤ (A * A) * (B * B) := by
    have h2a := rat_mul_le_mul_of_nonneg_right ha (normSq_nonneg b)
    have h2b := Rat.mul_le_mul_of_nonneg_left hb (Rat.mul_nonneg hA hA)
    exact Rat.le_trans h2a h2b
  have h3 : (dot a b) * (dot a b) ≤ (A * B) * (A * B) := Rat.le_trans h1 (by grind)
  exact rat_le_of_sq_le hAB h3

theorem abs_dot_le_of_normSq {a b : Qi} {A B : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) : -(A * B) ≤ dot a b ∧ dot a b ≤ A * B := by
  constructor
  · have hneg : (-a).normSq ≤ A * A := by rw [normSq_neg]; exact ha
    have h := dot_le_of_normSq hA hB hneg hb
    have hd : dot (-a) b = -(dot a b) := by unfold dot; rw [neg_re, neg_im]; grind
    grind
  · exact dot_le_of_normSq hA hB ha hb

theorem normSq_add_le {a b : Qi} {A B : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) : (a + b).normSq ≤ (A + B) * (A + B) := by
  have hd : dot a b ≤ A * B := dot_le_of_normSq hA hB ha hb
  have hexp : (a + b).normSq = a.normSq + 2 * dot a b + b.normSq := by
    unfold normSq dot; rw [add_re, add_im]; grind
  grind

theorem normSq_sub_le {a b : Qi} {A B : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) : (a - b).normSq ≤ (A + B) * (A + B) := by
  have heq : a - b = a + (-b) := ext (by rw [sub_re, add_re, neg_re]; grind) (by rw [sub_im, add_im, neg_im]; grind)
  rw [heq]
  exact normSq_add_le hA hB ha (by rw [normSq_neg]; exact hb)

theorem pow_unit_diff_le {z w : Qi} {d : Rat} (hz : z.normSq = 1) (hw : w.normSq = 1)
    (hd : 0 ≤ d) (hzw : (z - w).normSq ≤ d * d) :
    ∀ r : Nat, (z.pow r - w.pow r).normSq ≤ ((r : Rat) * d) * ((r : Rat) * d)
  | 0 => by
    have h0 : z.pow 0 - w.pow 0 = zero :=
      ext (by rw [pow_zero, pow_zero, sub_re]; change 1 - 1 = 0; grind)
          (by rw [pow_zero, pow_zero, sub_im]; change 0 - 0 = 0; grind)
    rw [h0]; unfold normSq zero; grind
  | r + 1 => by
    have ih := pow_unit_diff_le hz hw hd hzw r
    have hsplit : z.pow (r + 1) - w.pow (r + 1) = z * (z.pow r - w.pow r) + (z - w) * w.pow r := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul]
      exact ext (by rw [sub_re, add_re, sub_re, sub_re]; grind) (by rw [sub_im, add_im, sub_im, sub_im]; grind)
    rw [hsplit]
    have h1 : (z * (z.pow r - w.pow r)).normSq ≤ ((r : Rat) * d) * ((r : Rat) * d) := by
      rw [normSq_mul, hz]; grind
    have h2 : ((z - w) * w.pow r).normSq ≤ d * d := by
      rw [normSq_mul, normSq_pow_one hw r]; grind
    have hr0 : 0 ≤ (r : Rat) * d := Rat.mul_nonneg (natCast_nonneg r) hd
    have h3 := normSq_add_le hr0 hd h1 h2
    have hcast : (((r + 1 : Nat) : Rat) * d) = (r : Rat) * d + d := by
      rw [natCast_succ_rat]; grind
    rw [hcast]
    exact h3

def geomSum (w : Qi) : Nat → Qi
  | 0 => one
  | n + 1 => geomSum w n + w.pow (n + 1)

theorem geomSum_mul (w : Qi) : ∀ n : Nat, (w - one) * geomSum w n = w.pow (n + 1) - one
  | 0 => by
    show (w - one) * one = w * one - one
    rw [mul_one, mul_one]
  | n + 1 => by
    unfold geomSum
    rw [mul_add, geomSum_mul w n, sub_mul, one_mul, ← pow_succ]
    exact ext (by rw [add_re, sub_re, sub_re, sub_re]; grind) (by rw [add_im, sub_im, sub_im, sub_im]; grind)

theorem pow_diff_re {z : Qi} (hz : z.normSq = 1) (a b : Nat) :
    dot (z.pow a) (z.pow b) = (z.pow (if a ≥ b then a - b else b - a)).re := by
  have hcomm : dot (z.pow a) (z.pow b) = dot (z.pow b) (z.pow a) := by unfold dot; grind
  have hge : ∀ x y : Nat, y ≤ x → dot (z.pow x) (z.pow y) = (z.pow (x - y)).re := by
    intro x y hyx
    have hx : x = (x - y) + y := by omega
    rw [hx, pow_add]
    have hy1 := normSq_pow_one hz y
    unfold dot normSq at *
    rw [mul_re, mul_im]
    grind
  by_cases h : a ≥ b
  · simp [h]; exact hge a b h
  · simp [h]; rw [hcomm]; exact hge b a (by omega)

theorem pow_smul (q : Rat) (z : Qi) : ∀ m : Nat, (smul q z).pow m = smul (ratPow q m) (z.pow m)
  | 0 => ext (by simp [pow, ratPow, smul, one]) (by simp [pow, ratPow, smul, one])
  | m + 1 => by
    rw [pow_succ, pow_succ, ratPow_succ, pow_smul q z m]
    apply ext
    · unfold smul; rw [mul_re, mul_re]; simp only []; grind
    · unfold smul; rw [mul_im, mul_im]; simp only []; grind

theorem dot_smul (q1 q2 : Rat) (u v : Qi) :
    dot (smul q1 u) (smul q2 v) = (q1 * q2) * dot u v := by
  unfold dot smul; simp only []; grind

theorem normSq_sub_comm (u v : Qi) : (u - v).normSq = (v - u).normSq := by
  unfold normSq; rw [sub_re, sub_im, sub_re, sub_im]; grind

theorem sub_smul_split (a b c : Qi) (q : Rat) :
    a - smul q c = (a - smul q b) + smul q (b - c) := by
  apply ext <;> unfold smul <;> simp only [sub_re, sub_im, add_re, add_im] <;> grind

theorem hident_alg (w g s d e a : Qi) (h1 : w * g = d - one) (h2 : a * s = e - one) :
    w * (g - s) = (d - e) - (w - a) * s := by
  rw [mul_sub, h1, sub_mul, h2]
  apply ext <;> simp only [sub_re, sub_im] <;> grind

theorem pow_step_fac_alg (u z : Qi) (k : Rat) :
    (u * z - z) - smul k (I * z) = ((u - one) - ⟨0, k⟩) * z := by
  apply ext
  · unfold smul I one; simp only [sub_re, sub_im, mul_re, mul_im]; grind
  · unfold smul I one; simp only [sub_re, sub_im, mul_re, mul_im]; grind

theorem normSq_smul_rat (q : Rat) (u : Qi) :
    (smul q u).normSq = (q * q) * u.normSq := by
  unfold normSq smul; simp only []; grind

end Qi

def stereoQi (y : Rat) : Qi :=
  ⟨(1 - y * y) / (1 + y * y), (2 * y) / (1 + y * y)⟩

theorem stereoQi_normSq (y : Rat) : (stereoQi y).normSq = 1 := by
  unfold stereoQi Qi.normSq
  simp only []
  have hd : 0 < 1 + y * y := by have := rat_sq_nonneg y; grind
  have hdne : (1 + y * y) ≠ 0 := by grind
  rw [Rat.div_def, Rat.div_def]
  have h3 : (1 + y * y) * (1 + y * y)⁻¹ = 1 := Rat.mul_inv_cancel (1 + y * y) hdne
  grind

/-! ## Section 2: Universal Dimension-Independent Zero-Pivot-Safe Integer PSD Congruence Theorem -/

def dotIntRat : List Int → List Rat → Rat
  | [], _ => 0
  | _, [] => 0
  | a :: as, x :: xs => (a : Rat) * x + dotIntRat as xs

def quadFormRows : List (List Int) → List Rat → List Rat → Rat
  | [], _, _ => 0
  | _, [], _ => 0
  | row :: rows, xi :: xis, xFull => xi * dotIntRat row xFull + quadFormRows rows xis xFull

def quadForm (Q : List (List Int)) (x : List Rat) : Rat :=
  quadFormRows Q x x

def vecScale (s : Int) : List Int → List Int
  | [] => []
  | a :: as => (s * a) :: vecScale s as

def vecAdd : List Int → List Int → List Int
  | [], w => w
  | v, [] => v
  | a :: v, b :: w => (a + b) :: vecAdd v w

def matScale (s : Int) : List (List Int) → List (List Int)
  | [] => []
  | row :: rows => vecScale s row :: matScale s rows

def matAdd : List (List Int) → List (List Int) → List (List Int)
  | [], B => B
  | A, [] => A
  | rA :: A, rB :: B => vecAdd rA rB :: matAdd A B

def outerProdRows (d : Int) (vFull : List Int) : List Int → List (List Int)
  | [] => []
  | vi :: vis => vecScale (d * vi) vFull :: outerProdRows d vFull vis

def outerProd (d : Int) (v : List Int) : List (List Int) :=
  outerProdRows d v v

def sumFactors (zeroM : List (List Int)) : List (Int × List Int) → List (List Int)
  | [] => zeroM
  | (d, v) :: rest => matAdd (outerProd d v) (sumFactors zeroM rest)

def checkFactorsNonneg : List (Int × List Int) → Bool
  | [] => true
  | (d, _) :: rest => decide ((0 : Int) ≤ d) && checkFactorsNonneg rest

/-- Universal dimension-independent exact integer sum-of-squares PSD congruence checker:
verifies `0 < D_Q`, `0 ≤ d_j` for all `(d_j, v_j) ∈ factors`, and entrywise identity
`D_Q * Q == ∑_j d_j * (v_j * v_j^T)`. -/
def checkPsdCongruence (D_Q : Int) (Q : List (List Int)) (factors : List (Int × List Int)) : Bool :=
  decide ((0 : Int) < D_Q) &&
  checkFactorsNonneg factors &&
  decide (matScale D_Q Q = sumFactors (matScale 0 Q) factors)

theorem dotIntRat_vecScale (s : Int) :
    ∀ (v : List Int) (x : List Rat), dotIntRat (vecScale s v) x = (s : Rat) * dotIntRat v x
  | [], _ => by simp [vecScale, dotIntRat]
  | _ :: _, [] => by simp [vecScale, dotIntRat]
  | a :: as, x :: xs => by
    simp only [vecScale, dotIntRat, dotIntRat_vecScale s as xs, Rat.intCast_mul]
    grind

theorem dotIntRat_vecAdd :
    ∀ (v w : List Int) (x : List Rat), dotIntRat (vecAdd v w) x = dotIntRat v x + dotIntRat w x
  | [], w, x => by simp [vecAdd, dotIntRat]; grind
  | a :: as, [], x => by cases x <;> simp [vecAdd, dotIntRat] <;> grind
  | _ :: _, _ :: _, [] => by simp [vecAdd, dotIntRat]; grind
  | a :: as, b :: bs, x :: xs => by
    simp only [vecAdd, dotIntRat, dotIntRat_vecAdd as bs xs, Rat.intCast_add]
    grind

theorem quadFormRows_matScale (s : Int) :
    ∀ (Q : List (List Int)) (xis xFull : List Rat),
      quadFormRows (matScale s Q) xis xFull = (s : Rat) * quadFormRows Q xis xFull
  | [], _, _ => by simp [matScale, quadFormRows]
  | _ :: _, [], _ => by simp [matScale, quadFormRows]
  | row :: rows, xi :: xis, xFull => by
    simp only [matScale, quadFormRows, dotIntRat_vecScale, quadFormRows_matScale s rows xis xFull]
    grind

theorem quadForm_matScale (s : Int) (Q : List (List Int)) (x : List Rat) :
    quadForm (matScale s Q) x = (s : Rat) * quadForm Q x :=
  quadFormRows_matScale s Q x x

theorem quadFormRows_matAdd :
    ∀ (A B : List (List Int)) (xis xFull : List Rat),
      quadFormRows (matAdd A B) xis xFull = quadFormRows A xis xFull + quadFormRows B xis xFull
  | [], B, xis, xFull => by simp [matAdd, quadFormRows]; grind
  | rA :: A, [], xis, xFull => by cases xis <;> simp [matAdd, quadFormRows] <;> grind
  | _ :: _, _ :: _, [], _ => by simp [matAdd, quadFormRows]; grind
  | rA :: A, rB :: B, xi :: xis, xFull => by
    simp only [matAdd, quadFormRows, dotIntRat_vecAdd, quadFormRows_matAdd A B xis xFull]
    grind

theorem quadForm_matAdd (A B : List (List Int)) (x : List Rat) :
    quadForm (matAdd A B) x = quadForm A x + quadForm B x :=
  quadFormRows_matAdd A B x x

theorem quadFormRows_outerProdRows (d : Int) (vFull : List Int) (xFull : List Rat) :
    ∀ (vis : List Int) (xis : List Rat),
      quadFormRows (outerProdRows d vFull vis) xis xFull =
      dotIntRat vis xis * ((d : Rat) * dotIntRat vFull xFull)
  | [], _ => by simp [outerProdRows, quadFormRows, dotIntRat]
  | _ :: _, [] => by simp [outerProdRows, quadFormRows, dotIntRat]
  | vi :: vis, xi :: xis => by
    simp only [outerProdRows, quadFormRows, dotIntRat, dotIntRat_vecScale,
               quadFormRows_outerProdRows d vFull xFull vis xis, Rat.intCast_mul]
    grind

theorem quadForm_outerProd (d : Int) (v : List Int) (x : List Rat) :
    quadForm (outerProd d v) x = (d : Rat) * (dotIntRat v x * dotIntRat v x) := by
  unfold quadForm outerProd
  rw [quadFormRows_outerProdRows]
  grind

theorem quadForm_sumFactors_nonneg (zeroM : List (List Int)) (x : List Rat)
    (hz : 0 ≤ quadForm zeroM x) :
    ∀ (factors : List (Int × List Int)),
      checkFactorsNonneg factors = true → 0 ≤ quadForm (sumFactors zeroM factors) x
  | [], _ => hz
  | (d, v) :: rest, h => by
    unfold checkFactorsNonneg at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [sumFactors, quadForm_matAdd, quadForm_outerProd]
    have h1 := Rat.mul_nonneg (intCast_nonneg h.1) (rat_sq_nonneg (dotIntRat v x))
    have h2 := quadForm_sumFactors_nonneg zeroM x hz rest h.2
    grind

/-- **Universal Zero-Pivot-Safe Exact Integer PSD Congruence Theorem:**
If `checkPsdCongruence D_Q Q factors = true`, then `0 ≤ quadForm Q x` for every rational
vector `x : List Rat` of arbitrary dimension. -/
theorem psd_congruence_quadForm_nonneg {D_Q : Int} {Q : List (List Int)}
    {factors : List (Int × List Int)}
    (hchk : checkPsdCongruence D_Q Q factors = true) (x : List Rat) :
    0 ≤ quadForm Q x := by
  unfold checkPsdCongruence at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hDQ, hfac⟩, heq⟩
  have hz0 : 0 ≤ quadForm (matScale 0 Q) x := by
    rw [quadForm_matScale]
    have h0 : ((0 : Int) : Rat) = 0 := rfl
    rw [h0]; grind
  have hsum := quadForm_sumFactors_nonneg (matScale 0 Q) x hz0 factors hfac
  rw [← heq, quadForm_matScale] at hsum
  exact rat_le_of_mul_le_mul_left (intCast_pos hDQ) (by grind)

def D_coeff_int : Int := 1000000

def mkHarmonicQ3 (s p q wm u v : Int) : List (List Int) :=
  [ [2 * s, p, q],
    [p, 4 * wm - 2 * u, -2 * v],
    [q, -2 * v, 4 * wm + 2 * u] ]

/-- Exact 3×3 harmonic Gram dual bound derived exclusively from `psd_congruence_quadForm_nonneg`,
keeping `w * w` (`L_r^2`) strictly distinct from `w.normSq` (`|L_r|^2`). -/
theorem psd3_wm_bound_congruence {s p q wm u v D_Q : Int}
    {factors : List (Int × List Int)}
    (hchk : checkPsdCongruence D_Q (mkHarmonicQ3 s p q wm u v) factors = true)
    (k : Rat) (w : Qi) :
    -(((2 * wm : Int) : Rat) / (D_coeff_int : Rat) * w.normSq)
    ≤ ((s : Rat) / (D_coeff_int : Rat)) * (k * k)
      + k * (((p : Rat) / (D_coeff_int : Rat)) * w.re + ((q : Rat) / (D_coeff_int : Rat)) * w.im)
      - Qi.dot ⟨(u : Rat) / (D_coeff_int : Rat), (v : Rat) / (D_coeff_int : Rat)⟩ (w * w) := by
  have hq := psd_congruence_quadForm_nonneg hchk [k, w.re, w.im]
  have hDpos : (0 : Rat) < (D_coeff_int : Rat) := intCast_pos (by decide)
  have hcD := Rat.mul_inv_cancel (D_coeff_int : Rat) (by grind)
  have h2D : (0 : Rat) < 2 * (D_coeff_int : Rat) := by grind
  have hq_eq : quadForm (mkHarmonicQ3 s p q wm u v) [k, w.re, w.im]
             = 2 * (D_coeff_int : Rat) * (
                 ((s : Rat) / (D_coeff_int : Rat)) * (k * k)
                 + k * (((p : Rat) / (D_coeff_int : Rat)) * w.re + ((q : Rat) / (D_coeff_int : Rat)) * w.im)
                 - Qi.dot ⟨(u : Rat) / (D_coeff_int : Rat), (v : Rat) / (D_coeff_int : Rat)⟩ (w * w)
                 + ((2 * wm : Int) : Rat) / (D_coeff_int : Rat) * w.normSq) := by
    simp only [quadForm, quadFormRows, dotIntRat, mkHarmonicQ3, Qi.dot, Qi.normSq,
               Qi.mul_re, Qi.mul_im, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg, Rat.div_def]
    have h2i : ((2 : Int) : Rat) = 2 := rfl
    have h4i : ((4 : Int) : Rat) = 4 := rfl
    rw [h2i, h4i]; grind
  rw [hq_eq] at hq
  have h0 : 2 * (D_coeff_int : Rat) * 0 = 0 := by grind
  have hnn : 0 ≤ ((s : Rat) / (D_coeff_int : Rat)) * (k * k)
      + k * (((p : Rat) / (D_coeff_int : Rat)) * w.re + ((q : Rat) / (D_coeff_int : Rat)) * w.im)
      - Qi.dot ⟨(u : Rat) / (D_coeff_int : Rat), (v : Rat) / (D_coeff_int : Rat)⟩ (w * w)
      + ((2 * wm : Int) : Rat) / (D_coeff_int : Rat) * w.normSq :=
    rat_le_of_mul_le_mul_left h2D (by rw [h0]; exact hq)
  grind


/-! ## Section 3: Exact Integer Polynomials & Outward-Rounded Box Arithmetic -/

def D_E_int : Int := 100000
def D_Mbase_int : Int := 100000
def D_G_int : Int := 10000000000
def D_wm_int : Int := 1000000
def D_I_int : Int := 100000000
def D_H_int : Int := 500000000000
def D_box_int : Int := 100000000
def R_max_nat : Nat := 72
def c6_int : Int := 236052993
def s6_int : Int := 408855776
def d6_int : Int := 472105985
def e_base_num : Int := 286504797
def e_base_den : Int := 1000000000
def e0_E_int : Int := 1358659
def aE_list : List Int := [-1654429, 396426, -3547, 9940, -6298, 0, -165, -634, 0, -1, 22, 16]
def bE_list : List Int := [-432553, 454599, -114943, -3, 0, -4302, 2915, -1942, 1167, -327, 147, -30]
def c_lam_int : Int := 6250000
def c_alp_int : Int := 5235987
def B_up_int : Int := 295
def D_pq_env_int : Int := 100000000
def K_grid_nat : Nat := 32
def P_env_list : List (Int × Int) := [(35512501, 0), (-75288548, 119914567), (-109569482, -232914478), (253227861, 38514423), (-91193923, 86343280), (13437420, -2120367), (-27915893, -6041622), (4228439, 3833411), (-3419586, -9653267), (-323807, 3204990), (1575585, -3387045), (-342023, 836079), (575751, -234475)]
def Q_env_list : List (Int × Int) := [(2256834, 0), (-1477569, 2659468), (-543048, -731830), (-616348, -35404), (-25119, -50801), (-151782, -167394), (-84963, -39187), (-57816, 27071), (-46896, -95809), (-138209, 6261), (39472, -64858), (-23369, -24424)]
def I0_ub_int : Int := 57079617
def I_re_list : List Int := [50045292, 32757288, 14066801, 2039627, -787564, 2173122, 5225875, 4889050, 1779124, -1051246, -1331215, 559249, 2380383, 2340272, 647650, -966437, -1050655, 249916, 1511593, 1505115, 331455, -805372, -843284, 140847, 1101491, 1101750, 200765, -678754, -699720, 90222, 864654, 866485, 134483, -583427, -596550, 62685, 710967, 713062, 96323, -510442, -519361, 46068, 603369, 605361, 72366, -453191, -459617, 35277, 523909, 525702, 56349, -407241, -412077, 27877, 462861, 464446, 45115, -369618, -373382, 22582, 414509, 415904, 36934, -338282, -341290, 18664, 375274, 376504, 30792, -311797, -314253, 15684]
def I_im_list : List Int := [22076205, 35035720, 35353722, 26684488, 16550693, 10923302, 10796493, 12917088, 13414278, 11042741, 7582037, 5622186, 6074770, 7598506, 8138607, 6895386, 4886324, 3768637, 4211003, 5368799, 5831263, 5006087, 3600869, 2831902, 3219943, 4148364, 4541205, 3927956, 2849952, 2267536, 2605848, 3379321, 3717929, 3231441, 2357870, 1890527, 2188236, 2850564, 3147108, 2744547, 2010569, 1620924, 1885887, 2464772, 2728129, 2385077, 1752383, 1418577, 1656898, 2170901, 2407547, 2108821, 1552929, 1261121, 1477471, 1939610, 2154357, 1889893, 1394222, 1135114, 1333092, 1752841, 1949335, 1712131, 1264935, 1031992, 1214409, 1598870, 1779934, 1564925, 1157584, 946043]
def I_abs_ub_list : List Int := [54698173, 47963962, 38049449, 26762324, 16569421, 11137369, 11994751, 13811372, 13531746, 11092667, 7698014, 5649933, 6524497, 7950734, 8164336, 6962784, 4998004, 3776915, 4474088, 5575785, 5840676, 5070457, 3698295, 2835403, 3403134, 4292177, 4545641, 3986170, 2934593, 2269331, 2745555, 3488640, 3720361, 3283687, 2432165, 1891566, 2300837, 2938397, 3148582, 2791611, 2076566, 1621579, 1980057, 2538024, 2729089, 2427751, 1811656, 1419016, 1737755, 2233646, 2408207, 2147783, 1606673, 1261430, 1548277, 1994442, 2154830, 1925699, 1443354, 1135339, 1396049, 1801508, 1949685, 1745230, 1310168, 1032161, 1271071, 1642602, 1780201, 1595685, 1199482, 946173]
def D_tay_int : Int := 6227020800
def polyC_int : List Int := [6227020800, 0, -3113510400, 0, 259459200, 0, -8648640, 0, 154440, 0, -1716, 0, 13]
def polyS_int : List Int := [0, 6227020800, 0, -1037836800, 0, 51891840, 0, -1235520, 0, 17160, 0, -156, 0, 1]
def D_etay_int : Int := 87178291200
def polyE_int : List Int := [87178291200, -87178291200, 43589145600, -14529715200, 3632428800, -726485760, 121080960, -17297280, 2162160, -240240, 24024, -2184, 182, -14, 1]

theorem rat_min_le_left (a b : Rat) : min a b ≤ a := by
  show (if a ≤ b then a else b) ≤ a; split <;> grind

theorem rat_min_le_right (a b : Rat) : min a b ≤ b := by
  show (if a ≤ b then a else b) ≤ b; split <;> grind

theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  show a ≤ (if a ≤ b then b else a); split <;> grind

theorem rat_le_max_right (a b : Rat) : b ≤ max a b := by
  show b ≤ (if a ≤ b then b else a); split <;> grind

theorem rat_le_min4 (q1 q2 q3 q4 L : Rat) (h1 : L ≤ q1) (h2 : L ≤ q2) (h3 : L ≤ q3) (h4 : L ≤ q4) :
    L ≤ min q1 (min q2 (min q3 q4)) := by
  have m34 : L ≤ min q3 q4 := by show L ≤ (if q3 ≤ q4 then q3 else q4); split <;> grind
  have m234 : L ≤ min q2 (min q3 q4) := by show L ≤ (if q2 ≤ min q3 q4 then q2 else min q3 q4); split <;> grind
  show L ≤ (if q1 ≤ min q2 (min q3 q4) then q1 else min q2 (min q3 q4)); split <;> grind

theorem rat_max4_le (q1 q2 q3 q4 U : Rat) (h1 : q1 ≤ U) (h2 : q2 ≤ U) (h3 : q3 ≤ U) (h4 : q4 ≤ U) :
    max q1 (max q2 (max q3 q4)) ≤ U := by
  have m34 : max q3 q4 ≤ U := by show (if q3 ≤ q4 then q4 else q3) ≤ U; split <;> grind
  have m234 : max q2 (max q3 q4) ≤ U := by show (if q2 ≤ max q3 q4 then max q3 q4 else q2) ≤ U; split <;> grind
  show (if q1 ≤ max q2 (max q3 q4) then max q2 (max q3 q4) else q1) ≤ U; split <;> grind

theorem rat_mul_div_mul {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a * c) / (b * d) = (a / b) * (c / d) := by
  have c1 := Rat.mul_inv_cancel b hb
  have c2 := Rat.mul_inv_cancel d hd
  have c3 := Rat.mul_inv_cancel (b * d) (by grind)
  simp only [Rat.div_def]; grind

theorem rat_div_gap_aux {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h1 : a * b ≤ c * d) (h2 : c * d ≤ (a + 1) * b) :
    0 ≤ c / b - a / d ∧ c / b - a / d ≤ 1 / d := by
  have hinv_nn : 0 ≤ (b * d)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hb hd))
  have cb := Rat.mul_inv_cancel b (by grind)
  have cd := Rat.mul_inv_cancel d (by grind)
  have cbd := Rat.mul_inv_cancel (b * d) (by grind)
  have hinv_sp : (b * d)⁻¹ = b⁻¹ * d⁻¹ := by grind
  have hm1 := rat_mul_le_mul_of_nonneg_right h1 hinv_nn
  have hm2 := rat_mul_le_mul_of_nonneg_right h2 hinv_nn
  rw [hinv_sp] at hm1 hm2
  have ha : (a * b) * (b⁻¹ * d⁻¹) = a * d⁻¹ := by grind
  have hc : (c * d) * (b⁻¹ * d⁻¹) = c * b⁻¹ := by grind
  have ha1 : ((a + 1) * b) * (b⁻¹ * d⁻¹) = a * d⁻¹ + 1 * d⁻¹ := by grind
  rw [ha, hc] at hm1; rw [hc, ha1] at hm2
  simp only [Rat.div_def]; grind

theorem rat_div_add_aux {a b d : Rat} (hb : 0 < b) (hd : 0 < d) (h1 : a * b ≤ d + b) :
    a / d ≤ 1 / b + 1 / d := by
  have hinv_nn : 0 ≤ (b * d)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hb hd))
  have cb := Rat.mul_inv_cancel b (by grind)
  have cd := Rat.mul_inv_cancel d (by grind)
  have cbd := Rat.mul_inv_cancel (b * d) (by grind)
  have hinv_sp : (b * d)⁻¹ = b⁻¹ * d⁻¹ := by grind
  have hm := rat_mul_le_mul_of_nonneg_right h1 hinv_nn
  rw [hinv_sp] at hm
  have hL : (a * b) * (b⁻¹ * d⁻¹) = a * d⁻¹ := by grind
  have hR : (d + b) * (b⁻¹ * d⁻¹) = 1 * b⁻¹ + 1 * d⁻¹ := by grind
  rw [hL, hR] at hm
  simp only [Rat.div_def]; exact hm

def pTrim : List Int → List Int
  | [] => []
  | a :: rest =>
    match pTrim rest with
    | [] => if a == 0 then [] else [a]
    | r => a :: r

def pAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: pAdd p q

def pSub : List Int → List Int → List Int
  | p, [] => p
  | [], b :: q => (-b) :: pSub [] q
  | a :: p, b :: q => (a - b) :: pSub p q

def pScale (s : Int) : List Int → List Int
  | [] => []
  | a :: p => (s * a) :: pScale s p

def pAbs : List Int → List Int
  | [] => []
  | a :: rest => Int.ofNat a.natAbs :: pAbs rest

def pEval : List Int → Rat → Rat
  | [], _ => 0
  | a :: p, x => (a : Rat) + x * pEval p x

theorem pEval_nil (x : Rat) : pEval [] x = 0 := rfl
theorem pEval_cons (a : Int) (p : List Int) (x : Rat) : pEval (a :: p) x = (a : Rat) + x * pEval p x := rfl

theorem pEval_trim (p : List Int) (x : Rat) : pEval (pTrim p) x = pEval p x := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    unfold pTrim
    cases h : pTrim rest with
    | nil =>
      rw [h] at ih
      simp [pEval] at ih
      by_cases ha : a == 0
      · simp [ha, pEval]
        have ha0 : a = 0 := beq_iff_eq.mp ha
        subst ha0; rw [← ih]; grind
      · simp [ha, pEval, ih]
    | cons _ _ =>
      rw [h] at ih
      rw [pEval_cons, ih]
      rfl

theorem pEval_add (p q : List Int) (x : Rat) : pEval (pAdd p q) x = pEval p x + pEval q x := by
  induction p generalizing q with
  | nil => simp [pAdd, pEval]; grind
  | cons a p ih =>
    cases q with
    | nil => simp [pAdd, pEval]; grind
    | cons b q =>
      simp only [pAdd, pEval, ih, Rat.intCast_add]
      grind

theorem pEval_sub (p q : List Int) (x : Rat) : pEval (pSub p q) x = pEval p x - pEval q x := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [pSub, pEval]; grind
    | cons b q ihq =>
      simp only [pSub, pEval, ihq, Rat.intCast_neg]
      grind
  | cons a p ih =>
    cases q with
    | nil => simp [pSub, pEval]; grind
    | cons b q =>
      simp only [pSub, pEval, ih, Rat.intCast_sub]
      grind

theorem pEval_scale (s : Int) (p : List Int) (x : Rat) : pEval (pScale s p) x = (s : Rat) * pEval p x := by
  induction p with
  | nil => simp [pScale, pEval]
  | cons a p ih =>
    simp only [pScale, pEval, ih, Rat.intCast_mul]
    grind

theorem pEval_nonneg_of_all_nonneg {p : List Int} {x : Rat}
    (hp : ∀ a ∈ p, (0 : Int) ≤ a) (hx : 0 ≤ x) : 0 ≤ pEval p x := by
  induction p with
  | nil => simp [pEval]
  | cons a rest ih =>
    rw [pEval_cons]
    have haR : (0 : Rat) ≤ (a : Rat) := intCast_nonneg (hp a (by simp))
    have hrest : 0 ≤ pEval rest x := ih (fun b hb => hp b (by simp [hb]))
    have hmul : 0 ≤ x * pEval rest x := Rat.mul_nonneg hx hrest
    grind

theorem pEval_abs_bound {p : List Int} {x B : Rat} (hx0 : 0 ≤ x) (hxB : x ≤ B) :
    -(pEval (pAbs p) B) ≤ pEval p x ∧ pEval p x ≤ pEval (pAbs p) B := by
  induction p with
  | nil => simp [pAbs, pEval]
  | cons a rest ih =>
    simp only [pAbs, pEval_cons]
    have hB : 0 ≤ B := by grind
    have ha1 : -(Int.ofNat a.natAbs : Int) ≤ a ∧ a ≤ (Int.ofNat a.natAbs : Int) := by
      cases a with
      | ofNat _ => simp [Int.natAbs]
      | negSucc _ => simp [Int.natAbs]; omega
    have haR1 : -((Int.ofNat a.natAbs : Int) : Rat) ≤ (a : Rat) := by
      have := Rat.intCast_le_intCast.mpr ha1.1
      rw [Rat.intCast_neg] at this; exact this
    have haR2 : (a : Rat) ≤ ((Int.ofNat a.natAbs : Int) : Rat) := Rat.intCast_le_intCast.mpr ha1.2
    have hRnn : 0 ≤ pEval (pAbs rest) B := by
      apply pEval_nonneg_of_all_nonneg _ hB
      intro c hc
      clear ih ha1 haR1 haR2
      induction rest with
      | nil => cases hc
      | cons d ds ihd =>
        simp [pAbs] at hc
        cases hc with
        | inl h => subst h; exact Int.natCast_nonneg d.natAbs
        | inr h => exact ihd h
    have hmul1 : -(B * pEval (pAbs rest) B) ≤ x * pEval rest x := by
      have h1 : -(x * pEval (pAbs rest) B) ≤ x * pEval rest x := by
        have := Rat.mul_le_mul_of_nonneg_left ih.1 hx0
        grind
      have h2 : x * pEval (pAbs rest) B ≤ B * pEval (pAbs rest) B :=
        rat_mul_le_mul_of_nonneg_right hxB hRnn
      grind
    have hmul2 : x * pEval rest x ≤ B * pEval (pAbs rest) B := by
      have h1 : x * pEval rest x ≤ x * pEval (pAbs rest) B :=
        Rat.mul_le_mul_of_nonneg_left ih.2 hx0
      have h2 : x * pEval (pAbs rest) B ≤ B * pEval (pAbs rest) B :=
        rat_mul_le_mul_of_nonneg_right hxB hRnn
      grind
    grind

def pEval2 : List (List Int) → Rat → Rat → Rat
  | [], _, _ => 0
  | p :: rest, θ, h => pEval p θ + h * pEval2 rest θ h

def pAdd2 : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | p :: P, q :: Q => pAdd p q :: pAdd2 P Q

def pSub2 : List (List Int) → List (List Int) → List (List Int)
  | P, [] => P
  | [], q :: Q => pSub [] q :: pSub2 [] Q
  | p :: P, q :: Q => pSub p q :: pSub2 P Q

def pScale2 (s : Int) : List (List Int) → List (List Int)
  | [] => []
  | p :: P => pScale s p :: pScale2 s P

def pMulTheta : List (List Int) → List (List Int)
  | [] => []
  | p :: P => (0 :: p) :: pMulTheta P

def pShift : List Int → List (List Int)
  | [] => []
  | a :: rest =>
    let sr := pShift rest
    pAdd2 [[a]] (pAdd2 (pMulTheta sr) ([] :: sr))

theorem pEval2_add (P Q : List (List Int)) (θ h : Rat) :
    pEval2 (pAdd2 P Q) θ h = pEval2 P θ h + pEval2 Q θ h := by
  induction P generalizing Q with
  | nil => simp [pAdd2, pEval2]; grind
  | cons p P ih =>
    cases Q with
    | nil => simp [pAdd2, pEval2]; grind
    | cons q Q => simp only [pAdd2, pEval2, pEval_add, ih]; grind

theorem pEval2_sub (P Q : List (List Int)) (θ h : Rat) :
    pEval2 (pSub2 P Q) θ h = pEval2 P θ h - pEval2 Q θ h := by
  induction P generalizing Q with
  | nil =>
    induction Q with
    | nil => simp [pSub2, pEval2]; grind
    | cons q Q ihq => simp only [pSub2, pEval2, pEval_sub, pEval_nil, ihq]; grind
  | cons p P ih =>
    cases Q with
    | nil => simp [pSub2, pEval2]; grind
    | cons q Q => simp only [pSub2, pEval2, pEval_sub, ih]; grind

theorem pEval2_scale (s : Int) (P : List (List Int)) (θ h : Rat) :
    pEval2 (pScale2 s P) θ h = (s : Rat) * pEval2 P θ h := by
  induction P with
  | nil => simp [pScale2, pEval2]
  | cons p P ih => simp only [pScale2, pEval2, pEval_scale, ih]; grind

theorem pEval2_mulTheta (P : List (List Int)) (θ h : Rat) :
    pEval2 (pMulTheta P) θ h = θ * pEval2 P θ h := by
  induction P with
  | nil => simp [pMulTheta, pEval2]
  | cons p P ih => simp only [pMulTheta, pEval2, pEval_cons, ih]; grind

theorem pEval2_shift (p : List Int) (θ h : Rat) :
    pEval p (θ + h) = pEval2 (pShift p) θ h := by
  induction p with
  | nil => simp [pShift, pEval, pEval2]
  | cons a rest ih =>
    simp only [pEval_cons, pShift, pEval2_add, pEval2_mulTheta, ih]
    have h1 : pEval2 [[a]] θ h = (a : Rat) := by simp [pEval2, pEval]; grind
    have h2 : pEval2 ([] :: pShift rest) θ h = h * pEval2 (pShift rest) θ h := by simp [pEval2, pEval]; grind
    rw [h1, h2]; grind

def pEvalFracInt (num den : Int) : List Int → Int × Int
  | [] => (0, 1)
  | a :: rest =>
    let (v, d) := pEvalFracInt num den rest
    (a * (den * d) + num * v, den * d)

theorem pEvalFracInt_sound (num den : Int) (hden : (0 : Int) < den) :
    ∀ (p : List Int),
      (0 : Int) < (pEvalFracInt num den p).2 ∧
      ((pEvalFracInt num den p).1 : Rat) = ((pEvalFracInt num den p).2 : Rat) * pEval p ((num : Rat) / (den : Rat))
  | [] => by simp [pEvalFracInt, pEval]
  | a :: rest => by
    have ih := pEvalFracInt_sound num den hden rest
    unfold pEvalFracInt
    simp only [pEval_cons]
    refine ⟨Int.mul_pos hden ih.1, ?_⟩
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, ih.2]
    have hdne : (den : Rat) ≠ 0 := by have := intCast_pos hden; grind
    rw [Rat.div_def]
    have hc := Rat.mul_inv_cancel (den : Rat) hdne
    grind

def pEvalAbsFracInt (num den : Int) : List Int → Int × Int
  | [] => (0, 1)
  | a :: rest =>
    let (v, d) := pEvalAbsFracInt num den rest
    (Int.ofNat a.natAbs * (den * d) + num * v, den * d)

theorem pEvalAbsFracInt_sound (num den : Int) (hden : (0 : Int) < den) :
    ∀ (p : List Int),
      (0 : Int) < (pEvalAbsFracInt num den p).2 ∧
      ((pEvalAbsFracInt num den p).1 : Rat) = ((pEvalAbsFracInt num den p).2 : Rat) * pEval (pAbs p) ((num : Rat) / (den : Rat))
  | [] => by simp [pEvalAbsFracInt, pAbs, pEval]
  | a :: rest => by
    have ih := pEvalAbsFracInt_sound num den hden rest
    unfold pEvalAbsFracInt
    simp only [pAbs, pEval_cons]
    refine ⟨Int.mul_pos hden ih.1, ?_⟩
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, ih.2]
    have hdne : (den : Rat) ≠ 0 := by have := intCast_pos hden; grind
    rw [Rat.div_def]
    have hc := Rat.mul_inv_cancel (den : Rat) hdne
    grind

def pEval2BoundInt (tNum tDen hNum hDen : Int) : List (List Int) → Int × Int
  | [] => (0, 1)
  | p :: rest =>
    let (v1, d1) := pEvalAbsFracInt tNum tDen p
    let (v2, d2) := pEval2BoundInt tNum tDen hNum hDen rest
    (v1 * (hDen * d2) + hNum * v2 * d1, d1 * (hDen * d2))

theorem pEval2BoundInt_sound {tNum tDen hNum hDen : Int}
    (htNum : (0 : Int) ≤ tNum) (htDen : (0 : Int) < tDen)
    (hhNum : (0 : Int) ≤ hNum) (hhDen : (0 : Int) < hDen)
    {θ h : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (tNum : Rat) / (tDen : Rat))
    (hh0 : 0 ≤ h) (hh1 : h ≤ (hNum : Rat) / (hDen : Rat)) :
    ∀ cols : List (List Int),
      (0 : Int) < (pEval2BoundInt tNum tDen hNum hDen cols).2 ∧
      -(((pEval2BoundInt tNum tDen hNum hDen cols).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen cols).2 : Rat)) ≤ pEval2 cols θ h ∧
      pEval2 cols θ h ≤ ((pEval2BoundInt tNum tDen hNum hDen cols).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen cols).2 : Rat)
  | [] => by simp [pEval2BoundInt, pEval2]; grind
  | p :: rest => by
    have ih := pEval2BoundInt_sound htNum htDen hhNum hhDen hθ0 hθ1 hh0 hh1 rest
    have hp := pEvalAbsFracInt_sound tNum tDen htDen p
    unfold pEval2BoundInt
    have hd_pos : (0 : Int) < (pEvalAbsFracInt tNum tDen p).2 * (hDen * (pEval2BoundInt tNum tDen hNum hDen rest).2) :=
      Int.mul_pos hp.1 (Int.mul_pos hhDen ih.1)
    have hfrac : (((pEvalAbsFracInt tNum tDen p).1 * (hDen * (pEval2BoundInt tNum tDen hNum hDen rest).2) +
                   hNum * (pEval2BoundInt tNum tDen hNum hDen rest).1 * (pEvalAbsFracInt tNum tDen p).2 : Int) : Rat) /
                 (((pEvalAbsFracInt tNum tDen p).2 * (hDen * (pEval2BoundInt tNum tDen hNum hDen rest).2) : Int) : Rat)
               = pEval (pAbs p) ((tNum : Rat) / (tDen : Rat)) +
                 ((hNum : Rat) / (hDen : Rat)) *
                 (((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat)) := by
      have hd1ne : ((pEvalAbsFracInt tNum tDen p).2 : Rat) ≠ 0 := by have := intCast_pos hp.1; grind
      have hhDne : (hDen : Rat) ≠ 0 := by have := intCast_pos hhDen; grind
      have hd2ne : ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat) ≠ 0 := by have := intCast_pos ih.1; grind
      have hprod_ne : ((pEvalAbsFracInt tNum tDen p).2 : Rat) * ((hDen : Rat) * ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat)) ≠ 0 := by
        have := intCast_pos hd_pos; rw [Rat.intCast_mul, Rat.intCast_mul] at this; grind
      have hc1 := Rat.mul_inv_cancel ((pEvalAbsFracInt tNum tDen p).2 : Rat) hd1ne
      have hch := Rat.mul_inv_cancel (hDen : Rat) hhDne
      have hc2 := Rat.mul_inv_cancel ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat) hd2ne
      have hcp := Rat.mul_inv_cancel (((pEvalAbsFracInt tNum tDen p).2 : Rat) * ((hDen : Rat) * ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat))) hprod_ne
      have hinv : (((pEvalAbsFracInt tNum tDen p).2 : Rat) * ((hDen : Rat) * ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat)))⁻¹
                = ((pEvalAbsFracInt tNum tDen p).2 : Rat)⁻¹ * ((hDen : Rat)⁻¹ * ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat)⁻¹) := by grind
      simp only [Rat.intCast_add, Rat.intCast_mul]
      rw [hp.2, Rat.div_def, Rat.div_def, Rat.div_def, hinv]
      grind
    refine ⟨hd_pos, ?_, ?_⟩
    · rw [hfrac]; simp only [pEval2]
      have hbp := pEval_abs_bound hθ0 hθ1 (p := p)
      have hBnn : 0 ≤ ((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat) := by grind
      have hhm1 : -(h * (((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat))) ≤ h * pEval2 rest θ h := by
        have := Rat.mul_le_mul_of_nonneg_left ih.2.1 hh0; grind
      have hhm2 := rat_mul_le_mul_of_nonneg_right hh1 hBnn
      grind
    · rw [hfrac]; simp only [pEval2]
      have hbp := pEval_abs_bound hθ0 hθ1 (p := p)
      have hBnn : 0 ≤ ((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat) := by grind
      have hhm1 := Rat.mul_le_mul_of_nonneg_left ih.2.2 hh0
      have hhm2 := rat_mul_le_mul_of_nonneg_right hh1 hBnn
      grind

theorem int_ediv_le_rat (a b : Int) (hb : (0 : Int) < b) :
    ((a.ediv b : Int) : Rat) ≤ (a : Rat) / (b : Rat) := by
  have hmod : b * a.ediv b + a.emod b = a := Int.mul_ediv_add_emod a b
  have hrem_nn : (0 : Int) ≤ a.emod b := Int.emod_nonneg a (by omega)
  have hle : b * a.ediv b ≤ a := by omega
  have hR := Rat.intCast_le_intCast.mpr hle
  rw [Rat.intCast_mul] at hR
  rw [rat_le_div_iff_mul_le (intCast_pos hb)]; grind

theorem rat_le_int_cdiv (a b : Int) (hb : (0 : Int) < b) :
    (a : Rat) / (b : Rat) ≤ (((a + b - 1).ediv b : Int) : Rat) := by
  have hmod : b * (a + b - 1).ediv b + (a + b - 1).emod b = a + b - 1 := Int.mul_ediv_add_emod (a + b - 1) b
  have hrem_lt : (a + b - 1).emod b < b := Int.emod_lt_of_pos (a + b - 1) hb
  have hle : a ≤ b * ((a + b - 1).ediv b) := by omega
  have hR := Rat.intCast_le_intCast.mpr hle
  rw [Rat.intCast_mul] at hR
  rw [rat_div_le_iff_le_mul (intCast_pos hb)]; grind

def pEvalBox (xNum xDen : Int) : List Int → Int × Int
  | [] => (0, 0)
  | a :: rest =>
    let (lo, hi) := pEvalBox xNum xDen rest
    (a + (xNum * lo).ediv xDen, a + (xNum * hi + xDen - 1).ediv xDen)

theorem pEvalBox_sound (xNum xDen : Int) (hx : (0 : Int) ≤ xNum) (hd : (0 : Int) < xDen) :
    ∀ p : List Int,
      ((pEvalBox xNum xDen p).1 : Rat) ≤ pEval p ((xNum : Rat) / (xDen : Rat)) ∧
      pEval p ((xNum : Rat) / (xDen : Rat)) ≤ ((pEvalBox xNum xDen p).2 : Rat)
  | [] => by simp [pEvalBox, pEval]
  | a :: rest => by
    have ih := pEvalBox_sound xNum xDen hx hd rest
    unfold pEvalBox; simp only [pEval_cons, Rat.intCast_add]
    have hxR : (0 : Rat) ≤ (xNum : Rat) / (xDen : Rat) := rat_frac_nonneg hx hd
    have h1 := int_ediv_le_rat (xNum * (pEvalBox xNum xDen rest).1) xDen hd
    have h2 := rat_le_int_cdiv (xNum * (pEvalBox xNum xDen rest).2) xDen hd
    have hm1 := Rat.mul_le_mul_of_nonneg_left ih.1 hxR
    have hm2 := Rat.mul_le_mul_of_nonneg_left ih.2 hxR
    rw [Rat.intCast_mul] at h1 h2
    simp only [Rat.div_def] at h1 h2 hm1 hm2
    grind

def boxAdd (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)
def boxSub (a b : Int × Int) : Int × Int := (a.1 - b.2, a.2 - b.1)

def boxMul (a b : Int × Int) : Int × Int :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  let lo := min p1 (min p2 (min p3 p4))
  let hi := max p1 (max p2 (max p3 p4))
  (lo.ediv D_box_int, (hi + D_box_int - 1).ediv D_box_int)

def boxScaleE (c : Int) (a : Int × Int) : Int × Int :=
  let p1 := c * a.1
  let p2 := c * a.2
  let lo := min p1 p2
  let hi := max p1 p2
  (lo.ediv D_E_int, (hi + D_E_int - 1).ediv D_E_int)

def boxQiMul (x y : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  (boxSub (boxMul x.1 y.1) (boxMul x.2 y.2), boxAdd (boxMul x.1 y.2) (boxMul x.2 y.1))

def inBox (b : Int × Int) (x : Rat) : Prop :=
  (b.1 : Rat) / (D_box_int : Rat) ≤ x ∧ x ≤ (b.2 : Rat) / (D_box_int : Rat)

def inQiBox (b : (Int × Int) × (Int × Int)) (z : Qi) : Prop :=
  inBox b.1 z.re ∧ inBox b.2 z.im

theorem boxAdd_sound {a b : Int × Int} {x y : Rat} (hx : inBox a x) (hy : inBox b y) :
    inBox (boxAdd a b) (x + y) := by
  unfold inBox boxAdd at *; simp only [Rat.intCast_add, Rat.div_def] at *; grind

theorem boxSub_sound {a b : Int × Int} {x y : Rat} (hx : inBox a x) (hy : inBox b y) :
    inBox (boxSub a b) (x - y) := by
  unfold inBox boxSub at *; simp only [Rat.intCast_sub, Rat.div_def] at *; grind

theorem rat_mul_box_corners {a1 a2 b1 b2 x y : Rat}
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (a1 * b1) (min (a1 * b2) (min (a2 * b1) (a2 * b2))) ≤ x * y ∧
    x * y ≤ max (a1 * b1) (max (a1 * b2) (max (a2 * b1) (a2 * b2))) := by
  let m := min (a1 * b1) (min (a1 * b2) (min (a2 * b1) (a2 * b2)))
  let M := max (a1 * b1) (max (a1 * b2) (max (a2 * b1) (a2 * b2)))
  have hm1 : m ≤ a1 * b1 := rat_min_le_left _ _
  have hm2 : m ≤ a1 * b2 := Rat.le_trans (rat_min_le_right _ _) (rat_min_le_left _ _)
  have hm3 : m ≤ a2 * b1 := Rat.le_trans (rat_min_le_right _ _) (Rat.le_trans (rat_min_le_right _ _) (rat_min_le_left _ _))
  have hm4 : m ≤ a2 * b2 := Rat.le_trans (rat_min_le_right _ _) (Rat.le_trans (rat_min_le_right _ _) (rat_min_le_right _ _))
  have hM1 : a1 * b1 ≤ M := rat_le_max_left _ _
  have hM2 : a1 * b2 ≤ M := Rat.le_trans (rat_le_max_left _ _) (rat_le_max_right _ _)
  have hM3 : a2 * b1 ≤ M := Rat.le_trans (rat_le_max_left _ _) (Rat.le_trans (rat_le_max_right _ _) (rat_le_max_right _ _))
  have hM4 : a2 * b2 ≤ M := Rat.le_trans (rat_le_max_right _ _) (Rat.le_trans (rat_le_max_right _ _) (rat_le_max_right _ _))
  have h1 : 0 ≤ (x - a1) * (y - b1) := Rat.mul_nonneg (by grind) (by grind)
  have h2 : 0 ≤ (x - a1) * (b2 - y) := Rat.mul_nonneg (by grind) (by grind)
  have h3 : 0 ≤ (a2 - x) * (y - b1) := Rat.mul_nonneg (by grind) (by grind)
  have h4 : 0 ≤ (a2 - x) * (b2 - y) := Rat.mul_nonneg (by grind) (by grind)
  by_cases ha : a1 = a2
  · have hxeq : x = a1 := by grind
    rw [hxeq]
    by_cases hsign : 0 ≤ a1
    · exact ⟨Rat.le_trans hm1 (Rat.mul_le_mul_of_nonneg_left hy1 hsign),
             Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hy2 hsign) hM2⟩
    · have hneg : 0 ≤ -a1 := by grind
      have hl := Rat.mul_le_mul_of_nonneg_left hy1 hneg
      have hr := Rat.mul_le_mul_of_nonneg_left hy2 hneg
      exact ⟨Rat.le_trans hm2 (by grind), Rat.le_trans (by grind) hM1⟩
  · have hda : 0 < a2 - a1 := by grind
    by_cases hb : b1 = b2
    · have hyeq : y = b1 := by grind
      rw [hyeq]
      by_cases hsign : 0 ≤ b1
      · exact ⟨Rat.le_trans hm1 (rat_mul_le_mul_of_nonneg_right hx1 hsign),
               Rat.le_trans (rat_mul_le_mul_of_nonneg_right hx2 hsign) hM3⟩
      · have hneg : 0 ≤ -b1 := by grind
        have hl := rat_mul_le_mul_of_nonneg_right hx1 hneg
        have hr := rat_mul_le_mul_of_nonneg_right hx2 hneg
        exact ⟨Rat.le_trans hm3 (by grind), Rat.le_trans (by grind) hM1⟩
    · have hdb : 0 < b2 - b1 := by grind
      have hda_db : 0 < (a2 - a1) * (b2 - b1) := Rat.mul_pos hda hdb
      have hconv : (a2 - x) * (b2 - y) * (a1 * b1) + (a2 - x) * (y - b1) * (a1 * b2) + (x - a1) * (b2 - y) * (a2 * b1) + (x - a1) * (y - b1) * (a2 * b2)
                 = (a2 - a1) * (b2 - b1) * (x * y) := by grind
      constructor
      · apply rat_le_of_mul_le_mul_left hda_db
        rw [← hconv]
        have hw1 := Rat.mul_le_mul_of_nonneg_left hm1 h4
        have hw2 := Rat.mul_le_mul_of_nonneg_left hm2 h3
        have hw3 := Rat.mul_le_mul_of_nonneg_left hm3 h2
        have hw4 := Rat.mul_le_mul_of_nonneg_left hm4 h1
        grind
      · apply rat_le_of_mul_le_mul_left hda_db
        rw [← hconv]
        have hw1 := Rat.mul_le_mul_of_nonneg_left hM1 h4
        have hw2 := Rat.mul_le_mul_of_nonneg_left hM2 h3
        have hw3 := Rat.mul_le_mul_of_nonneg_left hM3 h2
        have hw4 := Rat.mul_le_mul_of_nonneg_left hM4 h1
        grind

theorem boxMul_sound {a b : Int × Int} {x y : Rat} (hx : inBox a x) (hy : inBox b y) :
    inBox (boxMul a b) (x * y) := by
  have hc := rat_mul_box_corners hx.1 hx.2 hy.1 hy.2
  unfold inBox boxMul
  let p1 := a.1 * b.1; let p2 := a.1 * b.2; let p3 := a.2 * b.1; let p4 := a.2 * b.2
  let lo := min p1 (min p2 (min p3 p4))
  let hi := max p1 (max p2 (max p3 p4))
  have hDpos : (0 : Rat) < (D_box_int : Rat) := intCast_pos (by decide)
  have hDinv2_nn : (0 : Rat) ≤ (D_box_int : Rat)⁻¹ * (D_box_int : Rat)⁻¹ := rat_sq_nonneg _
  have hinv2 : ((D_box_int : Rat) * (D_box_int : Rat))⁻¹ = (D_box_int : Rat)⁻¹ * (D_box_int : Rat)⁻¹ := by
    have hcD := Rat.mul_inv_cancel (D_box_int : Rat) (by grind)
    have hcD2 := Rat.mul_inv_cancel ((D_box_int : Rat) * (D_box_int : Rat)) (by grind)
    grind
  have hlo_le : (lo : Rat) / ((D_box_int : Rat) * (D_box_int : Rat)) ≤ x * y := by
    have h1 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold lo; omega : lo ≤ p1)) hDinv2_nn
    have h2 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold lo; omega : lo ≤ p2)) hDinv2_nn
    have h3 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold lo; omega : lo ≤ p3)) hDinv2_nn
    have h4 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold lo; omega : lo ≤ p4)) hDinv2_nn
    dsimp only [p1, p2, p3, p4] at h1 h2 h3 h4
    simp only [Rat.intCast_mul, Rat.div_def] at h1 h2 h3 h4 hc ⊢
    rw [hinv2]
    exact Rat.le_trans (rat_le_min4 _ _ _ _ _ (by grind) (by grind) (by grind) (by grind)) hc.1
  have hhi_ge : x * y ≤ (hi : Rat) / ((D_box_int : Rat) * (D_box_int : Rat)) := by
    have h1 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold hi; omega : p1 ≤ hi)) hDinv2_nn
    have h2 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold hi; omega : p2 ≤ hi)) hDinv2_nn
    have h3 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold hi; omega : p3 ≤ hi)) hDinv2_nn
    have h4 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold hi; omega : p4 ≤ hi)) hDinv2_nn
    dsimp only [p1, p2, p3, p4] at h1 h2 h3 h4
    simp only [Rat.intCast_mul, Rat.div_def] at h1 h2 h3 h4 hc ⊢
    rw [hinv2]
    exact Rat.le_trans hc.2 (rat_max4_le _ _ _ _ _ (by grind) (by grind) (by grind) (by grind))
  have hd1 := rat_div_le_div_of_pos (int_ediv_le_rat lo D_box_int (by decide)) hDpos
  have hd2 := rat_div_le_div_of_pos (rat_le_int_cdiv hi D_box_int (by decide)) hDpos
  have heq_div : ∀ q : Rat, q / (D_box_int : Rat) / (D_box_int : Rat) = q / ((D_box_int : Rat) * (D_box_int : Rat)) := by
    intro q; simp only [Rat.div_def]; rw [hinv2]; grind
  rw [heq_div] at hd1 hd2
  exact ⟨Rat.le_trans hd1 hlo_le, Rat.le_trans hhi_ge hd2⟩

theorem boxScaleE_sound (c : Int) {a : Int × Int} {x : Rat} (hx : inBox a x) :
    inBox (boxScaleE c a) (((c : Rat) / (D_E_int : Rat)) * x) := by
  have hc := rat_mul_box_corners (a1 := (c : Rat) / (D_E_int : Rat)) (a2 := (c : Rat) / (D_E_int : Rat))
               (x := (c : Rat) / (D_E_int : Rat)) (rat_le_refl _) (rat_le_refl _) hx.1 hx.2
  unfold inBox boxScaleE
  let p1 := c * a.1; let p2 := c * a.2
  let lo := min p1 p2; let hi := max p1 p2
  have hDBpos : (0 : Rat) < (D_box_int : Rat) := intCast_pos (by decide)
  have hDEpos : (0 : Rat) < (D_E_int : Rat) := intCast_pos (by decide)
  have hinv_nn : (0 : Rat) ≤ (D_E_int : Rat)⁻¹ * (D_box_int : Rat)⁻¹ :=
    Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hDEpos)) (Rat.le_of_lt (Rat.inv_pos.mpr hDBpos))
  have hinv_eq : ((D_E_int : Rat) * (D_box_int : Rat))⁻¹ = (D_E_int : Rat)⁻¹ * (D_box_int : Rat)⁻¹ := by
    have h1 := Rat.mul_inv_cancel (D_E_int : Rat) (by grind)
    have h2 := Rat.mul_inv_cancel (D_box_int : Rat) (by grind)
    have h3 := Rat.mul_inv_cancel ((D_E_int : Rat) * (D_box_int : Rat)) (by grind)
    grind
  have hlo_le : (lo : Rat) / ((D_E_int : Rat) * (D_box_int : Rat)) ≤ ((c : Rat) / (D_E_int : Rat)) * x := by
    have h1 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold lo; omega : lo ≤ p1)) hinv_nn
    have h2 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold lo; omega : lo ≤ p2)) hinv_nn
    dsimp only [p1, p2] at h1 h2; simp only [Rat.intCast_mul, Rat.div_def] at h1 h2 hc ⊢; rw [hinv_eq]
    exact Rat.le_trans (rat_le_min4 _ _ _ _ _ (by grind) (by grind) (by grind) (by grind)) hc.1
  have hhi_ge : ((c : Rat) / (D_E_int : Rat)) * x ≤ (hi : Rat) / ((D_E_int : Rat) * (D_box_int : Rat)) := by
    have h1 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold hi; omega : p1 ≤ hi)) hinv_nn
    have h2 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold hi; omega : p2 ≤ hi)) hinv_nn
    dsimp only [p1, p2] at h1 h2; simp only [Rat.intCast_mul, Rat.div_def] at h1 h2 hc ⊢; rw [hinv_eq]
    exact Rat.le_trans hc.2 (rat_max4_le _ _ _ _ _ (by grind) (by grind) (by grind) (by grind))
  have hed1 := rat_div_le_div_of_pos (int_ediv_le_rat lo D_E_int (by decide)) hDBpos
  have hed2 := rat_div_le_div_of_pos (rat_le_int_cdiv hi D_E_int (by decide)) hDBpos
  have heq_d : ∀ q : Rat, q / (D_E_int : Rat) / (D_box_int : Rat) = q / ((D_E_int : Rat) * (D_box_int : Rat)) := by
    intro q; simp only [Rat.div_def]; rw [hinv_eq]; grind
  rw [heq_d] at hed1 hed2
  exact ⟨Rat.le_trans hed1 hlo_le, Rat.le_trans hhi_ge hed2⟩

theorem boxQiMul_sound {bx by_ : (Int × Int) × (Int × Int)} {z w : Qi}
    (hz : inQiBox bx z) (hw : inQiBox by_ w) : inQiBox (boxQiMul bx by_) (z * w) :=
  ⟨boxSub_sound (boxMul_sound hz.1 hw.1) (boxMul_sound hz.2 hw.2),
   boxAdd_sound (boxMul_sound hz.1 hw.2) (boxMul_sound hz.2 hw.1)⟩

def scalePolyBox (D_scale : Int) (b : Int × Int) : Int × Int :=
  ((b.1 * D_box_int).ediv D_scale, (b.2 * D_box_int + D_scale - 1).ediv D_scale)

theorem scalePolyBox_sound {D_scale : Int} (hD : (0 : Int) < D_scale) {b : Int × Int} {v : Rat}
    (hv1 : (b.1 : Rat) ≤ v) (hv2 : v ≤ (b.2 : Rat)) :
    inBox (scalePolyBox D_scale b) (v / (D_scale : Rat)) := by
  unfold inBox scalePolyBox
  have hDs := intCast_pos hD
  have hDb := intCast_pos (a := D_box_int) (by decide)
  have h1d := rat_div_le_div_of_pos (int_ediv_le_rat (b.1 * D_box_int) D_scale hD) hDb
  have h2d := rat_div_le_div_of_pos (rat_le_int_cdiv (b.2 * D_box_int) D_scale hD) hDb
  have hcB := Rat.mul_inv_cancel (D_box_int : Rat) (by grind)
  have hL : ((b.1 * D_box_int : Int) : Rat) / (D_scale : Rat) / (D_box_int : Rat) = (b.1 : Rat) / (D_scale : Rat) := by
    rw [Rat.intCast_mul]; simp only [Rat.div_def]; grind
  have hR : ((b.2 * D_box_int : Int) : Rat) / (D_scale : Rat) / (D_box_int : Rat) = (b.2 : Rat) / (D_scale : Rat) := by
    rw [Rat.intCast_mul]; simp only [Rat.div_def]; grind
  rw [hL] at h1d; rw [hR] at h2d
  exact ⟨Rat.le_trans h1d (rat_div_le_div_of_pos hv1 hDs), Rat.le_trans (rat_div_le_div_of_pos hv2 hDs) h2d⟩

/-! ## Section 4: Pythagorean Phase-Cones & Fused 1D Fejér-Riesz-Lukács Arc SOS Checkers -/

structure ConeData where
  x1 : Int
  y1 : Int
  d1 : Int
  x2 : Int
  y2 : Int
  d2 : Int
deriving DecidableEq

structure Psd3WData where
  D_pqW : Int
  Wmax_num : Int
  sr_num : List Int
  pr_num : List Int
  qr_num : List Int
  PW : List (Int × Int)
  QW : List (Int × Int)
  blocks : List (Int × List (Int × List Int))

structure LeafCert where
  cones : List (Option ConeData)
  D_pqK : Int
  D_pqG : Int
  w0_num : Int
  M_base_num : Int
  delta_M_num : Int
  wp_num : List Int
  wm_num : List Int
  ur_num : List Int
  vr_num : List Int
  ar_num : List Int
  br_num : List Int
  u_eff_num : List Int
  v_eff_num : List Int
  PKr : List Int
  QKr : List Int
  PG : List (Int × Int)
  QG : List (Int × Int)
  psd : Option Psd3WData

def inCone (x1 y1 x2 y2 : Int) (z : Qi) : Prop :=
  0 ≤ (x1 : Rat) * z.im - (y1 : Rat) * z.re ∧
  0 ≤ z.re * (y2 : Rat) - z.im * (x2 : Rat)

def rayQi (x y d : Int) : Qi :=
  ⟨(x : Rat) / (d : Rat), (y : Rat) / (d : Rat)⟩

theorem rayQi_normSq {x y d : Int} (hd : (0 : Int) < d) (hpyth : x * x + y * y = d * d) :
    (rayQi x y d).normSq = 1 := by
  unfold rayQi Qi.normSq; simp only []
  have hd_ne : (d : Rat) ≠ 0 := by have := intCast_pos hd; grind
  have hcd := Rat.mul_inv_cancel (d : Rat) hd_ne
  have hR := Rat.intCast_le_intCast.mpr (Int.le_of_eq hpyth)
  have hR2 := Rat.intCast_le_intCast.mpr (Int.le_of_eq hpyth.symm)
  have hEq : (x : Rat) * (x : Rat) + (y : Rat) * (y : Rat) = (d : Rat) * (d : Rat) := by
    simp only [Rat.intCast_add, Rat.intCast_mul] at hR hR2; grind
  rw [Rat.div_def, Rat.div_def]
  have h1 : (x : Rat) * (d : Rat)⁻¹ * ((x : Rat) * (d : Rat)⁻¹)
          + (y : Rat) * (d : Rat)⁻¹ * ((y : Rat) * (d : Rat)⁻¹)
          = ((x : Rat) * (x : Rat) + (y : Rat) * (y : Rat)) * ((d : Rat)⁻¹ * (d : Rat)⁻¹) := by grind
  rw [h1, hEq]; grind

theorem split4_cases (z : Qi) :
    inCone 1 0 0 1 z ∨ inCone 0 1 (-1) 0 z ∨ inCone (-1) 0 0 (-1) z ∨ inCone 0 (-1) 1 0 z := by
  unfold inCone
  by_cases hx : 0 ≤ z.re <;> by_cases hy : 0 ≤ z.im
  · left; grind
  · right; right; right; grind
  · right; left; grind
  · right; right; left; grind

theorem split4_rot_cases (z : Qi) :
    inCone 21 20 (-20) 21 z ∨ inCone (-20) 21 (-21) (-20) z ∨
    inCone (-21) (-20) 20 (-21) z ∨ inCone 20 (-21) 21 20 z := by
  unfold inCone
  by_cases h1 : 0 ≤ (21 : Rat) * z.im - (20 : Rat) * z.re <;>
  by_cases h2 : 0 ≤ (-20 : Rat) * z.im - (21 : Rat) * z.re
  · right; left; grind
  · left; grind
  · right; right; left; grind
  · right; right; right; grind

theorem bisect_cases (mx my : Int) {x1 y1 x2 y2 : Int} {z : Qi}
    (h : inCone x1 y1 x2 y2 z) :
    inCone x1 y1 mx my z ∨ inCone mx my x2 y2 z := by
  unfold inCone at *
  by_cases hm : 0 ≤ (mx : Rat) * z.im - (my : Rat) * z.re
  · right; exact ⟨hm, h.2⟩
  · left; exact ⟨h.1, by grind⟩

theorem cone_ray_dot_le {wp d x y a b : Int} (hd : (0 : Int) < d)
    (hc : 2 * wp * d ≤ a * x + b * y) :
    ((2 * wp : Int) : Rat) / (D_coeff_int : Rat)
    ≤ Qi.dot ⟨(a : Rat) / (D_coeff_int : Rat), (b : Rat) / (D_coeff_int : Rat)⟩ (rayQi x y d) := by
  have hDpos : (0 : Rat) < (D_coeff_int : Rat) := intCast_pos (by decide)
  have hd_pos : (0 : Rat) < (d : Rat) := intCast_pos hd
  have hcd := Rat.mul_inv_cancel (d : Rat) (by grind)
  have hR := Rat.intCast_le_intCast.mpr hc
  simp only [Rat.intCast_add, Rat.intCast_mul] at hR
  have hinv_nn : 0 ≤ (D_coeff_int : Rat)⁻¹ * (d : Rat)⁻¹ :=
    Rat.mul_nonneg (by have := Rat.inv_pos.mpr hDpos; grind) (by have := Rat.inv_pos.mpr hd_pos; grind)
  have hm := rat_mul_le_mul_of_nonneg_right hR hinv_nn
  unfold Qi.dot rayQi; simp only [Rat.div_def, Rat.intCast_mul] at *
  have hL : ((2 : Int) : Rat) * (wp : Rat) * (d : Rat) * ((D_coeff_int : Rat)⁻¹ * (d : Rat)⁻¹)
          = ((2 : Int) : Rat) * (wp : Rat) * (D_coeff_int : Rat)⁻¹ := by grind
  have hRR : ((a : Rat) * (x : Rat) + (b : Rat) * (y : Rat)) * ((D_coeff_int : Rat)⁻¹ * (d : Rat)⁻¹)
           = (a : Rat) * (D_coeff_int : Rat)⁻¹ * ((x : Rat) * (d : Rat)⁻¹)
           + (b : Rat) * (D_coeff_int : Rat)⁻¹ * ((y : Rat) * (d : Rat)⁻¹) := by grind
  rw [hL, hRR] at hm
  exact hm

theorem cone_wp_bound {x1 y1 d1 x2 y2 d2 wp a b : Int} {w : Qi}
    (hd1 : (0 : Int) < d1) (hd2 : (0 : Int) < d2)
    (hp1 : x1 * x1 + y1 * y1 = d1 * d1) (hp2 : x2 * x2 + y2 * y2 = d2 * d2)
    (hdet : (0 : Int) < x1 * y2 - y1 * x2)
    (hwp : (0 : Int) ≤ wp)
    (hc1 : 2 * wp * d1 ≤ a * x1 + b * y1)
    (hc2 : 2 * wp * d2 ≤ a * x2 + b * y2)
    (hcone : inCone x1 y1 x2 y2 (w * w)) :
    ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) * w.normSq
    ≤ Qi.dot ⟨(a : Rat) / (D_coeff_int : Rat), (b : Rat) / (D_coeff_int : Rat)⟩ (w * w) := by
  let z := w * w
  let det : Rat := (x1 : Rat) * (y2 : Rat) - (y1 : Rat) * (x2 : Rat)
  have hdet_pos : 0 < det := by
    have h := intCast_pos hdet
    simp only [Rat.intCast_sub, Rat.intCast_mul] at h
    exact h
  have hcdet := Rat.mul_inv_cancel det (by grind)
  have hd1_pos : (0 : Rat) < (d1 : Rat) := intCast_pos hd1
  have hd2_pos : (0 : Rat) < (d2 : Rat) := intCast_pos hd2
  have hcd1 := Rat.mul_inv_cancel (d1 : Rat) (by grind)
  have hcd2 := Rat.mul_inv_cancel (d2 : Rat) (by grind)
  let t1 : Rat := ((z.re * (y2 : Rat) - z.im * (x2 : Rat)) / det) * (d1 : Rat)
  let t2 : Rat := (((x1 : Rat) * z.im - (y1 : Rat) * z.re) / det) * (d2 : Rat)
  have ht1_nn : 0 ≤ t1 := Rat.mul_nonneg (rat_div_nonneg hcone.2 hdet_pos) (by grind)
  have ht2_nn : 0 ≤ t2 := Rat.mul_nonneg (rat_div_nonneg hcone.1 hdet_pos) (by grind)
  let e1 := rayQi x1 y1 d1
  let e2 := rayQi x2 y2 d2
  have he1 : e1.normSq = 1 := rayQi_normSq hd1 hp1
  have he2 : e2.normSq = 1 := rayQi_normSq hd2 hp2
  have hz_decomp : z = Qi.smul t1 e1 + Qi.smul t2 e2 := by
    apply Qi.ext
    · rw [Qi.add_re]; unfold Qi.smul e1 e2 rayQi; simp only []
      show z.re = t1 * ((x1 : Rat) / (d1 : Rat)) + t2 * ((x2 : Rat) / (d2 : Rat))
      unfold t1 t2; simp only [Rat.div_def]
      have hre_id : (z.re * (y2 : Rat) - z.im * (x2 : Rat)) * (x1 : Rat)
                  + ((x1 : Rat) * z.im - (y1 : Rat) * z.re) * (x2 : Rat)
                  = z.re * det := by unfold det; grind
      have hstep : (z.re * (y2 : Rat) - z.im * (x2 : Rat)) * det⁻¹ * (d1 : Rat) * ((x1 : Rat) * (d1 : Rat)⁻¹)
                 + ((x1 : Rat) * z.im - (y1 : Rat) * z.re) * det⁻¹ * (d2 : Rat) * ((x2 : Rat) * (d2 : Rat)⁻¹)
                 = ((z.re * (y2 : Rat) - z.im * (x2 : Rat)) * (x1 : Rat)
                    + ((x1 : Rat) * z.im - (y1 : Rat) * z.re) * (x2 : Rat)) * det⁻¹ := by grind
      rw [hstep, hre_id]; grind
    · rw [Qi.add_im]; unfold Qi.smul e1 e2 rayQi; simp only []
      show z.im = t1 * ((y1 : Rat) / (d1 : Rat)) + t2 * ((y2 : Rat) / (d2 : Rat))
      unfold t1 t2; simp only [Rat.div_def]
      have him_id : (z.re * (y2 : Rat) - z.im * (x2 : Rat)) * (y1 : Rat)
                  + ((x1 : Rat) * z.im - (y1 : Rat) * z.re) * (y2 : Rat)
                  = z.im * det := by unfold det; grind
      have hstep : (z.re * (y2 : Rat) - z.im * (x2 : Rat)) * det⁻¹ * (d1 : Rat) * ((y1 : Rat) * (d1 : Rat)⁻¹)
                 + ((x1 : Rat) * z.im - (y1 : Rat) * z.re) * det⁻¹ * (d2 : Rat) * ((y2 : Rat) * (d2 : Rat)⁻¹)
                 = ((z.re * (y2 : Rat) - z.im * (x2 : Rat)) * (y1 : Rat)
                    + ((x1 : Rat) * z.im - (y1 : Rat) * z.re) * (y2 : Rat)) * det⁻¹ := by grind
      rw [hstep, him_id]; grind
  have hns1 : (Qi.smul t1 e1).normSq ≤ t1 * t1 := by rw [Qi.normSq_smul, he1]; grind
  have hns2 : (Qi.smul t2 e2).normSq ≤ t2 * t2 := by rw [Qi.normSq_smul, he2]; grind
  have hz_ns : z.normSq ≤ (t1 + t2) * (t1 + t2) := by
    rw [hz_decomp]; exact Qi.normSq_add_le ht1_nn ht2_nn hns1 hns2
  have hw_sq : w.normSq * w.normSq ≤ (t1 + t2) * (t1 + t2) := by
    have : z.normSq = w.normSq * w.normSq := Qi.normSq_mul w w
    rw [← this]; exact hz_ns
  have hw_le : w.normSq ≤ t1 + t2 := rat_le_of_sq_le (by grind) hw_sq
  let aQi : Qi := ⟨(a : Rat) / (D_coeff_int : Rat), (b : Rat) / (D_coeff_int : Rat)⟩
  have hDpos : (0 : Rat) < (D_coeff_int : Rat) := intCast_pos (by decide)
  have hwp_nn : 0 ≤ ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) :=
    rat_div_nonneg (intCast_nonneg (by omega)) hDpos
  have hdot1 : ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) ≤ Qi.dot aQi e1 := cone_ray_dot_le hd1 hc1
  have hdot2 : ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) ≤ Qi.dot aQi e2 := cone_ray_dot_le hd2 hc2
  have hstep1 := Rat.mul_le_mul_of_nonneg_left hw_le hwp_nn
  have hstep2 := rat_mul_le_mul_of_nonneg_right hdot1 ht1_nn
  have hstep3 := rat_mul_le_mul_of_nonneg_right hdot2 ht2_nn
  have hdot_lin : Qi.dot aQi z = Qi.dot aQi e1 * t1 + Qi.dot aQi e2 * t2 := by
    rw [hz_decomp]; unfold Qi.dot Qi.smul; rw [Qi.add_re, Qi.add_im]; simp only []; grind
  change ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) * w.normSq ≤ Qi.dot aQi z
  rw [hdot_lin]; grind

theorem int_mul_unit_le (a : Int) {x : Rat} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    (a : Rat) * x ≤ ((Int.ofNat a.natAbs : Int) : Rat) := by
  have habs : -(Int.ofNat a.natAbs : Int) ≤ a ∧ a ≤ (Int.ofNat a.natAbs : Int) := by
    cases a with
    | ofNat _ => simp [Int.natAbs]
    | negSucc _ => simp [Int.natAbs]; omega
  have hR1 : -((Int.ofNat a.natAbs : Int) : Rat) ≤ (a : Rat) := by
    have := Rat.intCast_le_intCast.mpr habs.1; rw [Rat.intCast_neg] at this; exact this
  have hR2 : (a : Rat) ≤ ((Int.ofNat a.natAbs : Int) : Rat) := Rat.intCast_le_intCast.mpr habs.2
  have hnn : (0 : Rat) ≤ ((Int.ofNat a.natAbs : Int) : Rat) := intCast_nonneg (Int.natCast_nonneg _)
  have hsq : ((a : Rat) * x) * ((a : Rat) * x) ≤ ((Int.ofNat a.natAbs : Int) : Rat) * ((Int.ofNat a.natAbs : Int) : Rat) := by
    have hm := rat_mul_le_mul (rat_sq_le_of_abs_le hR1 hR2) (rat_sq_le_of_abs_le hx1 hx2) (rat_sq_nonneg x) (Rat.mul_nonneg hnn hnn)
    grind
  exact rat_le_of_sq_le hnn hsq

theorem unit_pow_abs_le {z : Qi} (hz : z.normSq = 1) (r : Nat) :
    (-1 ≤ (z.pow r).re ∧ (z.pow r).re ≤ 1) ∧ (-1 ≤ (z.pow r).im ∧ (z.pow r).im ≤ 1) := by
  have h1 := Qi.normSq_pow_one hz r
  unfold Qi.normSq at h1
  have hr2 := rat_sq_nonneg (z.pow r).re
  have hi2 := rat_sq_nonneg (z.pow r).im
  exact ⟨rat_abs_le_of_sq_le (by grind) (by grind), rat_abs_le_of_sq_le (by grind) (by grind)⟩

theorem unit_trig_mul {z : Qi} (hz : z.normSq = 1) (r : Nat) (ha hb g u v : Rat) :
    (2 * ha * z.re + 2 * hb * z.im + g) * (u * (z.pow (r + 1)).re + v * (z.pow (r + 1)).im)
    = (ha * u + hb * v) * (z.pow r).re + (ha * v - hb * u) * (z.pow r).im
    + g * u * (z.pow (r + 1)).re + g * v * (z.pow (r + 1)).im
    + (ha * u - hb * v) * (z.pow (r + 2)).re + (ha * v + hb * u) * (z.pow (r + 2)).im := by
  have hp1 : z.pow (r + 1) = z * z.pow r := Qi.pow_succ z r
  have hp2 : z.pow (r + 2) = z * z.pow (r + 1) := Qi.pow_succ z (r + 1)
  have h1 : 2 * z.re * (z.pow (r + 1)).re = (z.pow (r + 2)).re + (z.pow r).re := by
    rw [hp2, hp1]; unfold Qi.normSq at hz; simp only [Qi.mul_re, Qi.mul_im]; grind
  have h2 : 2 * z.re * (z.pow (r + 1)).im = (z.pow (r + 2)).im + (z.pow r).im := by
    rw [hp2, hp1]; unfold Qi.normSq at hz; simp only [Qi.mul_re, Qi.mul_im]; grind
  have h3 : 2 * z.im * (z.pow (r + 1)).re = (z.pow (r + 2)).im - (z.pow r).im := by
    rw [hp2, hp1]; unfold Qi.normSq at hz; simp only [Qi.mul_re, Qi.mul_im]; grind
  have h4 : 2 * z.im * (z.pow (r + 1)).im = (z.pow r).re - (z.pow (r + 2)).re := by
    rw [hp2, hp1]; unfold Qi.normSq at hz; simp only [Qi.mul_re, Qi.mul_im]; grind
  grind

def evalRealPoly (z : Qi) : List Int → Qi
  | [] => Qi.zero
  | a :: rest => ⟨(a : Rat), 0⟩ + z * evalRealPoly z rest

def evalCosTrig (z : Qi) : Nat → List Int → Rat
  | _, [] => 0
  | r, u :: rest => (u : Rat) * (z.pow r).re + evalCosTrig z (r + 1) rest

def addCrossReal (a0 : Int) : List Int → List Int → List Int
  | [], acc => acc
  | a :: rest, [] => (a0 * a) :: addCrossReal a0 rest []
  | a :: rest, c :: acc => (c + a0 * a) :: addCrossReal a0 rest acc

def trigSqRealGo (c0 : Int) (acc : List Int) : List Int → Int × List Int
  | [] => (c0, acc)
  | a :: rest => trigSqRealGo (c0 + a * a) (addCrossReal a rest acc) rest

def mulLinRealGo (p2 p1 : Int) : List Int → List Int
  | [] => [p2 - p1, p1]
  | q :: rest => (p2 - p1 + q) :: mulLinRealGo p1 q rest

def mulLinReal (q0 : Int) (qs : List Int) : Int × List Int :=
  match mulLinRealGo 0 0 qs with
  | [] => (-q0, [q0])
  | c0 :: rest => (2 * c0 - q0, pAdd [q0] rest)

def trigErrRealTail (sc : Int) : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | wp :: wps, wm :: wms => Int.ofNat (sc * (wp - wm)).natAbs + trigErrRealTail sc wps wms

def trigErrReal (sc : Int) : List Int → List Int → List Int → Int
  | [], wps, wms => trigErrRealTail sc wps wms
  | c :: cs, [], [] => Int.ofNat c.natAbs + trigErrReal sc cs [] []
  | c :: cs, wp :: wps, wm :: wms => Int.ofNat (c - sc * (wp - wm)).natAbs + trigErrReal sc cs wps wms
  | _, _, _ => 0

def funcCosDiffInt (z : Qi) : Nat → List Int → List Int → Rat
  | _, [], _ => 0
  | _, _, [] => 0
  | r, wp :: wps, wm :: wms => ((wp - wm : Int) : Rat) * (z.pow r).re + funcCosDiffInt z (r + 1) wps wms

theorem evalCosTrig_pAdd (z : Qi) : ∀ (r : Nat) (p q : List Int),
    evalCosTrig z r (pAdd p q) = evalCosTrig z r p + evalCosTrig z r q
  | _, [], _ => by simp [pAdd, evalCosTrig]; grind
  | _, p, [] => by cases p <;> simp [pAdd, evalCosTrig] <;> grind
  | r, a :: p, b :: q => by
    simp only [pAdd, evalCosTrig, evalCosTrig_pAdd z (r + 1) p q, Rat.intCast_add]; grind

theorem evalCosTrig_addCrossReal (z : Qi) (a0 : Int) :
    ∀ (r : Nat) (ps acc : List Int),
      evalCosTrig z (r + 1) (addCrossReal a0 ps acc) =
      evalCosTrig z (r + 1) acc + Qi.dot ⟨(a0 : Rat), 0⟩ (z.pow (r + 1) * evalRealPoly z ps)
  | _, [], _ => by
    simp only [addCrossReal, evalRealPoly, Qi.mul_zero]
    unfold Qi.dot Qi.zero; simp; grind
  | r, a :: rest, [] => by
    simp only [addCrossReal, evalCosTrig, evalRealPoly]
    rw [evalCosTrig_addCrossReal z a0 (r + 1) rest []]
    simp only [evalCosTrig]
    have hmul : z.pow (r + 1) * (⟨(a : Rat), 0⟩ + z * evalRealPoly z rest)
              = z.pow (r + 1) * ⟨(a : Rat), 0⟩ + z.pow (r + 2) * evalRealPoly z rest := by
      rw [Qi.mul_add, ← Qi.mul_assoc]
      have hp : z.pow (r + 1) * z = z.pow (r + 2) := by rw [Qi.mul_comm, ← Qi.pow_succ]
      rw [hp]
    rw [hmul]
    have hdot_add : ∀ c u v : Qi, Qi.dot c (u + v) = Qi.dot c u + Qi.dot c v := by
      intro c u v; unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind
    rw [hdot_add]
    have hdot1 : Qi.dot ⟨(a0 : Rat), 0⟩ (z.pow (r + 1) * ⟨(a : Rat), 0⟩) = ((a0 * a : Int) : Rat) * (z.pow (r + 1)).re := by
      unfold Qi.dot; rw [Qi.mul_re, Qi.mul_im]; simp only [Rat.intCast_mul]; grind
    rw [hdot1]; grind
  | r, a :: rest, _ :: acc => by
    simp only [addCrossReal, evalCosTrig, evalRealPoly]
    rw [evalCosTrig_addCrossReal z a0 (r + 1) rest acc]
    have hmul : z.pow (r + 1) * (⟨(a : Rat), 0⟩ + z * evalRealPoly z rest)
              = z.pow (r + 1) * ⟨(a : Rat), 0⟩ + z.pow (r + 2) * evalRealPoly z rest := by
      rw [Qi.mul_add, ← Qi.mul_assoc]
      have hp : z.pow (r + 1) * z = z.pow (r + 2) := by rw [Qi.mul_comm, ← Qi.pow_succ]
      rw [hp]
    rw [hmul]
    have hdot_add : ∀ c u v : Qi, Qi.dot c (u + v) = Qi.dot c u + Qi.dot c v := by
      intro c u v; unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind
    rw [hdot_add]
    have hdot1 : Qi.dot ⟨(a0 : Rat), 0⟩ (z.pow (r + 1) * ⟨(a : Rat), 0⟩) = ((a0 * a : Int) : Rat) * (z.pow (r + 1)).re := by
      unfold Qi.dot; rw [Qi.mul_re, Qi.mul_im]; simp only [Rat.intCast_mul]; grind
    rw [hdot1]; simp only [Rat.intCast_add]; grind

theorem evalRealPoly_normSq_go {z : Qi} (hz : z.normSq = 1) :
    ∀ (ps : List Int) (c0 : Int) (acc : List Int),
      ((trigSqRealGo c0 acc ps).1 : Rat) + 2 * evalCosTrig z 1 (trigSqRealGo c0 acc ps).2 =
      (c0 : Rat) + 2 * evalCosTrig z 1 acc + (evalRealPoly z ps).normSq
  | [], _, _ => by simp [trigSqRealGo, evalRealPoly, Qi.normSq, Qi.zero]; grind
  | a :: rest, c0, acc => by
    simp only [trigSqRealGo, evalRealPoly]
    rw [evalRealPoly_normSq_go hz rest (c0 + a * a) (addCrossReal a rest acc)]
    rw [evalCosTrig_addCrossReal z a 0 rest acc]
    have hz1 : z.pow 1 = z := by rw [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
    rw [hz1]
    have hns : (⟨(a : Rat), 0⟩ + z * evalRealPoly z rest).normSq
             = (a : Rat) * (a : Rat) + 2 * Qi.dot ⟨(a : Rat), 0⟩ (z * evalRealPoly z rest) + (z * evalRealPoly z rest).normSq := by
      unfold Qi.normSq Qi.dot; rw [Qi.add_re, Qi.add_im]; simp only []; grind
    rw [hns, Qi.normSq_mul, hz]
    simp only [Rat.intCast_add, Rat.intCast_mul]; grind

theorem evalRealPoly_normSq {z : Qi} (hz : z.normSq = 1) (ps : List Int) :
    (evalRealPoly z ps).normSq = ((trigSqRealGo 0 [] ps).1 : Rat) + 2 * evalCosTrig z 1 (trigSqRealGo 0 [] ps).2 := by
  have h := evalRealPoly_normSq_go hz ps 0 []
  simp only [evalCosTrig] at h
  have h0 : ((0 : Int) : Rat) = 0 := rfl; rw [h0] at h; grind

theorem evalCosTrig_mulLinRealGo {z : Qi} (hz : z.normSq = 1) :
    ∀ (r : Nat) (p2 p1 : Int) (qs : List Int),
      evalCosTrig z r (mulLinRealGo p2 p1 qs) =
      (p2 : Rat) * (z.pow r).re - (p1 : Rat) * (z.pow r).re + (p1 : Rat) * (z.pow (r + 1)).re
      + (2 * z.re - 1) * evalCosTrig z (r + 1) qs
  | _, _, _, [] => by simp only [mulLinRealGo, evalCosTrig, Rat.intCast_sub]; grind
  | r, _, p1, q :: rest => by
    simp only [mulLinRealGo, evalCosTrig]
    rw [evalCosTrig_mulLinRealGo hz (r + 1) p1 q rest]
    have hcheb : 2 * z.re * (z.pow (r + 1)).re = (z.pow (r + 2)).re + (z.pow r).re := by
      have hp1 : z.pow (r + 1) = z * z.pow r := Qi.pow_succ z r
      have hp2 : z.pow (r + 2) = z * z.pow (r + 1) := Qi.pow_succ z (r + 1)
      rw [hp2, hp1]; unfold Qi.normSq at hz; simp only [Qi.mul_re, Qi.mul_im]; grind
    simp only [Rat.intCast_add, Rat.intCast_sub]; grind

theorem evalCosTrig_mulLinReal {z : Qi} (hz : z.normSq = 1) (q0 : Int) (qs : List Int) :
    ((mulLinReal q0 qs).1 : Rat) + 2 * evalCosTrig z 1 (mulLinReal q0 qs).2 =
    (2 * z.re - 1) * ((q0 : Rat) + 2 * evalCosTrig z 1 qs) := by
  have hsh := evalCosTrig_mulLinRealGo hz 0 0 0 qs
  have hz0_re : (z.pow 0).re = 1 := rfl
  have hz1 : z.pow 1 = z := by rw [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
  have h0 : ((0 : Int) : Rat) = 0 := rfl
  rw [h0] at hsh
  unfold mulLinReal
  cases hcase : mulLinRealGo 0 0 qs with
  | nil =>
    rw [hcase] at hsh; simp only [evalCosTrig] at hsh
    simp only [evalCosTrig, hz1, Rat.intCast_neg]; grind
  | cons _ _ =>
    rw [hcase] at hsh; simp only [evalCosTrig, hz0_re] at hsh
    rw [evalCosTrig_pAdd]
    simp only [evalCosTrig, hz1, Rat.intCast_sub, Rat.intCast_mul]
    have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c]; grind

theorem evalCosTrig_tail_le {z : Qi} (hz : z.normSq = 1) (sc : Int) :
    ∀ (r : Nat) (wps wms : List Int),
      wps.length = wms.length →
      -((sc : Rat) * funcCosDiffInt z r wps wms) ≤ (trigErrRealTail sc wps wms : Rat)
  | _, [], [], _ => by simp [funcCosDiffInt, trigErrRealTail]
  | r, wp :: wps, wm :: wms, hlen => by
    simp only [List.length_cons] at hlen
    have ih := evalCosTrig_tail_le hz sc (r + 1) wps wms (by omega)
    have hb := unit_pow_abs_le hz r
    have h1 := int_mul_unit_le (-(sc * (wp - wm))) hb.1.1 hb.1.2
    have ha1 : (-(sc * (wp - wm))).natAbs = (sc * (wp - wm)).natAbs := Int.natAbs_neg _
    rw [ha1] at h1
    simp only [funcCosDiffInt, trigErrRealTail, Rat.intCast_add, Rat.intCast_neg, Rat.intCast_mul, Rat.intCast_sub] at *
    grind
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

theorem evalCosTrig_sub_le_err {z : Qi} (hz : z.normSq = 1) (sc : Int) :
    ∀ (r : Nat) (cs wps wms : List Int),
      wps.length = wms.length →
      evalCosTrig z r cs - (sc : Rat) * funcCosDiffInt z r wps wms ≤ (trigErrReal sc cs wps wms : Rat)
  | r, [], wps, wms, hlen => by
    simp only [evalCosTrig, trigErrReal]
    have h := evalCosTrig_tail_le hz sc r wps wms hlen; grind
  | r, c :: cs, [], [], _ => by
    have ih := evalCosTrig_sub_le_err hz sc (r + 1) cs [] [] rfl
    have hb := unit_pow_abs_le hz r
    have h1 := int_mul_unit_le c hb.1.1 hb.1.2
    simp only [evalCosTrig, funcCosDiffInt, trigErrReal, Rat.intCast_add] at *; grind
  | r, c :: cs, wp :: wps, wm :: wms, hlen => by
    simp only [List.length_cons] at hlen
    have ih := evalCosTrig_sub_le_err hz sc (r + 1) cs wps wms (by omega)
    have hb := unit_pow_abs_le hz r
    have h1 := int_mul_unit_le (c - sc * (wp - wm)) hb.1.1 hb.1.2
    simp only [evalCosTrig, funcCosDiffInt, trigErrReal, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at *; grind
  | _, _ :: _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, _ :: _, [], hlen => by simp at hlen

def checkTrigArcReal (D_pq w0_wm_num : Int) (PK QK wps wms : List Int) : Bool :=
  let D2 := D_pq * D_pq
  let sc_coeff := D2 / D_coeff_int
  let sc_wm := D2 / D_wm_int
  let (p0, ps) := trigSqRealGo 0 [] PK
  let (q0, qs) := trigSqRealGo 0 [] QK
  let (m0, ms) := mulLinReal q0 qs
  let t0 := p0 + m0
  let ts := pAdd ps ms
  let err := trigErrReal sc_coeff ts wps wms
  decide ((0 : Int) < D_pq) &&
  decide (sc_coeff * D_coeff_int = D2) &&
  decide (sc_wm * D_wm_int = D2) &&
  decide (wps.length = wms.length) &&
  decide (t0 + 2 * err ≤ w0_wm_num * sc_wm)

def evalQiPoly (z : Qi) : List (Int × Int) → Qi
  | [] => Qi.zero
  | (a, b) :: rest => ⟨(a : Rat), (b : Rat)⟩ + z * evalQiPoly z rest

def evalTrig (z : Qi) : Nat → List (Int × Int) → Rat
  | _, [] => 0
  | r, (u, v) :: rest => (u : Rat) * (z.pow r).re + (v : Rat) * (z.pow r).im + evalTrig z (r + 1) rest

def funcTrigInt (z : Qi) : Nat → List Int → List Int → Rat
  | _, [], _ => 0
  | _, _, [] => 0
  | r, u :: us, v :: vs => (u : Rat) * (z.pow r).re + (v : Rat) * (z.pow r).im + funcTrigInt z (r + 1) us vs

def pairAdd : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], q => q
  | p, [] => p
  | (a1, b1) :: p, (a2, b2) :: q => (a1 + a2, b1 + b2) :: pairAdd p q

def addCross (a0 s0 d0 : Int) : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], acc => acc
  | (a, b) :: rest, [] =>
    let p1 := a0 * (a - b)
    (p1 + b * s0, p1 + a * d0) :: addCross a0 s0 d0 rest []
  | (a, b) :: rest, (c, s) :: acc =>
    let p1 := a0 * (a - b)
    (c + p1 + b * s0, s + p1 + a * d0) :: addCross a0 s0 d0 rest acc

def trigSqGo (c0 : Int) (acc : List (Int × Int)) : List (Int × Int) → Int × List (Int × Int)
  | [] => (c0, acc)
  | (a, b) :: rest => trigSqGo (c0 + a * a + b * b) (addCross a (a + b) (b - a) rest acc) rest

def mulLinTrigLin (ha hb g : Int) (c2 s2 c1 s1 : Int) : List (Int × Int) → List (Int × Int)
  | [] => [(c2, s2), (c1, s1)]
  | (u, v) :: rest =>
    (c2 + ha * u + hb * v, s2 + ha * v - hb * u) ::
    mulLinTrigLin ha hb g (c1 + g * u) (s1 + g * v) (ha * u - hb * v) (ha * v + hb * u) rest

def mulLinTrig (ha hb g q0 : Int) (qs : List (Int × Int)) : Int × List (Int × Int) :=
  match mulLinTrigLin ha hb g 0 0 0 0 qs with
  | [] => (g * q0, [(ha * q0, hb * q0)])
  | (c0, _) :: rest => (g * q0 + 2 * c0, pairAdd [(ha * q0, hb * q0)] rest)

def trigErrTail (sc : Int) : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | u :: us, v :: vs => Int.ofNat (sc * u).natAbs + Int.ofNat (sc * v).natAbs + trigErrTail sc us vs

def trigErrL1 (sc : Int) : List (Int × Int) → List Int → List Int → Int
  | [], us, vs => trigErrTail sc us vs
  | (c, s) :: cs, [], [] => Int.ofNat c.natAbs + Int.ofNat s.natAbs + trigErrL1 sc cs [] []
  | (c, s) :: cs, u :: us, v :: vs =>
    Int.ofNat (c - sc * u).natAbs + Int.ofNat (s - sc * v).natAbs + trigErrL1 sc cs us vs
  | _, _, _ => 0

theorem evalTrig_pairAdd (z : Qi) : ∀ (r : Nat) (p q : List (Int × Int)),
    evalTrig z r (pairAdd p q) = evalTrig z r p + evalTrig z r q
  | _, [], _ => by simp [pairAdd, evalTrig]; grind
  | _, p, [] => by cases p <;> simp [pairAdd, evalTrig] <;> grind
  | r, (_, _) :: p, (_, _) :: q => by
    simp only [pairAdd, evalTrig, evalTrig_pairAdd z (r + 1) p q, Rat.intCast_add]; grind

theorem evalTrig_addCross (z : Qi) (a0 b0 : Int) :
    ∀ (r : Nat) (ps acc : List (Int × Int)),
      evalTrig z (r + 1) (addCross a0 (a0 + b0) (b0 - a0) ps acc) =
      evalTrig z (r + 1) acc + Qi.dot ⟨(a0 : Rat), (b0 : Rat)⟩ (z.pow (r + 1) * evalQiPoly z ps)
  | _, [], _ => by
    simp only [addCross, evalQiPoly, Qi.mul_zero]
    unfold Qi.dot Qi.zero; simp; grind
  | r, (a, b) :: rest, [] => by
    simp only [addCross, evalTrig, evalQiPoly]
    rw [evalTrig_addCross z a0 b0 (r + 1) rest []]
    simp only [evalTrig]
    have hmul : z.pow (r + 1) * (⟨(a : Rat), (b : Rat)⟩ + z * evalQiPoly z rest)
              = z.pow (r + 1) * ⟨(a : Rat), (b : Rat)⟩ + z.pow (r + 2) * evalQiPoly z rest := by
      rw [Qi.mul_add, ← Qi.mul_assoc]
      have hp : z.pow (r + 1) * z = z.pow (r + 2) := by rw [Qi.mul_comm, ← Qi.pow_succ]
      rw [hp]
    rw [hmul]
    have hdot_add : ∀ c u v : Qi, Qi.dot c (u + v) = Qi.dot c u + Qi.dot c v := by
      intro c u v; unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind
    rw [hdot_add]
    have hdot1 : Qi.dot ⟨(a0 : Rat), (b0 : Rat)⟩ (z.pow (r + 1) * ⟨(a : Rat), (b : Rat)⟩)
               = ((a0 * (a - b) + b * (a0 + b0) : Int) : Rat) * (z.pow (r + 1)).re
               + ((a0 * (a - b) + a * (b0 - a0) : Int) : Rat) * (z.pow (r + 1)).im := by
      unfold Qi.dot; rw [Qi.mul_re, Qi.mul_im]
      simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; grind
    rw [hdot1]; grind
  | r, (a, b) :: rest, (_, _) :: acc => by
    simp only [addCross, evalTrig, evalQiPoly]
    rw [evalTrig_addCross z a0 b0 (r + 1) rest acc]
    have hmul : z.pow (r + 1) * (⟨(a : Rat), (b : Rat)⟩ + z * evalQiPoly z rest)
              = z.pow (r + 1) * ⟨(a : Rat), (b : Rat)⟩ + z.pow (r + 2) * evalQiPoly z rest := by
      rw [Qi.mul_add, ← Qi.mul_assoc]
      have hp : z.pow (r + 1) * z = z.pow (r + 2) := by rw [Qi.mul_comm, ← Qi.pow_succ]
      rw [hp]
    rw [hmul]
    have hdot_add : ∀ c u v : Qi, Qi.dot c (u + v) = Qi.dot c u + Qi.dot c v := by
      intro c u v; unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind
    rw [hdot_add]
    have hdot1 : Qi.dot ⟨(a0 : Rat), (b0 : Rat)⟩ (z.pow (r + 1) * ⟨(a : Rat), (b : Rat)⟩)
               = ((a0 * (a - b) + b * (a0 + b0) : Int) : Rat) * (z.pow (r + 1)).re
               + ((a0 * (a - b) + a * (b0 - a0) : Int) : Rat) * (z.pow (r + 1)).im := by
      unfold Qi.dot; rw [Qi.mul_re, Qi.mul_im]
      simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; grind
    rw [hdot1]; simp only [Rat.intCast_add]; grind

theorem evalQiPoly_normSq_go {z : Qi} (hz : z.normSq = 1) :
    ∀ (ps : List (Int × Int)) (c0 : Int) (acc : List (Int × Int)),
      ((trigSqGo c0 acc ps).1 : Rat) + 2 * evalTrig z 1 (trigSqGo c0 acc ps).2 =
      (c0 : Rat) + 2 * evalTrig z 1 acc + (evalQiPoly z ps).normSq
  | [], _, _ => by simp [trigSqGo, evalQiPoly, Qi.normSq, Qi.zero]; grind
  | (a, b) :: rest, c0, acc => by
    simp only [trigSqGo, evalQiPoly]
    rw [evalQiPoly_normSq_go hz rest (c0 + a * a + b * b) (addCross a (a + b) (b - a) rest acc)]
    rw [evalTrig_addCross z a b 0 rest acc]
    have hz1 : z.pow 1 = z := by rw [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
    rw [hz1]
    have hns : (⟨(a : Rat), (b : Rat)⟩ + z * evalQiPoly z rest).normSq
             = (a : Rat) * (a : Rat) + (b : Rat) * (b : Rat)
               + 2 * Qi.dot ⟨(a : Rat), (b : Rat)⟩ (z * evalQiPoly z rest)
               + (z * evalQiPoly z rest).normSq := by
      unfold Qi.normSq Qi.dot; rw [Qi.add_re, Qi.add_im]; simp only []; grind
    rw [hns, Qi.normSq_mul, hz]
    simp only [Rat.intCast_add, Rat.intCast_mul]; grind

theorem evalQiPoly_normSq {z : Qi} (hz : z.normSq = 1) (ps : List (Int × Int)) :
    (evalQiPoly z ps).normSq = ((trigSqGo 0 [] ps).1 : Rat) + 2 * evalTrig z 1 (trigSqGo 0 [] ps).2 := by
  have h := evalQiPoly_normSq_go hz ps 0 []
  simp only [evalTrig] at h
  have h0 : ((0 : Int) : Rat) = 0 := rfl; rw [h0] at h; grind

theorem evalTrig_mulLinTrigLin {z : Qi} (hz : z.normSq = 1) (ha hb g : Int) :
    ∀ (r : Nat) (c2 s2 c1 s1 : Int) (qs : List (Int × Int)),
      evalTrig z r (mulLinTrigLin ha hb g c2 s2 c1 s1 qs) =
      (c2 : Rat) * (z.pow r).re + (s2 : Rat) * (z.pow r).im
      + (c1 : Rat) * (z.pow (r + 1)).re + (s1 : Rat) * (z.pow (r + 1)).im
      + (2 * (ha : Rat) * z.re + 2 * (hb : Rat) * z.im + (g : Rat)) * evalTrig z (r + 1) qs
  | _, _, _, _, _, [] => by simp [mulLinTrigLin, evalTrig]; grind
  | r, _, _, c1, s1, (u, v) :: rest => by
    simp only [mulLinTrigLin, evalTrig]
    rw [evalTrig_mulLinTrigLin hz ha hb g (r + 1) (c1 + g * u) (s1 + g * v) (ha * u - hb * v) (ha * v + hb * u) rest]
    have h1 := unit_trig_mul hz r (ha : Rat) (hb : Rat) (g : Rat) (u : Rat) (v : Rat)
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; grind

theorem evalTrig_mulLinTrig {z : Qi} (hz : z.normSq = 1) (ha hb g q0 : Int) (qs : List (Int × Int)) :
    ((mulLinTrig ha hb g q0 qs).1 : Rat) + 2 * evalTrig z 1 (mulLinTrig ha hb g q0 qs).2 =
    (2 * (ha : Rat) * z.re + 2 * (hb : Rat) * z.im + (g : Rat)) * ((q0 : Rat) + 2 * evalTrig z 1 qs) := by
  have hsh := evalTrig_mulLinTrigLin hz ha hb g 0 0 0 0 0 qs
  have hz0_re : (z.pow 0).re = 1 := rfl
  have hz0_im : (z.pow 0).im = 0 := rfl
  have hz1 : z.pow 1 = z := by rw [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
  have h0 : ((0 : Int) : Rat) = 0 := rfl
  rw [h0] at hsh
  unfold mulLinTrig
  cases hcase : mulLinTrigLin ha hb g 0 0 0 0 qs with
  | nil =>
    rw [hcase] at hsh; simp only [evalTrig] at hsh
    simp only [evalTrig, hz1, Rat.intCast_mul]; grind
  | cons hd _ =>
    rcases hd with ⟨c0, _⟩
    rw [hcase] at hsh; simp only [evalTrig, hz0_re, hz0_im] at hsh
    rw [evalTrig_pairAdd]
    simp only [evalTrig, hz1, Rat.intCast_add, Rat.intCast_mul]
    have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c]; grind

theorem evalTrig_tail_le {z : Qi} (hz : z.normSq = 1) (sc : Int) :
    ∀ (r : Nat) (us vs : List Int),
      us.length = vs.length →
      -((sc : Rat) * funcTrigInt z r us vs) ≤ (trigErrTail sc us vs : Rat)
  | _, [], [], _ => by simp [funcTrigInt, trigErrTail]
  | r, u :: us, v :: vs, hlen => by
    simp only [List.length_cons] at hlen
    have ih := evalTrig_tail_le hz sc (r + 1) us vs (by omega)
    have hb := unit_pow_abs_le hz r
    have h1 := int_mul_unit_le (-(sc * u)) hb.1.1 hb.1.2
    have h2 := int_mul_unit_le (-(sc * v)) hb.2.1 hb.2.2
    rw [Int.natAbs_neg] at h1; rw [Int.natAbs_neg] at h2
    simp only [funcTrigInt, trigErrTail, Rat.intCast_add, Rat.intCast_neg, Rat.intCast_mul] at *; grind
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

theorem evalTrig_sub_le_trigErrL1 {z : Qi} (hz : z.normSq = 1) (sc : Int) :
    ∀ (r : Nat) (cs : List (Int × Int)) (us vs : List Int),
      us.length = vs.length →
      evalTrig z r cs - (sc : Rat) * funcTrigInt z r us vs ≤ (trigErrL1 sc cs us vs : Rat)
  | r, [], us, vs, hlen => by
    simp only [evalTrig, trigErrL1]
    have h := evalTrig_tail_le hz sc r us vs hlen; grind
  | r, (c, s) :: cs, [], [], _ => by
    have ih := evalTrig_sub_le_trigErrL1 hz sc (r + 1) cs [] [] rfl
    have hb := unit_pow_abs_le hz r
    have h1 := int_mul_unit_le c hb.1.1 hb.1.2
    have h2 := int_mul_unit_le s hb.2.1 hb.2.2
    simp only [evalTrig, funcTrigInt, trigErrL1, Rat.intCast_add] at *; grind
  | r, (c, s) :: cs, u :: us, v :: vs, hlen => by
    simp only [List.length_cons] at hlen
    have ih := evalTrig_sub_le_trigErrL1 hz sc (r + 1) cs us vs (by omega)
    have hb := unit_pow_abs_le hz r
    have h1 := int_mul_unit_le (c - sc * u) hb.1.1 hb.1.2
    have h2 := int_mul_unit_le (s - sc * v) hb.2.1 hb.2.2
    simp only [evalTrig, funcTrigInt, trigErrL1, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at *; grind
  | _, _ :: _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, _ :: _, [], hlen => by simp at hlen

def checkTrigArcGen (D_den ha hb g D_pq c0_num : Int)
    (P Q : List (Int × Int)) (us vs : List Int) : Bool :=
  let D2 := D_pq * D_pq
  let hsc := D2 / (2 * D_den)
  let sc := D2 / D_den
  let (p0, ps) := trigSqGo 0 [] P
  let (q0, qs) := trigSqGo 0 [] Q
  let (m0, ms) := mulLinTrig ha hb g q0 qs
  let t0 := p0 + m0
  let ts := pairAdd ps ms
  let err := trigErrL1 hsc ts us vs
  decide ((0 : Int) < D_den) &&
  decide ((0 : Int) < D_pq) &&
  decide (2 * hsc * D_den = D2) &&
  decide (sc * D_den = D2) &&
  decide (us.length = vs.length) &&
  decide (t0 + 2 * err ≤ c0_num * sc)

theorem trigArcGen_nonneg {D_den ha hb g D_pq c0_num : Int}
    {P Q : List (Int × Int)} {us vs : List Int}
    (hchk : checkTrigArcGen D_den ha hb g D_pq c0_num P Q us vs = true)
    {z : Qi} (hz : z.normSq = 1)
    (hd : 0 ≤ 2 * (ha : Rat) * z.re + 2 * (hb : Rat) * z.im + (g : Rat)) :
    0 ≤ (c0_num : Rat) / (D_den : Rat) + funcTrigInt z 1 us vs / (D_den : Rat) := by
  unfold checkTrigArcGen at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hDden_pos, hDpq_pos⟩, hscC⟩, hscW⟩, hlen⟩, hineq⟩
  let D2 := D_pq * D_pq
  let hsc := D2 / (2 * D_den)
  let sc := D2 / D_den
  let t0 := (trigSqGo 0 [] P).1 + (mulLinTrig ha hb g (trigSqGo 0 [] Q).1 (trigSqGo 0 [] Q).2).1
  let ts := pairAdd (trigSqGo 0 [] P).2 (mulLinTrig ha hb g (trigSqGo 0 [] Q).1 (trigSqGo 0 [] Q).2).2
  have hsos_nn : 0 ≤ (evalQiPoly z P).normSq + (2 * (ha : Rat) * z.re + 2 * (hb : Rat) * z.im + (g : Rat)) * (evalQiPoly z Q).normSq := by
    have h1 := Qi.normSq_nonneg (evalQiPoly z P)
    have h2 := Rat.mul_nonneg hd (Qi.normSq_nonneg (evalQiPoly z Q))
    grind
  have hexp : (evalQiPoly z P).normSq + (2 * (ha : Rat) * z.re + 2 * (hb : Rat) * z.im + (g : Rat)) * (evalQiPoly z Q).normSq
            = (t0 : Rat) + 2 * evalTrig z 1 ts := by
    rw [evalQiPoly_normSq hz P, evalQiPoly_normSq hz Q, ← evalTrig_mulLinTrig hz ha hb g]
    unfold t0 ts
    rw [evalTrig_pairAdd, Rat.intCast_add]; grind
  have herr := evalTrig_sub_le_trigErrL1 hz hsc 1 ts us vs hlen
  have hineqR : (t0 : Rat) + 2 * (trigErrL1 hsc ts us vs : Rat) ≤ (c0_num : Rat) * (sc : Rat) := by
    have h := Rat.intCast_le_intCast.mpr hineq
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul] at h
    have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c] at h; exact h
  have hscaled : 0 ≤ (c0_num : Rat) * (sc : Rat) + 2 * (hsc : Rat) * funcTrigInt z 1 us vs := by grind
  have hD2_pos : (0 : Rat) < (D2 : Rat) := intCast_pos (Int.mul_pos hDpq_pos hDpq_pos)
  have hDd_ne : (D_den : Rat) ≠ 0 := by have := intCast_pos hDden_pos; grind
  have hcD2 := Rat.mul_inv_cancel (D2 : Rat) (by grind)
  have hcDd := Rat.mul_inv_cancel (D_den : Rat) hDd_ne
  have hscC_R : 2 * (hsc : Rat) * (D_den : Rat) = (D2 : Rat) := by
    have h2c : ((2 : Int) : Rat) = 2 := rfl
    rw [← h2c, ← Rat.intCast_mul, ← Rat.intCast_mul, hscC]
  have hscW_R : (sc : Rat) * (D_den : Rat) = (D2 : Rat) := by rw [← Rat.intCast_mul, hscW]
  have hdiv := rat_div_nonneg hscaled hD2_pos
  have heq_div : ((c0_num : Rat) * (sc : Rat) + 2 * (hsc : Rat) * funcTrigInt z 1 us vs) / (D2 : Rat)
               = (c0_num : Rat) / (D_den : Rat) + funcTrigInt z 1 us vs / (D_den : Rat) := by
    simp only [Rat.div_def]
    have h1 : (sc : Rat) * (D2 : Rat)⁻¹ = (D_den : Rat)⁻¹ := by grind
    have h2 : 2 * (hsc : Rat) * (D2 : Rat)⁻¹ = (D_den : Rat)⁻¹ := by grind
    grind
  rw [heq_div] at hdiv; exact hdiv

def kernelKGo : Nat → Qi → List Int → List Int → Rat
  | _, _, [], _ => 0
  | _, _, _, [] => 0
  | r, z, wp :: wps, wm :: wms =>
    ((2 * (wp - wm) : Int) : Rat) / (D_coeff_int : Rat) * (z.pow r).re + kernelKGo (r + 1) z wps wms

def w0Cert (cert : LeafCert) : Rat := (cert.w0_num : Rat) / (D_wm_int : Rat)
def MBaseCert (cert : LeafCert) : Rat := (cert.M_base_num : Rat) / (D_Mbase_int : Rat)
def deltaMCert (cert : LeafCert) : Rat := (cert.delta_M_num : Rat) / (D_wm_int : Rat)
def MFinCert (cert : LeafCert) : Rat := ((10 * cert.M_base_num + cert.delta_M_num : Int) : Rat) / (D_wm_int : Rat)

def kernelK (cert : LeafCert) (z : Qi) : Rat :=
  w0Cert cert + kernelKGo 1 z cert.wp_num cert.wm_num

def funcGGo : Nat → Qi → List Int → List Int → Rat
  | _, _, [], _ => 0
  | _, _, _, [] => 0
  | r, z, u :: us, v :: vs =>
    (((u : Rat) / (D_coeff_int : Rat)) * (z.pow r).re + ((v : Rat) / (D_coeff_int : Rat)) * (z.pow r).im) +
    funcGGo (r + 1) z us vs

def funcG (cert : LeafCert) (z : Qi) : Rat :=
  funcGGo 1 z cert.u_eff_num cert.v_eff_num

def funcE (z : Qi) : Rat :=
  (e0_E_int : Rat) / (D_E_int : Rat) + funcTrigInt z 1 aE_list bE_list / (D_E_int : Rat)

def addETrigCoeffs (M_base : Int) : List Int → List Int → List Int
  | [], _ => []
  | u :: us, [] => (10000 * u) :: addETrigCoeffs M_base us []
  | u :: us, e :: es => (10000 * u + M_base * e) :: addETrigCoeffs M_base us es

theorem funcTrigInt_addETrig (z : Qi) (M_base : Int) : ∀ (r : Nat) (us vs aes bes : List Int),
    us.length = vs.length → aes.length = bes.length → aes.length ≤ us.length →
    funcTrigInt z r (addETrigCoeffs M_base us aes) (addETrigCoeffs M_base vs bes) =
    10000 * funcTrigInt z r us vs + (M_base : Rat) * funcTrigInt z r aes bes
  | _, [], [], [], [], _, _, _ => by simp [addETrigCoeffs, funcTrigInt]; grind
  | r, u :: us, v :: vs, [], [], h1, _, _ => by
    simp only [List.length_cons] at h1
    simp only [addETrigCoeffs, funcTrigInt, funcTrigInt_addETrig z M_base (r + 1) us vs [] [] (by omega) rfl (Nat.zero_le _)]
    simp only [Rat.intCast_mul]; have h10k : ((10000 : Int) : Rat) = 10000 := rfl; rw [h10k]; grind
  | r, u :: us, v :: vs, ae :: aes, be :: bes, h1, h2, h3 => by
    simp only [List.length_cons] at h1 h2 h3
    simp only [addETrigCoeffs, funcTrigInt, funcTrigInt_addETrig z M_base (r + 1) us vs aes bes (by omega) (by omega) (by omega)]
    simp only [Rat.intCast_add, Rat.intCast_mul]; have h10k : ((10000 : Int) : Rat) = 10000 := rfl; rw [h10k]; grind
  | _, [], _ :: _, _, _, h1, _, _ => by simp at h1
  | _, _ :: _, [], _, _, h1, _, _ => by simp at h1
  | _, _, _, [], _ :: _, _, h2, _ => by simp at h2
  | _, _, _, _ :: _, [], _, h2, _ => by simp at h2
  | _, [], [], _ :: _, _ :: _, _, _, h3 => by simp at h3

theorem kernelKGo_eq_funcCosDiffInt (z : Qi) : ∀ (r : Nat) (wps wms : List Int),
    wps.length = wms.length →
    kernelKGo r z wps wms = 2 * funcCosDiffInt z r wps wms / (D_coeff_int : Rat)
  | _, [], [], _ => by simp [kernelKGo, funcCosDiffInt, Rat.div_def]
  | r, _ :: wps, _ :: wms, hlen => by
    simp only [List.length_cons] at hlen
    simp only [kernelKGo, funcCosDiffInt]
    rw [kernelKGo_eq_funcCosDiffInt z (r + 1) wps wms (by omega)]
    rw [Rat.intCast_mul]; have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c]
    simp only [Rat.div_def]; grind
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

theorem funcGGo_eq_funcTrigInt (z : Qi) : ∀ (r : Nat) (us vs : List Int),
    us.length = vs.length →
    funcGGo r z us vs = funcTrigInt z r us vs / (D_coeff_int : Rat)
  | _, [], [], _ => by simp [funcGGo, funcTrigInt, Rat.div_def]
  | r, _ :: us, _ :: vs, hlen => by
    simp only [List.length_cons] at hlen
    simp only [funcGGo, funcTrigInt]
    rw [funcGGo_eq_funcTrigInt z (r + 1) us vs (by omega)]
    simp only [Rat.div_def]; grind
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

theorem kernelK_nonneg (cert : LeafCert)
    (hchk : checkTrigArcReal cert.D_pqK cert.w0_num cert.PKr cert.QKr cert.wp_num cert.wm_num = true)
    {z : Qi} (hz : z.normSq = 1) (hre : (1 : Rat) / 2 ≤ z.re) :
    0 ≤ kernelK cert z := by
  unfold checkTrigArcReal at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hDpq_pos, hscC⟩, hscW⟩, hlen⟩, hineq⟩
  let D2 := cert.D_pqK * cert.D_pqK
  let sc_coeff := D2 / D_coeff_int
  let sc_wm := D2 / D_wm_int
  let t0 := (trigSqRealGo 0 [] cert.PKr).1 + (mulLinReal (trigSqRealGo 0 [] cert.QKr).1 (trigSqRealGo 0 [] cert.QKr).2).1
  let ts := pAdd (trigSqRealGo 0 [] cert.PKr).2 (mulLinReal (trigSqRealGo 0 [] cert.QKr).1 (trigSqRealGo 0 [] cert.QKr).2).2
  have hd : 0 ≤ 2 * z.re - 1 := by
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    rw [Rat.div_def] at hre; grind
  have hsos_nn : 0 ≤ (evalRealPoly z cert.PKr).normSq + (2 * z.re - 1) * (evalRealPoly z cert.QKr).normSq := by
    have h1 := Qi.normSq_nonneg (evalRealPoly z cert.PKr)
    have h2 := Rat.mul_nonneg hd (Qi.normSq_nonneg (evalRealPoly z cert.QKr))
    grind
  have hexp : (evalRealPoly z cert.PKr).normSq + (2 * z.re - 1) * (evalRealPoly z cert.QKr).normSq
            = (t0 : Rat) + 2 * evalCosTrig z 1 ts := by
    rw [evalRealPoly_normSq hz cert.PKr, evalRealPoly_normSq hz cert.QKr, ← evalCosTrig_mulLinReal hz]
    unfold t0 ts
    rw [evalCosTrig_pAdd, Rat.intCast_add]; grind
  have herr := evalCosTrig_sub_le_err hz sc_coeff 1 ts cert.wp_num cert.wm_num hlen
  have hineqR : (t0 : Rat) + 2 * (trigErrReal sc_coeff ts cert.wp_num cert.wm_num : Rat) ≤ (cert.w0_num : Rat) * (sc_wm : Rat) := by
    have h := Rat.intCast_le_intCast.mpr hineq
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul] at h
    have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c] at h; exact h
  have hscaled : 0 ≤ (cert.w0_num : Rat) * (sc_wm : Rat) + 2 * (sc_coeff : Rat) * funcCosDiffInt z 1 cert.wp_num cert.wm_num := by grind
  have hD2_pos : (0 : Rat) < (D2 : Rat) := intCast_pos (Int.mul_pos hDpq_pos hDpq_pos)
  have hDc_ne : (D_coeff_int : Rat) ≠ 0 := by have := intCast_pos (a := D_coeff_int) (by decide); grind
  have hDw_ne : (D_wm_int : Rat) ≠ 0 := by have := intCast_pos (a := D_wm_int) (by decide); grind
  have hcD2 := Rat.mul_inv_cancel (D2 : Rat) (by grind)
  have hcDc := Rat.mul_inv_cancel (D_coeff_int : Rat) hDc_ne
  have hcDw := Rat.mul_inv_cancel (D_wm_int : Rat) hDw_ne
  have hscC_R : (sc_coeff : Rat) * (D_coeff_int : Rat) = (D2 : Rat) := by rw [← Rat.intCast_mul, hscC]
  have hscW_R : (sc_wm : Rat) * (D_wm_int : Rat) = (D2 : Rat) := by rw [← Rat.intCast_mul, hscW]
  have hdiv := rat_div_nonneg hscaled hD2_pos
  unfold kernelK w0Cert
  rw [kernelKGo_eq_funcCosDiffInt z 1 cert.wp_num cert.wm_num hlen]
  have heq_div : ((cert.w0_num : Rat) * (sc_wm : Rat) + 2 * (sc_coeff : Rat) * funcCosDiffInt z 1 cert.wp_num cert.wm_num) / (D2 : Rat)
               = (cert.w0_num : Rat) / (D_wm_int : Rat) + 2 * funcCosDiffInt z 1 cert.wp_num cert.wm_num / (D_coeff_int : Rat) := by
    simp only [Rat.div_def]
    have h1 : (sc_wm : Rat) * (D2 : Rat)⁻¹ = (D_wm_int : Rat)⁻¹ := by grind
    have h2 : (sc_coeff : Rat) * (D2 : Rat)⁻¹ = (D_coeff_int : Rat)⁻¹ := by grind
    grind
  rw [heq_div] at hdiv; exact hdiv

def checkTrigArcGLaplace (cert : LeafCert) (w0eff_int sw_int : Int) : Bool :=
  let c0_G := cert.M_base_num * e0_E_int + 10000 * cert.delta_M_num - 10000 * w0eff_int - 20000 * sw_int
  let uG := addETrigCoeffs cert.M_base_num cert.u_eff_num aE_list
  let vG := addETrigCoeffs cert.M_base_num cert.v_eff_num bE_list
  checkTrigArcGen D_G_int 4 7 (-8) cert.D_pqG c0_G cert.PG cert.QG uG vG

theorem funcG_laplace_lower (cert : LeafCert) (w0eff_int sw_int : Int)
    (hlen : cert.u_eff_num.length = cert.v_eff_num.length)
    (hge12 : 12 ≤ cert.u_eff_num.length)
    (hchk : checkTrigArcGLaplace cert w0eff_int sw_int = true)
    {z : Qi} (hz : z.normSq = 1) (hd : 0 ≤ 8 * z.re + 14 * z.im - 8) :
    ((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) - funcG cert z
      ≤ MBaseCert cert * funcE z + deltaMCert cert := by
  have hd' : 0 ≤ 2 * ((4 : Int) : Rat) * z.re + 2 * ((7 : Int) : Rat) * z.im + ((-8 : Int) : Rat) := by
    have h4 : ((4 : Int) : Rat) = 4 := rfl
    have h7 : ((7 : Int) : Rat) = 7 := rfl
    have hm8 : ((-8 : Int) : Rat) = -8 := rfl
    rw [h4, h7, hm8]; grind
  have hnn := trigArcGen_nonneg hchk hz hd'
  have hae_len : aE_list.length = bE_list.length := by decide
  have hae_le : aE_list.length ≤ cert.u_eff_num.length := by
    have h12 : aE_list.length = 12 := by decide
    omega
  rw [funcTrigInt_addETrig z cert.M_base_num 1 cert.u_eff_num cert.v_eff_num aE_list bE_list hlen hae_len hae_le] at hnn
  unfold MBaseCert deltaMCert funcG funcE
  rw [funcGGo_eq_funcTrigInt z 1 cert.u_eff_num cert.v_eff_num hlen]
  have hcG : (D_G_int : Rat) = 10000000000 := rfl
  have hcC : (D_coeff_int : Rat) = 1000000 := rfl
  have hcE : (D_E_int : Rat) = 100000 := rfl
  have hcM : (D_Mbase_int : Rat) = 100000 := rfl
  have hcW : (D_wm_int : Rat) = 1000000 := rfl
  have hinvG := Rat.mul_inv_cancel (10000000000 : Rat) (by grind)
  have hinvE := Rat.mul_inv_cancel (100000 : Rat) (by grind)
  have hinvW := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at hnn
  have h10k : ((10000 : Int) : Rat) = 10000 := rfl
  have h20k : ((20000 : Int) : Rat) = 20000 := rfl
  rw [h10k, h20k, hcG] at hnn
  rw [hcC, hcE, hcM, hcW]
  simp only [Rat.div_def] at hnn ⊢
  have h2 : (100000 : Rat)⁻¹ * (100000 : Rat)⁻¹ = (10000000000 : Rat)⁻¹ := by grind
  have h3 : (1000000 : Rat)⁻¹ = 10000 * (10000000000 : Rat)⁻¹ := by grind
  rw [h3] at *
  have hMdist : (cert.M_base_num : Rat) * (100000 : Rat)⁻¹ * ((e0_E_int : Rat) * (100000 : Rat)⁻¹ + funcTrigInt z 1 aE_list bE_list * (100000 : Rat)⁻¹)
              = ((cert.M_base_num : Rat) * (e0_E_int : Rat) + (cert.M_base_num : Rat) * funcTrigInt z 1 aE_list bE_list) * (10000000000 : Rat)⁻¹ := by grind
  rw [hMdist]; grind

def WmaxCert (pd : Psd3WData) : Rat := (pd.Wmax_num : Rat) / (D_wm_int : Rat)

def negList : List Int → List Int
  | [] => []
  | a :: rest => (-a) :: negList rest

theorem negList_length : ∀ (ps : List Int), (negList ps).length = ps.length
  | [] => rfl
  | _ :: rest => by simp [negList, negList_length rest]

theorem funcGGo_negList (z : Qi) : ∀ (r : Nat) (ps qs : List Int),
    funcGGo r z (negList ps) (negList qs) = -funcGGo r z ps qs
  | _, [], _ => by simp [negList, funcGGo]
  | _, _ :: _, [] => by simp [negList, funcGGo]
  | r, _ :: ps, _ :: qs => by
    simp only [negList, funcGGo, funcGGo_negList z (r + 1) ps qs, Rat.intCast_neg, Rat.div_def]
    grind

theorem funcW_upper (pd : Psd3WData)
    (hlen : pd.pr_num.length = pd.qr_num.length)
    (hchk : checkTrigArcGen D_coeff_int 12 7 (-24) pd.D_pqW pd.Wmax_num pd.PW pd.QW (negList pd.pr_num) (negList pd.qr_num) = true)
    {z : Qi} (hz : z.normSq = 1) (hd : 0 ≤ 24 * z.re + 14 * z.im - 24) :
    funcGGo 1 z pd.pr_num pd.qr_num ≤ WmaxCert pd := by
  have hd' : 0 ≤ 2 * ((12 : Int) : Rat) * z.re + 2 * ((7 : Int) : Rat) * z.im + ((-24 : Int) : Rat) := by
    have h12 : ((12 : Int) : Rat) = 12 := rfl
    have h7 : ((7 : Int) : Rat) = 7 := rfl
    have hm24 : ((-24 : Int) : Rat) = -24 := rfl
    rw [h12, h7, hm24]; grind
  have hnn := trigArcGen_nonneg hchk hz hd'
  have hlenNeg : (negList pd.pr_num).length = (negList pd.qr_num).length := by
    rw [negList_length, negList_length, hlen]
  have hheq := funcGGo_eq_funcTrigInt z 1 (negList pd.pr_num) (negList pd.qr_num) hlenNeg
  have hneg := funcGGo_negList z 1 pd.pr_num pd.qr_num
  have hDw : (D_wm_int : Rat) = (D_coeff_int : Rat) := rfl
  unfold WmaxCert; rw [hDw]; grind


/-! ## Section 5: Rational Rotation `zetaN`, Padé Tilt `rhoN`, Taylor Tracking & Laplace Integral Table -/

def alpha6_rat : Rat := (10471974 : Rat) / (10000000 : Rat)
def C_tay (θ : Rat) : Rat := pEval polyC_int θ / (D_tay_int : Rat)
def S_tay (θ : Rat) : Rat := pEval polyS_int θ / (D_tay_int : Rat)
def tayQi (θ : Rat) : Qi := ⟨C_tay θ, S_tay θ⟩

def zetaN (n : Nat) : Qi := stereoQi (alpha6_rat / (2 * (n : Rat)))

theorem zetaN_normSq (n : Nat) : (zetaN n).normSq = 1 := stereoQi_normSq _

def w6 : Qi := ⟨(c6_int : Rat) / (d6_int : Rat), (s6_int : Rat) / (d6_int : Rat)⟩

theorem w6_normSq : w6.normSq = 1 := by
  have hpyth : c6_int * c6_int + s6_int * s6_int = d6_int * d6_int := by decide
  exact rayQi_normSq (x := c6_int) (y := s6_int) (d := d6_int) (by decide) hpyth

def hexPow (r : Nat) : Qi :=
  match r % 6 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨(c6_int : Rat) / (d6_int : Rat), (s6_int : Rat) / (d6_int : Rat)⟩
  | 2 => ⟨-(c6_int : Rat) / (d6_int : Rat), (s6_int : Rat) / (d6_int : Rat)⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨-(c6_int : Rat) / (d6_int : Rat), -(s6_int : Rat) / (d6_int : Rat)⟩
  | _ => ⟨(c6_int : Rat) / (d6_int : Rat), -(s6_int : Rat) / (d6_int : Rat)⟩

theorem hexPow_normSq (r : Nat) : (hexPow r).normSq = 1 := by
  have hw := w6_normSq
  unfold w6 Qi.normSq at hw
  unfold hexPow Qi.normSq
  have hmod : r % 6 = 0 ∨ r % 6 = 1 ∨ r % 6 = 2 ∨ r % 6 = 3 ∨ r % 6 = 4 ∨ r % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h <;> simp only [h] <;> grind

theorem hexPow_step_err (k : Nat) :
    (w6 * hexPow k - hexPow (k + 1)).normSq ≤ ((5 : Rat) / 1000000000) * ((5 : Rat) / 1000000000) := by
  have hpyth : c6_int * c6_int + s6_int * s6_int = d6_int * d6_int := by decide
  have hpythR : (c6_int : Rat) * (c6_int : Rat) + (s6_int : Rat) * (s6_int : Rat) = (d6_int : Rat) * (d6_int : Rat) := by
    have h1 := Rat.intCast_le_intCast.mpr (Int.le_of_eq hpyth)
    have h2 := Rat.intCast_le_intCast.mpr (Int.le_of_eq hpyth.symm)
    simp only [Rat.intCast_add, Rat.intCast_mul] at h1 h2; grind
  have hd_pos : (0 : Rat) < (d6_int : Rat) := intCast_pos (by decide)
  have hcd := Rat.mul_inv_cancel (d6_int : Rat) (by grind)
  have hsq_bound : (((c6_int * c6_int - s6_int * s6_int + c6_int * d6_int) * (c6_int * c6_int - s6_int * s6_int + c6_int * d6_int) +
                    (2 * c6_int * s6_int - s6_int * d6_int) * (2 * c6_int * s6_int - s6_int * d6_int)) : Int) * (1000000000 * 1000000000)
                   ≤ (5 * 5) * ((d6_int * d6_int) * (d6_int * d6_int)) := by decide
  have hsq_rat :
      (((c6_int : Rat) / (d6_int : Rat)) * ((c6_int : Rat) / (d6_int : Rat))
        - ((s6_int : Rat) / (d6_int : Rat)) * ((s6_int : Rat) / (d6_int : Rat))
        + ((c6_int : Rat) / (d6_int : Rat))) *
      (((c6_int : Rat) / (d6_int : Rat)) * ((c6_int : Rat) / (d6_int : Rat))
        - ((s6_int : Rat) / (d6_int : Rat)) * ((s6_int : Rat) / (d6_int : Rat))
        + ((c6_int : Rat) / (d6_int : Rat)))
      +
      (2 * ((c6_int : Rat) / (d6_int : Rat)) * ((s6_int : Rat) / (d6_int : Rat))
        - ((s6_int : Rat) / (d6_int : Rat))) *
      (2 * ((c6_int : Rat) / (d6_int : Rat)) * ((s6_int : Rat) / (d6_int : Rat))
        - ((s6_int : Rat) / (d6_int : Rat)))
      ≤ ((5 : Rat) / 1000000000) * ((5 : Rat) / 1000000000) := by
    have hF := rat_frac_le
      (a := (c6_int * c6_int - s6_int * s6_int + c6_int * d6_int) * (c6_int * c6_int - s6_int * s6_int + c6_int * d6_int) +
            (2 * c6_int * s6_int - s6_int * d6_int) * (2 * c6_int * s6_int - s6_int * d6_int))
      (b := (d6_int * d6_int) * (d6_int * d6_int))
      (c := 5 * 5) (d := 1000000000 * 1000000000) (by decide) (by decide) hsq_bound
    have hc19 := Rat.mul_inv_cancel (1000000000 : Rat) (by grind)
    have hinv19 : ((1000000000 : Rat) * (1000000000 : Rat))⁻¹ = (1000000000 : Rat)⁻¹ * (1000000000 : Rat)⁻¹ := by
      have := Rat.mul_inv_cancel ((1000000000 : Rat) * (1000000000 : Rat)) (by grind); grind
    have hcd2 := Rat.mul_inv_cancel ((d6_int : Rat) * (d6_int : Rat)) (by grind)
    have hinvd2 : ((d6_int : Rat) * (d6_int : Rat))⁻¹ = (d6_int : Rat)⁻¹ * (d6_int : Rat)⁻¹ := by grind
    have hinvd4 : (((d6_int : Rat) * (d6_int : Rat)) * ((d6_int : Rat) * (d6_int : Rat)))⁻¹
                = ((d6_int : Rat) * (d6_int : Rat))⁻¹ * ((d6_int : Rat) * (d6_int : Rat))⁻¹ := by
      have := Rat.mul_inv_cancel (((d6_int : Rat) * (d6_int : Rat)) * ((d6_int : Rat) * (d6_int : Rat))) (by grind); grind
    have hA : ((c6_int : Rat) / (d6_int : Rat)) * ((c6_int : Rat) / (d6_int : Rat))
              - ((s6_int : Rat) / (d6_int : Rat)) * ((s6_int : Rat) / (d6_int : Rat))
              + ((c6_int : Rat) / (d6_int : Rat))
            = ((c6_int : Rat) * (c6_int : Rat) - (s6_int : Rat) * (s6_int : Rat) + (c6_int : Rat) * (d6_int : Rat)) * ((d6_int : Rat) * (d6_int : Rat))⁻¹ := by
      simp only [Rat.div_def]; rw [hinvd2]; grind
    have hB : 2 * ((c6_int : Rat) / (d6_int : Rat)) * ((s6_int : Rat) / (d6_int : Rat))
              - ((s6_int : Rat) / (d6_int : Rat))
            = (2 * (c6_int : Rat) * (s6_int : Rat) - (s6_int : Rat) * (d6_int : Rat)) * ((d6_int : Rat) * (d6_int : Rat))⁻¹ := by
      simp only [Rat.div_def]; rw [hinvd2]; grind
    rw [hA, hB]
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at hF
    have h2 : ((2 : Int) : Rat) = 2 := rfl
    have h5 : ((5 : Int) : Rat) = 5 := rfl
    have h1e9 : ((1000000000 : Int) : Rat) = 1000000000 := rfl
    rw [h2, h5, h1e9] at hF
    simp only [Rat.div_def] at hF ⊢
    rw [hinv19, hinvd4] at hF; grind
  have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · have h1 : (k + 1) % 6 = 1 := by omega
    unfold Qi.normSq w6 hexPow; rw [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; simp only [h, h1]
    have := rat_sq_nonneg ((5 : Rat) / 1000000000); grind
  · have h1 : (k + 1) % 6 = 2 := by omega
    unfold Qi.normSq w6 hexPow; rw [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; simp only [h, h1]; grind
  · have h1 : (k + 1) % 6 = 3 := by omega
    unfold Qi.normSq w6 hexPow; rw [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; simp only [h, h1]
    have h0_re : (c6_int : Rat) / (d6_int : Rat) * (-(c6_int : Rat) / (d6_int : Rat)) -
                 (s6_int : Rat) / (d6_int : Rat) * ((s6_int : Rat) / (d6_int : Rat)) - (-1) = 0 := by simp only [Rat.div_def]; grind
    have h0_im : (c6_int : Rat) / (d6_int : Rat) * ((s6_int : Rat) / (d6_int : Rat)) +
                 (s6_int : Rat) / (d6_int : Rat) * (-(c6_int : Rat) / (d6_int : Rat)) - 0 = 0 := by simp only [Rat.div_def]; grind
    rw [h0_re, h0_im]; have := rat_sq_nonneg ((5 : Rat) / 1000000000); grind
  · have h1 : (k + 1) % 6 = 4 := by omega
    unfold Qi.normSq w6 hexPow; rw [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; simp only [h, h1]
    have := rat_sq_nonneg ((5 : Rat) / 1000000000); grind
  · have h1 : (k + 1) % 6 = 5 := by omega
    unfold Qi.normSq w6 hexPow; rw [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; simp only [h, h1]; grind
  · have h1 : (k + 1) % 6 = 0 := by omega
    unfold Qi.normSq w6 hexPow; rw [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; simp only [h, h1]
    have h0_re : (c6_int : Rat) / (d6_int : Rat) * ((c6_int : Rat) / (d6_int : Rat)) -
                 (s6_int : Rat) / (d6_int : Rat) * (-(s6_int : Rat) / (d6_int : Rat)) - 1 = 0 := by simp only [Rat.div_def]; grind
    have h0_im : (c6_int : Rat) / (d6_int : Rat) * (-(s6_int : Rat) / (d6_int : Rat)) +
                 (s6_int : Rat) / (d6_int : Rat) * ((c6_int : Rat) / (d6_int : Rat)) - 0 = 0 := by simp only [Rat.div_def]; grind
    rw [h0_re, h0_im]; have := rat_sq_nonneg ((5 : Rat) / 1000000000); grind

theorem w6_pow_near_hexPow : ∀ r : Nat,
    (w6.pow r - hexPow r).normSq ≤ ((r : Rat) * ((5 : Rat) / 1000000000)) * ((r : Rat) * ((5 : Rat) / 1000000000))
  | 0 => by
    have h0 : w6.pow 0 - hexPow 0 = Qi.zero :=
      Qi.ext (by rw [Qi.sub_re, Qi.pow_zero]; unfold hexPow Qi.one Qi.zero; simp; grind)
             (by rw [Qi.sub_im, Qi.pow_zero]; unfold hexPow Qi.one Qi.zero; simp; grind)
    rw [h0]; unfold Qi.normSq Qi.zero; have h0c : ((0 : Nat) : Rat) = 0 := rfl; rw [h0c]; grind
  | r + 1 => by
    have ih := w6_pow_near_hexPow r
    have hst := hexPow_step_err r
    have hsplit : w6.pow (r + 1) - hexPow (r + 1) = w6 * (w6.pow r - hexPow r) + (w6 * hexPow r - hexPow (r + 1)) := by
      rw [Qi.pow_succ, Qi.mul_sub]
      exact Qi.ext (by rw [Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re]; grind)
                   (by rw [Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im]; grind)
    rw [hsplit]
    have h1 : (w6 * (w6.pow r - hexPow r)).normSq ≤ ((r : Rat) * ((5 : Rat) / 1000000000)) * ((r : Rat) * ((5 : Rat) / 1000000000)) := by
      rw [Qi.normSq_mul, w6_normSq]; grind
    have h5_nn : (0 : Rat) ≤ (5 : Rat) / 1000000000 := rat_frac_nonneg (by decide) (by decide)
    have hc := Qi.normSq_add_le (Rat.mul_nonneg (natCast_nonneg r) h5_nn) h5_nn h1 hst
    have hcast : ((r + 1 : Nat) : Rat) * ((5 : Rat) / 1000000000) = (r : Rat) * ((5 : Rat) / 1000000000) + ((5 : Rat) / 1000000000) := by
      rw [natCast_succ_rat]; grind
    rw [hcast]; exact hc

theorem alpha6_pos : (0 : Rat) < alpha6_rat :=
  rat_frac_pos (a := 10471974) (b := 10000000) (by decide) (by decide)

theorem alpha6_nonneg : (0 : Rat) ≤ alpha6_rat := by have := alpha6_pos; grind

theorem alpha6_ge_one : (1 : Rat) ≤ alpha6_rat := by unfold alpha6_rat; grind

theorem alpha6_le_11_10 : alpha6_rat ≤ (11 : Rat) / (10 : Rat) :=
  rat_frac_le (a := 10471974) (b := 10000000) (c := 11) (d := 10) (by decide) (by decide) (by decide)

theorem alpha6_le_two : alpha6_rat ≤ 2 :=
  Rat.le_trans alpha6_le_11_10 (by grind)

theorem alpha6_sq_le_3 : alpha6_rat * alpha6_rat ≤ 3 := by
  have h1 := alpha6_le_11_10
  have h2 := rat_mul_le_mul h1 h1 alpha6_nonneg (by grind)
  have h3 : ((11 : Rat) / 10) * ((11 : Rat) / 10) ≤ 3 := by grind
  exact Rat.le_trans h2 h3

theorem sq_div_cancel {a b d : Rat} (hd : d ≠ 0) :
    a * a + b * b = ((a * d) * (a * d) + (b * d) * (b * d)) / (d * d) := by
  have hc := Rat.mul_inv_cancel d hd
  have hc2 := Rat.mul_inv_cancel (d * d) (by grind)
  have hinv2 : (d * d)⁻¹ = d⁻¹ * d⁻¹ := by grind
  rw [Rat.div_def, hinv2]; grind

theorem alpha6_C_tay_ge : (1 : Rat) / 2 + (12 : Rat) / 100000000 ≤ C_tay alpha6_rat := by
  have hpC := pEvalFracInt_sound 10471974 10000000 (by decide) polyC_int
  let vC := (pEvalFracInt 10471974 10000000 polyC_int).1
  let dC := (pEvalFracInt 10471974 10000000 polyC_int).2
  have hInt : (50000012 : Int) * (D_tay_int * dC) ≤ vC * 100000000 := by decide
  have hDpos : (0 : Int) < D_tay_int * dC := Int.mul_pos (by decide) hpC.1
  have hF := rat_frac_le (a := 50000012) (b := 100000000) (c := vC) (d := D_tay_int * dC) (by decide) hDpos hInt
  have hEq : (vC : Rat) / ((D_tay_int * dC : Int) : Rat) = C_tay alpha6_rat := by
    unfold C_tay alpha6_rat
    have hdC_ne : (dC : Rat) ≠ 0 := by have := intCast_pos hpC.1; grind
    have hDt_ne : (D_tay_int : Rat) ≠ 0 := by have := intCast_pos (a := D_tay_int) (by decide); grind
    have hc1 := Rat.mul_inv_cancel (dC : Rat) hdC_ne
    have hc2 := Rat.mul_inv_cancel (D_tay_int : Rat) hDt_ne
    have hc3 := Rat.mul_inv_cancel ((D_tay_int : Rat) * (dC : Rat)) (by grind)
    have hinv : ((D_tay_int : Rat) * (dC : Rat))⁻¹ = (D_tay_int : Rat)⁻¹ * (dC : Rat)⁻¹ := by grind
    rw [Rat.intCast_mul, Rat.div_def, Rat.div_def, hinv]
    have hpe : (vC : Rat) = (dC : Rat) * pEval polyC_int ((10471974 : Rat) / (10000000 : Rat)) := hpC.2
    rw [hpe]; grind
  have hL : (1 : Rat) / 2 + (12 : Rat) / 100000000 = ((50000012 : Int) : Rat) / ((100000000 : Int) : Rat) := by
    have h5 : ((50000012 : Int) : Rat) = 50000012 := rfl
    have h10 : ((100000000 : Int) : Rat) = 100000000 := rfl
    rw [h5, h10]; grind
  rw [hEq] at hF; rw [hL]; exact hF

theorem alpha6_tayQi_near_w6 :
    (tayQi alpha6_rat - w6).normSq ≤ ((151 : Rat) / 1000000000) * ((151 : Rat) / 1000000000) := by
  have hpC := pEvalFracInt_sound 10471974 10000000 (by decide) polyC_int
  have hpS := pEvalFracInt_sound 10471974 10000000 (by decide) polyS_int
  let vC := (pEvalFracInt 10471974 10000000 polyC_int).1
  let dC := (pEvalFracInt 10471974 10000000 polyC_int).2
  let vS := (pEvalFracInt 10471974 10000000 polyS_int).1
  let dS := (pEvalFracInt 10471974 10000000 polyS_int).2
  let denom : Int := D_tay_int * dC * dS * d6_int
  let reN : Int := vC * dS * d6_int - c6_int * D_tay_int * dC * dS
  let imN : Int := vS * dC * d6_int - s6_int * D_tay_int * dC * dS
  have hInt : (reN * reN + imN * imN) * (1000000000 * 1000000000) ≤ (151 * 151) * (denom * denom) := by decide
  have hden_pos : (0 : Int) < denom := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) hpC.1) hpS.1) (by decide)
  have hF := rat_frac_le (a := reN * reN + imN * imN) (b := denom * denom)
               (c := 151 * 151) (d := 1000000000 * 1000000000) (Int.mul_pos hden_pos hden_pos) (by decide) hInt
  have hC_eq : (C_tay alpha6_rat - (c6_int : Rat) / (d6_int : Rat)) * (denom : Rat) = (reN : Rat) := by
    unfold C_tay alpha6_rat
    have hcDt := Rat.inv_mul_cancel (D_tay_int : Rat) (by have := intCast_pos (a := D_tay_int) (by decide); grind)
    have hcd6 := Rat.inv_mul_cancel (d6_int : Rat) (by have := intCast_pos (a := d6_int) (by decide); grind)
    have hpe : (vC : Rat) = (dC : Rat) * pEval polyC_int ((10471974 : Rat) / (10000000 : Rat)) := hpC.2
    show (pEval polyC_int ((10471974 : Rat) / (10000000 : Rat)) / (D_tay_int : Rat) - (c6_int : Rat) / (d6_int : Rat)) *
         ((D_tay_int * dC * dS * d6_int : Int) : Rat) = ((vC * dS * d6_int - c6_int * D_tay_int * dC * dS : Int) : Rat)
    simp only [Rat.intCast_sub, Rat.intCast_mul]; rw [Rat.div_def, Rat.div_def, hpe]; grind
  have hS_eq : (S_tay alpha6_rat - (s6_int : Rat) / (d6_int : Rat)) * (denom : Rat) = (imN : Rat) := by
    unfold S_tay alpha6_rat
    have hcDt := Rat.inv_mul_cancel (D_tay_int : Rat) (by have := intCast_pos (a := D_tay_int) (by decide); grind)
    have hcd6 := Rat.inv_mul_cancel (d6_int : Rat) (by have := intCast_pos (a := d6_int) (by decide); grind)
    have hpe : (vS : Rat) = (dS : Rat) * pEval polyS_int ((10471974 : Rat) / (10000000 : Rat)) := hpS.2
    show (pEval polyS_int ((10471974 : Rat) / (10000000 : Rat)) / (D_tay_int : Rat) - (s6_int : Rat) / (d6_int : Rat)) *
         ((D_tay_int * dC * dS * d6_int : Int) : Rat) = ((vS * dC * d6_int - s6_int * D_tay_int * dC * dS : Int) : Rat)
    simp only [Rat.intCast_sub, Rat.intCast_mul]; rw [Rat.div_def, Rat.div_def, hpe]; grind
  have hL : (tayQi alpha6_rat - w6).normSq = ((reN * reN + imN * imN : Int) : Rat) / ((denom * denom : Int) : Rat) := by
    unfold Qi.normSq tayQi w6; rw [Qi.sub_re, Qi.sub_im]; simp only []
    have hdn : (denom : Rat) ≠ 0 := by have := intCast_pos hden_pos; grind
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, ← hC_eq, ← hS_eq]
    exact sq_div_cancel hdn
  have hR : ((151 * 151 : Int) : Rat) / ((1000000000 * 1000000000 : Int) : Rat)
          = ((151 : Rat) / 1000000000) * ((151 : Rat) / 1000000000) := by
    have h151 : ((151 : Int) : Rat) = 151 := rfl
    have h1e9 : ((1000000000 : Int) : Rat) = 1000000000 := rfl
    simp only [Rat.intCast_mul]; rw [h151, h1e9, rat_mul_div_mul (by grind) (by grind)]
  rw [hL, ← hR]; exact hF

def E_re_cols : List (List Int) :=
  let shC := pShift polyC_int
  pSub2
    (pAdd2 (pScale2 4 shC) ([] :: [] :: shC))
    (pSub2 (pSub2 [pScale 4 polyC_int] [[], [], polyC_int]) [[], pScale 4 polyS_int])

def E_im_cols : List (List Int) :=
  let shS := pShift polyS_int
  pSub2
    (pAdd2 (pScale2 4 shS) ([] :: [] :: shS))
    (pAdd2 (pSub2 [pScale 4 polyS_int] [[], [], polyS_int]) [[], pScale 4 polyC_int])

theorem E_re_h0_zero : pTrim (E_re_cols.headD []) = [] := by decide
theorem E_im_h0_zero : pTrim (E_im_cols.headD []) = [] := by decide

def checkStepBound (cols : List (List Int)) (epsNum epsDen : Int) : Bool :=
  match cols with
  | [] => true
  | _ :: rest =>
    let (v, d) := pEval2BoundInt 11 10 1 5000000 rest
    decide (v * epsDen ≤ epsNum * (4 * D_tay_int) * d)

theorem cert_Ere_bound : checkStepBound E_re_cols 1 1000000000 = true := by decide
theorem cert_Eim_bound : checkStepBound E_im_cols 1 1000000000 = true := by decide

theorem pEval2_step_bound {cols : List (List Int)} {epsNum epsDen : Int}
    (h0 : pTrim (cols.headD []) = [])
    (hb : checkStepBound cols epsNum epsDen = true)
    (hepsNum : (0 : Int) ≤ epsNum)
    (hepsDen : (0 : Int) < epsDen)
    {θ h : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (11 : Rat) / (10 : Rat)) (hh0 : 0 ≤ h) (hh1 : h ≤ (1 : Rat) / (5000000 : Rat)) :
    -((epsNum : Rat) / (epsDen : Rat) * (4 * (D_tay_int : Rat)) * h) ≤ pEval2 cols θ h ∧
    pEval2 cols θ h ≤ (epsNum : Rat) / (epsDen : Rat) * (4 * (D_tay_int : Rat)) * h := by
  have h4D_nn : (0 : Rat) ≤ 4 * (D_tay_int : Rat) := Rat.mul_nonneg (by grind) (intCast_nonneg (by decide))
  have heps_nn : 0 ≤ (epsNum : Rat) / (epsDen : Rat) * (4 * (D_tay_int : Rat)) * h :=
    Rat.mul_nonneg (Rat.mul_nonneg (rat_div_nonneg (intCast_nonneg hepsNum) (intCast_pos hepsDen)) h4D_nn) hh0
  cases cols with
  | nil => simp [pEval2]; grind
  | cons col0 rest =>
    simp only [List.headD] at h0
    simp only [pEval2]
    have hc0 : pEval col0 θ = 0 := by rw [← pEval_trim, h0]; rfl
    rw [hc0]
    unfold checkStepBound at hb
    simp only [decide_eq_true_eq] at hb
    have hbd := pEval2BoundInt_sound (tNum := 11) (tDen := 10) (hNum := 1) (hDen := 5000000)
                  (by decide) (by decide) (by decide) (by decide) hθ0 hθ1 hh0 hh1 rest
    let v := (pEval2BoundInt 11 10 1 5000000 rest).1
    let d := (pEval2BoundInt 11 10 1 5000000 rest).2
    have hcmp1 : (v : Rat) / (d : Rat) ≤ ((epsNum * (4 * D_tay_int) : Int) : Rat) / (epsDen : Rat) :=
      rat_frac_le hbd.1 hepsDen hb
    have hcmp : (v : Rat) / (d : Rat) ≤ (epsNum : Rat) / (epsDen : Rat) * (4 * (D_tay_int : Rat)) := by
      have hcast : ((epsNum * (4 * D_tay_int) : Int) : Rat) / (epsDen : Rat)
                 = (epsNum : Rat) / (epsDen : Rat) * (4 * (D_tay_int : Rat)) := by
        simp only [Rat.intCast_mul]; rw [Rat.div_def, Rat.div_def]
        have h4 : ((4 : Int) : Rat) = 4 := rfl
        rw [h4]; grind
      rw [hcast] at hcmp1; exact hcmp1
    have hhi := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hbd.2.2 hcmp) hh0
    have hlo := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (by grind : -((epsNum : Rat) / (epsDen : Rat) * (4 * (D_tay_int : Rat))) ≤ -((v : Rat) / (d : Rat))) hbd.2.1) hh0
    grind

theorem taylor_one_step {n : Nat} (hn : 10000000 ≤ n) {θ : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (11 : Rat) / (10 : Rat)) :
    ((zetaN n) * tayQi θ - tayQi (θ + alpha6_rat / (n : Rat))).normSq
      ≤ (((1 : Rat) / 500000000) * (alpha6_rat / (n : Rat))) * (((1 : Rat) / 500000000) * (alpha6_rat / (n : Rat))) := by
  let h := alpha6_rat / (n : Rat)
  change ((zetaN n) * tayQi θ - tayQi (θ + h)).normSq ≤ (((1 : Rat) / 500000000) * h) * (((1 : Rat) / 500000000) * h)
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hh0 : 0 ≤ h := rat_div_nonneg alpha6_nonneg hn_pos
  have hh1 : h ≤ (1 : Rat) / (5000000 : Rat) := by
    show alpha6_rat / (n : Rat) ≤ (1 : Rat) / (5000000 : Rat)
    rw [rat_div_le_iff_le_mul hn_pos]
    have hnge : (10000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
    have hα : alpha6_rat ≤ 2 := alpha6_le_two
    have h2 := Rat.mul_le_mul_of_nonneg_left hnge (rat_frac_nonneg (a := 1) (b := 5000000) (by decide) (by decide))
    grind
  have ht_eq : alpha6_rat / (2 * (n : Rat)) = h / 2 := by
    show alpha6_rat / (2 * (n : Rat)) = (alpha6_rat / (n : Rat)) / 2
    have h1 := Rat.mul_inv_cancel (2 * (n : Rat)) (by grind)
    have h2 := Rat.mul_inv_cancel (n : Rat) (by grind)
    have h3 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    have hinv : (2 * (n : Rat))⁻¹ = (n : Rat)⁻¹ * (2 : Rat)⁻¹ := by grind
    rw [Rat.div_def, Rat.div_def, Rat.div_def, hinv]; grind
  have hDc := Rat.mul_inv_cancel (D_tay_int : Rat) (by have := intCast_pos (a := D_tay_int) (by decide); grind)
  have h4h_pos : 0 < 4 + h * h := by have := rat_sq_nonneg h; grind
  have h1t_eq : 1 + (h / 2) * (h / 2) = (4 + h * h) / 4 := by rw [Rat.div_def, Rat.div_def]; grind
  have h1mt_eq : 1 - (h / 2) * (h / 2) = (4 - h * h) / 4 := by rw [Rat.div_def, Rat.div_def]; grind
  have h2t_eq : 2 * (h / 2) = h := by rw [Rat.div_def]; grind
  have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
  have hc4h := Rat.mul_inv_cancel (4 + h * h) (by grind)
  have hinv_frac : ((4 + h * h) * (4 : Rat)⁻¹)⁻¹ = 4 * (4 + h * h)⁻¹ := by
    have := Rat.mul_inv_cancel ((4 + h * h) * (4 : Rat)⁻¹) (by grind); grind
  have hre_id : (4 + h * h) * (D_tay_int : Rat) * (C_tay (θ + h) - ((zetaN n) * tayQi θ).re) = pEval2 E_re_cols θ h := by
    unfold E_re_cols tayQi C_tay S_tay zetaN stereoQi
    rw [pEval2_sub, pEval2_add, pEval2_scale, pEval2_sub, pEval2_sub]
    have hs1 : pEval2 ([] :: [] :: pShift polyC_int) θ h = h * h * pEval2 (pShift polyC_int) θ h := by simp [pEval2, pEval]; grind
    have hs2 : pEval2 [pScale 4 polyC_int] θ h = 4 * pEval polyC_int θ := by simp [pEval2, pEval_scale]; grind
    have hs3 : pEval2 [[], [], polyC_int] θ h = h * h * pEval polyC_int θ := by simp [pEval2, pEval]; grind
    have hs4 : pEval2 [[], pScale 4 polyS_int] θ h = 4 * h * pEval polyS_int θ := by simp [pEval2, pEval, pEval_scale]; grind
    rw [hs1, hs2, hs3, hs4, ← pEval2_shift, Qi.mul_re]; simp only []
    rw [ht_eq, h1t_eq, h1mt_eq, h2t_eq]; simp only [Rat.div_def]; rw [hinv_frac]; grind
  have him_id : (4 + h * h) * (D_tay_int : Rat) * (S_tay (θ + h) - ((zetaN n) * tayQi θ).im) = pEval2 E_im_cols θ h := by
    unfold E_im_cols tayQi C_tay S_tay zetaN stereoQi
    rw [pEval2_sub, pEval2_add, pEval2_scale, pEval2_add, pEval2_sub]
    have hs1 : pEval2 ([] :: [] :: pShift polyS_int) θ h = h * h * pEval2 (pShift polyS_int) θ h := by simp [pEval2, pEval]; grind
    have hs2 : pEval2 [pScale 4 polyS_int] θ h = 4 * pEval polyS_int θ := by simp [pEval2, pEval_scale]; grind
    have hs3 : pEval2 [[], [], polyS_int] θ h = h * h * pEval polyS_int θ := by simp [pEval2, pEval]; grind
    have hs4 : pEval2 [[], pScale 4 polyC_int] θ h = 4 * h * pEval polyC_int θ := by simp [pEval2, pEval, pEval_scale]; grind
    rw [hs1, hs2, hs3, hs4, ← pEval2_shift, Qi.mul_im]; simp only []
    rw [ht_eq, h1t_eq, h1mt_eq, h2t_eq]; simp only [Rat.div_def]; rw [hinv_frac]; grind
  have hre_b := pEval2_step_bound E_re_h0_zero cert_Ere_bound (by decide) (by decide) hθ0 hθ1 hh0 hh1
  have him_b := pEval2_step_bound E_im_h0_zero cert_Eim_bound (by decide) (by decide) hθ0 hθ1 hh0 hh1
  have hre_sq := rat_sq_le_of_abs_le hre_b.1 hre_b.2
  have him_sq := rat_sq_le_of_abs_le him_b.1 him_b.2
  have hscale_ge : 4 * (D_tay_int : Rat) ≤ (4 + h * h) * (D_tay_int : Rat) := by
    have := rat_mul_le_mul_of_nonneg_right (by have := rat_sq_nonneg h; grind : 4 ≤ 4 + h * h) (intCast_nonneg (by decide : (0 : Int) ≤ D_tay_int))
    grind
  have h4D_pos : (0 : Rat) < 4 * (D_tay_int : Rat) := Rat.mul_pos (by grind) (intCast_pos (by decide))
  have hsc_pos : (0 : Rat) < (4 + h * h) * (D_tay_int : Rat) := by grind
  have hsc_sq := rat_mul_le_mul hscale_ge hscale_ge (by grind) (by grind)
  have hns_scaled : ((4 + h * h) * (D_tay_int : Rat)) * ((4 + h * h) * (D_tay_int : Rat)) *
                    ((zetaN n) * tayQi θ - tayQi (θ + h)).normSq
                  = (pEval2 E_re_cols θ h) * (pEval2 E_re_cols θ h) +
                    (pEval2 E_im_cols θ h) * (pEval2 E_im_cols θ h) := by
    rw [← hre_id, ← him_id]; unfold Qi.normSq tayQi; rw [Qi.sub_re, Qi.sub_im]; simp only []; grind
  have hsum_le : (pEval2 E_re_cols θ h) * (pEval2 E_re_cols θ h) +
                 (pEval2 E_im_cols θ h) * (pEval2 E_im_cols θ h)
               ≤ (4 * (D_tay_int : Rat)) * (4 * (D_tay_int : Rat)) *
                 ((((1 : Rat) / 500000000) * h) * (((1 : Rat) / 500000000) * h)) := by
    have hcoeff : (((1 : Rat) / 1000000000) * ((1 : Rat) / 1000000000) + ((1 : Rat) / 1000000000) * ((1 : Rat) / 1000000000))
                ≤ ((1 : Rat) / 500000000) * ((1 : Rat) / 500000000) := by grind
    have hfac_nn : 0 ≤ (4 * (D_tay_int : Rat)) * (4 * (D_tay_int : Rat)) * (h * h) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (rat_sq_nonneg h)
    have hmul := rat_mul_le_mul_of_nonneg_right hcoeff hfac_nn
    grind
  have hstep1 : ((4 + h * h) * (D_tay_int : Rat)) * ((4 + h * h) * (D_tay_int : Rat)) *
                ((zetaN n) * tayQi θ - tayQi (θ + h)).normSq
              ≤ ((4 + h * h) * (D_tay_int : Rat)) * ((4 + h * h) * (D_tay_int : Rat)) *
                ((((1 : Rat) / 500000000) * h) * (((1 : Rat) / 500000000) * h)) := by
    rw [hns_scaled]
    exact Rat.le_trans hsum_le (rat_mul_le_mul_of_nonneg_right hsc_sq (rat_sq_nonneg _))
  exact rat_le_of_mul_le_mul_left (Rat.mul_pos hsc_pos hsc_pos) hstep1

theorem taylor_track {n : Nat} (hn : 10000000 ≤ n) :
    ∀ m : Nat, m ≤ n →
      ((zetaN n).pow m - tayQi ((m : Rat) * (alpha6_rat / (n : Rat)))).normSq
        ≤ (((1 : Rat) / 500000000) * ((m : Rat) * (alpha6_rat / (n : Rat)))) *
          (((1 : Rat) / 500000000) * ((m : Rat) * (alpha6_rat / (n : Rat))))
  | 0, _ => by
    have h0c : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0c]
    have h0 : (zetaN n).pow 0 - tayQi (0 * (alpha6_rat / (n : Rat))) = Qi.zero :=
      Qi.ext (by rw [Qi.sub_re, Qi.pow_zero]; unfold tayQi C_tay polyC_int D_tay_int Qi.one Qi.zero; simp [pEval]; grind)
             (by rw [Qi.sub_im, Qi.pow_zero]; unfold tayQi S_tay polyS_int D_tay_int Qi.one Qi.zero; simp [pEval]; grind)
    rw [h0]; unfold Qi.normSq Qi.zero; grind
  | m + 1, hm => by
    let h := alpha6_rat / (n : Rat)
    have ih := taylor_track hn m (by omega)
    have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
    have hh0 : 0 ≤ h := rat_div_nonneg alpha6_nonneg hn_pos
    have hθ0 : 0 ≤ (m : Rat) * h := Rat.mul_nonneg (natCast_nonneg m) hh0
    have hθ_le_α : (m : Rat) * h ≤ alpha6_rat := by
      have h1 : (m : Rat) * h ≤ (n : Rat) * h := rat_mul_le_mul_of_nonneg_right (natCast_le_natCast (by omega)) hh0
      have hnh : (n : Rat) * h = alpha6_rat := by
        show (n : Rat) * (alpha6_rat / (n : Rat)) = alpha6_rat
        rw [Rat.div_def]; have := Rat.mul_inv_cancel (n : Rat) (by grind); grind
      grind
    have hstep := taylor_one_step hn hθ0 (Rat.le_trans hθ_le_α alpha6_le_11_10)
    have hcast : ((m + 1 : Nat) : Rat) * h = (m : Rat) * h + h := by rw [natCast_succ_rat]; grind
    change ((zetaN n).pow (m + 1) - tayQi (((m + 1 : Nat) : Rat) * h)).normSq
         ≤ (((1 : Rat) / 500000000) * (((m + 1 : Nat) : Rat) * h)) * (((1 : Rat) / 500000000) * (((m + 1 : Nat) : Rat) * h))
    rw [hcast]
    have hsplit : (zetaN n).pow (m + 1) - tayQi ((m : Rat) * h + h)
                = (zetaN n) * ((zetaN n).pow m - tayQi ((m : Rat) * h)) +
                  ((zetaN n) * tayQi ((m : Rat) * h) - tayQi ((m : Rat) * h + h)) := by
      rw [Qi.pow_succ, Qi.mul_sub]
      exact Qi.ext (by rw [Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re]; grind)
                   (by rw [Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im]; grind)
    rw [hsplit]
    have h1 : ((zetaN n) * ((zetaN n).pow m - tayQi ((m : Rat) * h))).normSq
            ≤ (((1 : Rat) / 500000000) * ((m : Rat) * h)) * (((1 : Rat) / 500000000) * ((m : Rat) * h)) := by
      rw [Qi.normSq_mul, zetaN_normSq]; grind
    have h5e8 : (0 : Rat) ≤ (1 : Rat) / 500000000 := rat_frac_nonneg (by decide) (by decide)
    have hcomb := Qi.normSq_add_le (Rat.mul_nonneg h5e8 hθ0) (Rat.mul_nonneg h5e8 hh0) h1 hstep
    have heq : ((1 : Rat) / 500000000) * ((m : Rat) * h) + ((1 : Rat) / 500000000) * h
             = ((1 : Rat) / 500000000) * ((m : Rat) * h + h) := by grind
    rw [heq] at hcomb; exact hcomb

theorem C_tay_lower {θ : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ alpha6_rat) :
    (1 : Rat) / 2 + (12 : Rat) / 100000000 ≤ C_tay θ := by
  let x := θ * θ
  let y := alpha6_rat * alpha6_rat
  have hx0 : 0 ≤ x := rat_sq_nonneg θ
  have hy0 : 0 ≤ y := rat_sq_nonneg alpha6_rat
  have hxy : x ≤ y := rat_mul_le_mul hθ1 hθ1 hθ0 alpha6_nonneg
  have hy3 : y ≤ 3 := alpha6_sq_le_3
  have hx3 : x ≤ 3 := Rat.le_trans hxy hy3
  have hdiff : C_tay θ - C_tay alpha6_rat
             = (y - x) * ( (1 : Rat) / 2
                         - (x + y) / 24
                         + (x * x + x * y + y * y) / 720
                         - (x * x * x + x * x * y + x * y * y + y * y * y) / 40320
                         + (x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y) / 3628800
                         - (x*x*x*x*x + x*x*x*x*y + x*x*x*y*y + x*x*y*y*y + x*y*y*y*y + y*y*y*y*y) / 479001600 ) := by
    unfold C_tay polyC_int D_tay_int; simp only [pEval]
    have hcD := Rat.mul_inv_cancel (6227020800 : Rat) (by grind)
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    have hc24 := Rat.mul_inv_cancel (24 : Rat) (by grind)
    have hc720 := Rat.mul_inv_cancel (720 : Rat) (by grind)
    have hc40320 := Rat.mul_inv_cancel (40320 : Rat) (by grind)
    have hc3628800 := Rat.mul_inv_cancel (3628800 : Rat) (by grind)
    have hc479001600 := Rat.mul_inv_cancel (479001600 : Rat) (by grind)
    simp only [Rat.div_def]; grind
  have hxy_nn : 0 ≤ y - x := by grind
  have hx2_nn : 0 ≤ x * x := rat_sq_nonneg x
  have hy2_nn : 0 ≤ y * y := rat_sq_nonneg y
  have hxy0 : 0 ≤ x * y := Rat.mul_nonneg hx0 hy0
  have h3_nn : 0 ≤ (x * x + x * y + y * y) / 720 := rat_div_nonneg (by grind) (by grind)
  have h5_nn : 0 ≤ (x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y) / 3628800 := by
    have h1 : 0 ≤ x*x*x*x := by have := rat_sq_nonneg (x * x); grind
    have h2 : 0 ≤ x*x*x*y := by have := Rat.mul_nonneg hx2_nn hxy0; grind
    have h3 : 0 ≤ x*x*y*y := by have := Rat.mul_nonneg hx2_nn hy2_nn; grind
    have h4 : 0 ≤ x*y*y*y := by have := Rat.mul_nonneg hxy0 hy2_nn; grind
    have h5 : 0 ≤ y*y*y*y := by have := rat_sq_nonneg (y * y); grind
    exact rat_div_nonneg (by grind) (by grind)
  have hx2_le : x * x ≤ 9 := by have := rat_mul_le_mul hx3 hx3 hx0 (by grind); grind
  have hy2_le : y * y ≤ 9 := by have := rat_mul_le_mul hy3 hy3 hy0 (by grind); grind
  have hxy_le : x * y ≤ 9 := by have := rat_mul_le_mul hx3 hy3 hy0 (by grind); grind
  have hx3_le : x * x * x ≤ 27 := by have := rat_mul_le_mul hx2_le hx3 hx0 (by grind); grind
  have hy3_le : y * y * y ≤ 27 := by have := rat_mul_le_mul hy2_le hy3 hy0 (by grind); grind
  have hx2y_le : x * x * y ≤ 27 := by have := rat_mul_le_mul hx2_le hy3 hy0 (by grind); grind
  have hxy2_le : x * y * y ≤ 27 := by have := rat_mul_le_mul hxy_le hy3 hy0 (by grind); grind
  have hx4_le : x * x * x * x ≤ 81 := by have := rat_mul_le_mul hx3_le hx3 hx0 (by grind); grind
  have hy4_le : y * y * y * y ≤ 81 := by have := rat_mul_le_mul hy3_le hy3 hy0 (by grind); grind
  have hx3y_le : x * x * x * y ≤ 81 := by have := rat_mul_le_mul hx3_le hy3 hy0 (by grind); grind
  have hx2y2_le : x * x * y * y ≤ 81 := by have := rat_mul_le_mul hx2y_le hy3 hy0 (by grind); grind
  have hxy3_le : x * y * y * y ≤ 81 := by have := rat_mul_le_mul hxy2_le hy3 hy0 (by grind); grind
  have hx5_le : x*x*x*x*x ≤ 243 := by have := rat_mul_le_mul hx4_le hx3 hx0 (by grind); grind
  have hx4y_le : x*x*x*x*y ≤ 243 := by have := rat_mul_le_mul hx4_le hy3 hy0 (by grind); grind
  have hx3y2_le : x*x*x*y*y ≤ 243 := by have := rat_mul_le_mul hx3y_le hy3 hy0 (by grind); grind
  have hx2y3_le : x*x*y*y*y ≤ 243 := by have := rat_mul_le_mul hx2y2_le hy3 hy0 (by grind); grind
  have hxy4_le : x*y*y*y*y ≤ 243 := by have := rat_mul_le_mul hxy3_le hy3 hy0 (by grind); grind
  have hy5_le : y*y*y*y*y ≤ 243 := by have := rat_mul_le_mul hy4_le hy3 hy0 (by grind); grind
  have ht2 : (x + y) / 24 ≤ (1 : Rat) / 4 := by
    rw [rat_div_le_iff_le_mul (by grind), Rat.div_def]; have := Rat.inv_mul_cancel (4 : Rat) (by grind); grind
  have ht4 : (x * x * x + x * x * y + x * y * y + y * y * y) / 40320 ≤ (1 : Rat) / 100 := by
    rw [rat_div_le_iff_le_mul (by grind), Rat.div_def]; have := Rat.inv_mul_cancel (100 : Rat) (by grind); grind
  have ht6 : (x*x*x*x*x + x*x*x*x*y + x*x*x*y*y + x*x*y*y*y + x*y*y*y*y + y*y*y*y*y) / 479001600 ≤ (1 : Rat) / 100 := by
    rw [rat_div_le_iff_le_mul (by grind), Rat.div_def]; have := Rat.inv_mul_cancel (100 : Rat) (by grind); grind
  have hbr_nn : 0 ≤ (1 : Rat) / 2 - (x + y) / 24 + (x * x + x * y + y * y) / 720
                  - (x * x * x + x * x * y + x * y * y + y * y * y) / 40320
                  + (x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y) / 3628800
                  - (x*x*x*x*x + x*x*x*x*y + x*x*x*y*y + x*x*y*y*y + x*y*y*y*y + y*y*y*y*y) / 479001600 := by grind
  have hmul := Rat.mul_nonneg hxy_nn hbr_nn
  exact Rat.le_trans alpha6_C_tay_ge (by grind)

theorem S_tay_lower {θ : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ alpha6_rat) :
    θ / 2 ≤ S_tay θ := by
  let x := θ * θ
  have hx0 : 0 ≤ x := rat_sq_nonneg θ
  have hx3 : x ≤ 3 := Rat.le_trans (rat_mul_le_mul hθ1 hθ1 hθ0 alpha6_nonneg) alpha6_sq_le_3
  have hfact : S_tay θ - θ / 2 = θ * ((1 / 2 - x / 6) + (x * x / 120) * (1 - x / 42)
                                     + (x * x * x * x / 362880) * (1 - x / 110)
                                     + x * x * x * x * x * x / 6227020800) := by
    unfold S_tay polyS_int D_tay_int; simp only [pEval]
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    have hc6 := Rat.mul_inv_cancel (6 : Rat) (by grind)
    have hc120 := Rat.mul_inv_cancel (120 : Rat) (by grind)
    have hc42 := Rat.mul_inv_cancel (42 : Rat) (by grind)
    have hc362880 := Rat.mul_inv_cancel (362880 : Rat) (by grind)
    have hc110 := Rat.mul_inv_cancel (110 : Rat) (by grind)
    have hcD := Rat.mul_inv_cancel (6227020800 : Rat) (by grind)
    simp only [Rat.div_def]; grind
  have hx2 : 0 ≤ x * x := rat_sq_nonneg x
  have hx4 : 0 ≤ x * x * x * x := by have := rat_sq_nonneg (x * x); grind
  have hx6 : 0 ≤ x * x * x * x * x * x := by have := Rat.mul_nonneg hx4 hx2; grind
  have h0 : 0 ≤ (1 : Rat) / 2 - x / 6 := by
    have : x / 6 ≤ (1 : Rat) / 2 := by rw [rat_div_le_iff_le_mul (by grind)]; grind
    grind
  have h1 : 0 ≤ (x * x / 120) * (1 - x / 42) :=
    Rat.mul_nonneg (rat_div_nonneg hx2 (by grind)) (by have : x / 42 ≤ 1 := by { rw [rat_div_le_iff_le_mul (by grind)]; grind }; grind)
  have h2 : 0 ≤ (x * x * x * x / 362880) * (1 - x / 110) :=
    Rat.mul_nonneg (rat_div_nonneg hx4 (by grind)) (by have : x / 110 ≤ 1 := by { rw [rat_div_le_iff_le_mul (by grind)]; grind }; grind)
  have h3 : 0 ≤ x * x * x * x * x * x / 6227020800 := rat_div_nonneg hx6 (by grind)
  have hmul := Rat.mul_nonneg hθ0 (by grind : 0 ≤ (1 / 2 - x / 6) + (x * x / 120) * (1 - x / 42) + (x * x * x * x / 362880) * (1 - x / 110) + x * x * x * x * x * x / 6227020800)
  grind

theorem zetaN_pow_hex1 {n : Nat} (hn : 10000000 ≤ n) {m : Nat} (hm : m ≤ n) :
    (1 : Rat) / 2 < ((zetaN n).pow m).re ∧ ((zetaN n).pow m).re ≤ 1 ∧ 0 ≤ ((zetaN n).pow m).im := by
  have htr := taylor_track hn m hm
  let h := alpha6_rat / (n : Rat)
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hh_pos : 0 < h := rat_div_pos alpha6_pos hn_pos
  have hθ0 : 0 ≤ (m : Rat) * h := Rat.mul_nonneg (natCast_nonneg m) (by grind)
  have hθ1 : (m : Rat) * h ≤ alpha6_rat := by
    have h1 := rat_mul_le_mul_of_nonneg_right (natCast_le_natCast hm) (by grind : 0 ≤ h)
    have hnh : (n : Rat) * h = alpha6_rat := by
      show (n : Rat) * (alpha6_rat / (n : Rat)) = alpha6_rat
      rw [Rat.div_def]; have := Rat.mul_inv_cancel (n : Rat) (by grind); grind
    grind
  have h5e8_nn : (0 : Rat) ≤ (1 : Rat) / 500000000 := rat_frac_nonneg (by decide) (by decide)
  have herr_nn : 0 ≤ ((1 : Rat) / 500000000) * ((m : Rat) * h) := Rat.mul_nonneg h5e8_nn hθ0
  have hre_sq : (((zetaN n).pow m).re - C_tay ((m : Rat) * h)) * (((zetaN n).pow m).re - C_tay ((m : Rat) * h))
              ≤ (((1 : Rat) / 500000000) * ((m : Rat) * h)) * (((1 : Rat) / 500000000) * ((m : Rat) * h)) := by
    have hi := rat_sq_nonneg (((zetaN n).pow m).im - S_tay ((m : Rat) * h))
    unfold Qi.normSq tayQi at htr; rw [Qi.sub_re, Qi.sub_im] at htr; simp only [] at htr; grind
  have him_sq : (((zetaN n).pow m).im - S_tay ((m : Rat) * h)) * (((zetaN n).pow m).im - S_tay ((m : Rat) * h))
              ≤ (((1 : Rat) / 500000000) * ((m : Rat) * h)) * (((1 : Rat) / 500000000) * ((m : Rat) * h)) := by
    have hr := rat_sq_nonneg (((zetaN n).pow m).re - C_tay ((m : Rat) * h))
    unfold Qi.normSq tayQi at htr; rw [Qi.sub_re, Qi.sub_im] at htr; simp only [] at htr; grind
  have hre_b := rat_abs_le_of_sq_le herr_nn hre_sq
  have him_b := rat_abs_le_of_sq_le herr_nn him_sq
  have hClo := C_tay_lower hθ0 hθ1
  have hSlo := S_tay_lower hθ0 hθ1
  have herr_small : ((1 : Rat) / 500000000) * ((m : Rat) * h) ≤ (4 : Rat) / 1000000000 := by
    have hmul := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hθ1 alpha6_le_two) h5e8_nn
    grind
  have hre_le1 : ((zetaN n).pow m).re ≤ 1 := by
    have h1 := Qi.normSq_pow_one (zetaN_normSq n) m
    have hi := rat_sq_nonneg ((zetaN n).pow m).im
    unfold Qi.normSq at h1
    exact (rat_abs_le_of_sq_le (by grind) (by grind : ((zetaN n).pow m).re * ((zetaN n).pow m).re ≤ 1 * 1)).2
  have him_nn : 0 ≤ ((zetaN n).pow m).im := by
    have hle : ((1 : Rat) / 500000000) * ((m : Rat) * h) ≤ ((1 : Rat) / 2) * ((m : Rat) * h) :=
      rat_mul_le_mul_of_nonneg_right (by grind) hθ0
    have heq : ((m : Rat) * h) / 2 = ((1 : Rat) / 2) * ((m : Rat) * h) := by rw [Rat.div_def, Rat.div_def]; grind
    grind
  exact ⟨by grind, hre_le1, him_nn⟩

theorem zetaN_pow_arc6 {n : Nat} (hn : 10000000 ≤ n) {m : Nat} (hm : m ≤ 2 * n) :
    0 ≤ ((zetaN n).pow m).im ∧ -((1 : Rat) / 2) < ((zetaN n).pow m).re := by
  by_cases hle : m ≤ n
  · have hq := zetaN_pow_hex1 hn hle
    exact ⟨hq.2.2, by grind⟩
  · let k := m - n
    have hk : k ≤ n := by omega
    have hm_eq : m = n + k := by omega
    rw [hm_eq, Qi.pow_add, Qi.mul_im, Qi.mul_re]
    have hqn := zetaN_pow_hex1 hn (Nat.le_refl n)
    have hqk := zetaN_pow_hex1 hn hk
    have him_nn : 0 ≤ ((zetaN n).pow n).re * ((zetaN n).pow k).im + ((zetaN n).pow n).im * ((zetaN n).pow k).re := by
      have h1 := Rat.mul_nonneg (by grind : 0 ≤ ((zetaN n).pow n).re) hqk.2.2
      have h2 := Rat.mul_nonneg hqn.2.2 (by grind : 0 ≤ ((zetaN n).pow k).re)
      grind
    have hre_prod : (1 : Rat) / 4 < ((zetaN n).pow n).re * ((zetaN n).pow k).re := by
      have ha := Rat.mul_pos (by grind : 0 < ((zetaN n).pow n).re - (1 : Rat) / 2) (by grind : (0 : Rat) < (1 : Rat) / 2)
      have hb := Rat.mul_pos (by grind : 0 < ((zetaN n).pow n).re) (by grind : 0 < ((zetaN n).pow k).re - (1 : Rat) / 2)
      grind
    have him_n_sq : ((zetaN n).pow n).im * ((zetaN n).pow n).im ≤ (3 : Rat) / 4 := by
      have hns := Qi.normSq_pow_one (zetaN_normSq n) n; unfold Qi.normSq at hns
      have hle_re : (1 : Rat) / 2 ≤ ((zetaN n).pow n).re := Rat.le_of_lt hqn.1
      have hmul := rat_mul_le_mul hle_re hle_re (by grind) (by grind)
      grind
    have him_k_sq : ((zetaN n).pow k).im * ((zetaN n).pow k).im ≤ (3 : Rat) / 4 := by
      have hns := Qi.normSq_pow_one (zetaN_normSq n) k; unfold Qi.normSq at hns
      have hle_re : (1 : Rat) / 2 ≤ ((zetaN n).pow k).re := Rat.le_of_lt hqk.1
      have hmul := rat_mul_le_mul hle_re hle_re (by grind) (by grind)
      grind
    have him_prod : ((zetaN n).pow n).im * ((zetaN n).pow k).im ≤ (3 : Rat) / 4 :=
      rat_le_of_sq_le (by grind) (by have hm := rat_mul_le_mul him_n_sq him_k_sq (rat_sq_nonneg _) (by grind); grind)
    exact ⟨him_nn, by grind⟩

theorem zetaN_pow_arc6_weight {n : Nat} (hn : 10000000 ≤ n) {m : Nat} (hm : m ≤ 2 * n) :
    0 ≤ 8 * ((zetaN n).pow m).re + 14 * ((zetaN n).pow m).im - 8 := by
  have harc := zetaN_pow_arc6 hn hm
  have hns := Qi.normSq_pow_one (zetaN_normSq n) m; unfold Qi.normSq at hns
  have hre_le1 : ((zetaN n).pow m).re ≤ 1 :=
    (rat_abs_le_of_sq_le (by grind) (by have := rat_sq_nonneg ((zetaN n).pow m).im; grind : ((zetaN n).pow m).re * ((zetaN n).pow m).re ≤ 1 * 1)).2
  have h1mr : 0 ≤ 1 - ((zetaN n).pow m).re := by grind
  have hlin : 64 * (1 - ((zetaN n).pow m).re) ≤ 196 * (1 + ((zetaN n).pow m).re) := by grind
  have hsq : (8 * (1 - ((zetaN n).pow m).re)) * (8 * (1 - ((zetaN n).pow m).re))
           ≤ (14 * ((zetaN n).pow m).im) * (14 * ((zetaN n).pow m).im) := by
    have hm := rat_mul_le_mul_of_nonneg_right hlin h1mr; grind
  have hle := rat_le_of_sq_le (by have := harc.1; grind) hsq
  grind

theorem zetaN_pow_hex1_weight {n : Nat} (hn : 10000000 ≤ n) {m : Nat} (hm : m ≤ n) :
    0 ≤ 24 * ((zetaN n).pow m).re + 14 * ((zetaN n).pow m).im - 24 := by
  have hq := zetaN_pow_hex1 hn hm
  have hns := Qi.normSq_pow_one (zetaN_normSq n) m; unfold Qi.normSq at hns
  have h1mr : 0 ≤ 1 - ((zetaN n).pow m).re := by grind
  have hlin : 144 * (1 - ((zetaN n).pow m).re) ≤ 49 * (1 + ((zetaN n).pow m).re) := by grind
  have hsq : (12 * (1 - ((zetaN n).pow m).re)) * (12 * (1 - ((zetaN n).pow m).re))
           ≤ (7 * ((zetaN n).pow m).im) * (7 * ((zetaN n).pow m).im) := by
    have hm := rat_mul_le_mul_of_nonneg_right hlin h1mr; grind
  have hle := rat_le_of_sq_le (by have := hq.2.2; grind) hsq
  grind

theorem zetaN_pow_n_near_w6 {n : Nat} (hn : 10000000 ≤ n) :
    ((zetaN n).pow n - w6).normSq ≤ ((154 : Rat) / 1000000000) * ((154 : Rat) / 1000000000) := by
  have htr := taylor_track hn n (Nat.le_refl n)
  have hnh : (n : Rat) * (alpha6_rat / (n : Rat)) = alpha6_rat := by
    rw [Rat.div_def]; have := Rat.mul_inv_cancel (n : Rat) (by have := natCast_pos (n := n) (by omega); grind); grind
  rw [hnh] at htr
  have hsplit : (zetaN n).pow n - w6 = ((zetaN n).pow n - tayQi alpha6_rat) + (tayQi alpha6_rat - w6) :=
    Qi.ext (by rw [Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re]; grind)
           (by rw [Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im]; grind)
  rw [hsplit]
  have h1 : ((zetaN n).pow n - tayQi alpha6_rat).normSq ≤ ((3 : Rat) / 1000000000) * ((3 : Rat) / 1000000000) := by
    have hα : ((1 : Rat) / 500000000) * alpha6_rat ≤ (3 : Rat) / 1000000000 := by
      have hm := Rat.mul_le_mul_of_nonneg_left alpha6_le_11_10 (by grind : (0 : Rat) ≤ (1 : Rat) / 500000000)
      grind
    exact Rat.le_trans htr (rat_mul_le_mul hα hα (Rat.mul_nonneg (by grind) alpha6_nonneg) (by grind))
  have hcomb := Qi.normSq_add_le (by grind) (by grind) h1 alpha6_tayQi_near_w6
  have heq : ((3 : Rat) / 1000000000) + ((151 : Rat) / 1000000000) = (154 : Rat) / 1000000000 := by grind
  rw [heq] at hcomb; exact hcomb

theorem zetaN_sub_one_normSq {n : Nat} (hn : 10000000 ≤ n) :
    ((zetaN n) - Qi.one).normSq ≤ (alpha6_rat / (n : Rat)) * (alpha6_rat / (n : Rat)) := by
  let h := alpha6_rat / (n : Rat)
  change ((zetaN n) - Qi.one).normSq ≤ h * h
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  let t := alpha6_rat / (2 * (n : Rat))
  have ht_eq : 2 * t = h := by
    show 2 * (alpha6_rat / (2 * (n : Rat))) = alpha6_rat / (n : Rat)
    have h1 := Rat.mul_inv_cancel (2 * (n : Rat)) (by grind)
    have h2 := Rat.mul_inv_cancel (n : Rat) (by grind)
    have h3 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    rw [Rat.div_def, Rat.div_def]; grind
  unfold Qi.normSq zetaN stereoQi Qi.one; rw [Qi.sub_re, Qi.sub_im]; simp only []
  have h1pt_ge : 1 ≤ 1 + t * t := by have := rat_sq_nonneg t; grind
  have hc := Rat.mul_inv_cancel (1 + t * t) (by grind)
  have heq : ((1 - t * t) / (1 + t * t) - 1) * ((1 - t * t) / (1 + t * t) - 1)
           + ((2 * t) / (1 + t * t) - 0) * ((2 * t) / (1 + t * t) - 0)
           = (4 * t * t) / (1 + t * t) := by rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  rw [heq, ← ht_eq, rat_div_le_iff_le_mul (by grind : 0 < 1 + t * t)]
  have hmul := Rat.mul_le_mul_of_nonneg_left h1pt_ge (by have := rat_sq_nonneg t; grind : 0 ≤ 4 * t * t)
  grind

theorem zetaN_pow_linear_err {n : Nat} (hn : 10000000 ≤ n) :
    ∀ r : Nat,
      (((zetaN n).pow r - Qi.one) - ⟨0, (r : Rat) * (alpha6_rat / (n : Rat))⟩).normSq
        ≤ (((r : Rat) * (r : Rat)) * ((alpha6_rat / (n : Rat)) * (alpha6_rat / (n : Rat)))) *
          (((r : Rat) * (r : Rat)) * ((alpha6_rat / (n : Rat)) * (alpha6_rat / (n : Rat))))
  | 0 => by
    have h0c : ((0 : Nat) : Rat) = 0 := rfl; rw [h0c]
    have h0 : ((zetaN n).pow 0 - Qi.one) - ⟨0, 0 * (alpha6_rat / (n : Rat))⟩ = Qi.zero :=
      Qi.ext (by rw [Qi.sub_re, Qi.sub_re, Qi.pow_zero]; unfold Qi.one Qi.zero; simp; grind)
             (by rw [Qi.sub_im, Qi.sub_im, Qi.pow_zero]; unfold Qi.one Qi.zero; simp; grind)
    rw [h0]; unfold Qi.normSq Qi.zero; grind
  | r + 1 => by
    let h := alpha6_rat / (n : Rat)
    have ih := zetaN_pow_linear_err hn r
    have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
    have hh0 : 0 ≤ h := rat_div_nonneg alpha6_nonneg hn_pos
    have hbase : ((zetaN n - Qi.one) - ⟨0, h⟩).normSq ≤ (h * h) * (h * h) := by
      let t := alpha6_rat / (2 * (n : Rat))
      have ht_eq : 2 * t = h := by
        show 2 * (alpha6_rat / (2 * (n : Rat))) = alpha6_rat / (n : Rat)
        have h1 := Rat.mul_inv_cancel (2 * (n : Rat)) (by grind)
        have h2 := Rat.mul_inv_cancel (n : Rat) (by grind)
        have h3 := Rat.mul_inv_cancel (2 : Rat) (by grind)
        rw [Rat.div_def, Rat.div_def]; grind
      unfold Qi.normSq zetaN stereoQi Qi.one; rw [Qi.sub_re, Qi.sub_im, Qi.sub_re, Qi.sub_im]; simp only []
      have h1pt_ge : 1 ≤ 1 + t * t := by have := rat_sq_nonneg t; grind
      have hc := Rat.mul_inv_cancel (1 + t * t) (by grind)
      have heq : ((1 - t * t) / (1 + t * t) - 1 - 0) * ((1 - t * t) / (1 + t * t) - 1 - 0)
               + ((2 * t) / (1 + t * t) - 0 - h) * ((2 * t) / (1 + t * t) - 0 - h)
               = (4 * t * t * t * t) / (1 + t * t) := by rw [← ht_eq, Rat.div_def, Rat.div_def, Rat.div_def]; grind
      rw [heq, ← ht_eq, rat_div_le_iff_le_mul (by grind : 0 < 1 + t * t)]
      have hmul := Rat.mul_le_mul_of_nonneg_left h1pt_ge (by have := rat_sq_nonneg (t * t); grind : 0 ≤ (2 * t * (2 * t)) * (2 * t * (2 * t)))
      have := rat_sq_nonneg (t * t); grind
    have hsplit : ((zetaN n).pow (r + 1) - Qi.one) - ⟨0, ((r + 1 : Nat) : Rat) * h⟩
                = (((zetaN n).pow r - Qi.one) - ⟨0, (r : Rat) * h⟩)
                + (((zetaN n - Qi.one) - ⟨0, h⟩) + (zetaN n - Qi.one) * ((zetaN n).pow r - Qi.one)) := by
      rw [Qi.pow_succ, natCast_succ_rat]
      apply Qi.ext
      · rw [Qi.sub_re, Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re, Qi.mul_re, Qi.mul_re]
        unfold Qi.one; simp [Qi.sub_re, Qi.sub_im]; grind
      · rw [Qi.sub_im, Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im, Qi.mul_im, Qi.mul_im]
        unfold Qi.one; simp [Qi.sub_re, Qi.sub_im]; grind
    change (((zetaN n).pow (r + 1) - Qi.one) - ⟨0, ((r + 1 : Nat) : Rat) * h⟩).normSq
         ≤ ((((r + 1 : Nat) : Rat) * ((r + 1 : Nat) : Rat)) * (h * h)) * ((((r + 1 : Nat) : Rat) * ((r + 1 : Nat) : Rat)) * (h * h))
    rw [hsplit]
    have h1 := zetaN_sub_one_normSq hn
    have hzr := Qi.pow_unit_diff_le (zetaN_normSq n) (by unfold Qi.one Qi.normSq; grind) hh0 h1 r
    rw [Qi.one_pow] at hzr
    have hprod : ((zetaN n - Qi.one) * ((zetaN n).pow r - Qi.one)).normSq ≤ ((r : Rat) * (h * h)) * ((r : Rat) * (h * h)) := by
      rw [Qi.normSq_mul]
      have hm := rat_mul_le_mul h1 hzr (Qi.normSq_nonneg _) (rat_sq_nonneg h); grind
    have hr_nn : (0 : Rat) ≤ (r : Rat) := natCast_nonneg r
    have hh2_nn : 0 ≤ h * h := rat_sq_nonneg h
    have hcomb1 := Qi.normSq_add_le hh2_nn (Rat.mul_nonneg hr_nn hh2_nn) hbase hprod
    have hcomb2 := Qi.normSq_add_le (Rat.mul_nonneg (Rat.mul_nonneg hr_nn hr_nn) hh2_nn)
                                    (by have := Rat.mul_nonneg hr_nn hh2_nn; grind) ih hcomb1
    have hle_b : ((r : Rat) * (r : Rat)) * (h * h) + (h * h + (r : Rat) * (h * h))
               ≤ (((r + 1 : Nat) : Rat) * ((r + 1 : Nat) : Rat)) * (h * h) := by
      rw [natCast_succ_rat]; have := Rat.mul_nonneg hr_nn hh2_nn; grind
    exact Rat.le_trans hcomb2 (rat_mul_le_mul hle_b hle_b
      (by have := Rat.mul_nonneg hr_nn hh2_nn; have := Rat.mul_nonneg (Rat.mul_nonneg hr_nn hr_nn) hh2_nn; grind)
      (Rat.mul_nonneg (Rat.mul_nonneg (natCast_nonneg (r + 1)) (natCast_nonneg (r + 1))) hh2_nn))

/-- Exact rational Padé Laplace decay `rhoN(n) = (8n - 5)/(8n + 5)` corresponding to `λ = 5/4`. -/
def rhoN (n : Nat) : Rat := (8 * (n : Rat) - 5) / (8 * (n : Rat) + 5)

theorem rhoN_pos {n : Nat} (hn : 1 ≤ n) : 0 < rhoN n := by
  unfold rhoN; have := natCast_le_natCast hn; exact rat_div_pos (by grind) (by grind)

theorem rhoN_nonneg {n : Nat} (hn : 1 ≤ n) : 0 ≤ rhoN n := by
  have := rhoN_pos hn; grind

theorem rhoN_le_one {n : Nat} (hn : 1 ≤ n) : rhoN n ≤ 1 := by
  unfold rhoN; have := natCast_le_natCast hn; rw [rat_div_le_iff_le_mul (by grind)]; grind

theorem rhoN_sub_one {n : Nat} (hn : 1 ≤ n) :
    rhoN n - 1 = (-10 : Rat) / (8 * (n : Rat) + 5) := by
  unfold rhoN; have := natCast_le_natCast hn
  have hc := Rat.mul_inv_cancel (8 * (n : Rat) + 5) (by grind)
  simp only [Rat.div_def]; grind

def sumRangeRat (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | m + 1 => sumRangeRat f m + f m

theorem rhoN_geomSum (x : Rat) : ∀ n : Nat,
    (1 - x) * sumRangeRat (fun m => ratPow x m) (n + 1) = 1 - ratPow x (n + 1)
  | 0 => by simp [sumRangeRat, ratPow]; grind
  | n + 1 => by rw [sumRangeRat]; have ih := rhoN_geomSum x n; rw [ratPow_succ x (n + 1)]; grind

def E_tay (x : Rat) : Rat := pEval polyE_int x / (D_etay_int : Rat)

def E_exp_cols : List (List Int) :=
  let shE := pShift polyE_int
  pSub2 (pAdd2 (pScale2 2 shE) ([] :: shE)) (pSub2 [pScale 2 polyE_int] [[], polyE_int])

theorem E_exp_h0_zero : pTrim (E_exp_cols.headD []) = [] := by decide

def checkExpStepBound (cols : List (List Int)) (epsNum epsDen : Int) : Bool :=
  match cols with
  | [] => true
  | _ :: rest =>
    let (v, d) := pEval2BoundInt 5 4 1 5000000 rest
    decide (v * epsDen ≤ epsNum * (2 * D_etay_int) * d)

theorem cert_Eexp_bound : checkExpStepBound E_exp_cols 1 1000000000 = true := by decide

theorem E_exp_one_step {n : Nat} (hn : 10000000 ≤ n) {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ (5 : Rat) / 4) :
    let h := (5 : Rat) / (4 * (n : Rat));
    -((1 : Rat) / 1000000000 * h) ≤ E_tay (x + h) - rhoN n * E_tay x ∧
    E_tay (x + h) - rhoN n * E_tay x ≤ (1 : Rat) / 1000000000 * h := by
  intro h
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hh0 : 0 ≤ h := rat_div_nonneg (by grind) (by grind)
  have hh1 : h ≤ (1 : Rat) / 5000000 := by
    show (5 : Rat) / (4 * (n : Rat)) ≤ (1 : Rat) / 5000000
    rw [rat_div_le_iff_le_mul (by grind)]
    have hnR : (10000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
    have h2 := Rat.mul_le_mul_of_nonneg_left (by grind : 4 * (10000000 : Rat) ≤ 4 * (n : Rat)) (by grind : (0 : Rat) ≤ (1 : Rat) / 5000000)
    grind
  have hrho_eq : rhoN n = (2 - h) / (2 + h) := by
    unfold rhoN
    show (8 * (n : Rat) - 5) / (8 * (n : Rat) + 5) = (2 - (5 : Rat) / (4 * (n : Rat))) / (2 + (5 : Rat) / (4 * (n : Rat)))
    have hc1 := Rat.mul_inv_cancel (4 * (n : Rat)) (by grind)
    have hc2 := Rat.mul_inv_cancel (8 * (n : Rat) + 5) (by grind)
    have hc3 := Rat.mul_inv_cancel (2 + (5 : Rat) / (4 * (n : Rat))) (by grind)
    have hnum : (2 - (5 : Rat) / (4 * (n : Rat))) * (4 * (n : Rat)) = 8 * (n : Rat) - 5 := by rw [Rat.div_def]; grind
    have hden : (2 + (5 : Rat) / (4 * (n : Rat))) * (4 * (n : Rat)) = 8 * (n : Rat) + 5 := by rw [Rat.div_def]; grind
    simp only [Rat.div_def] at hnum hden ⊢; grind
  have hid : (2 + h) * (D_etay_int : Rat) * (E_tay (x + h) - rhoN n * E_tay x) = pEval2 E_exp_cols x h := by
    unfold E_exp_cols E_tay
    rw [pEval2_sub, pEval2_add, pEval2_scale, pEval2_sub]
    have hs1 : pEval2 ([] :: pShift polyE_int) x h = h * pEval2 (pShift polyE_int) x h := by simp [pEval2, pEval]; grind
    have hs2 : pEval2 [pScale 2 polyE_int] x h = 2 * pEval polyE_int x := by simp [pEval2, pEval_scale]; grind
    have hs3 : pEval2 [[], polyE_int] x h = h * pEval polyE_int x := by simp [pEval2, pEval]; grind
    rw [hs1, hs2, hs3, ← pEval2_shift, hrho_eq]
    have hcD := Rat.mul_inv_cancel (D_etay_int : Rat) (by have := intCast_pos (a := D_etay_int) (by decide); grind)
    have hc2h := Rat.mul_inv_cancel (2 + h) (by grind)
    simp only [Rat.div_def]; grind
  have hbd_cols : -((1 : Rat) / 1000000000 * (2 * (D_etay_int : Rat)) * h) ≤ pEval2 E_exp_cols x h ∧
                  pEval2 E_exp_cols x h ≤ (1 : Rat) / 1000000000 * (2 * (D_etay_int : Rat)) * h := by
    have h0 := E_exp_h0_zero
    have hb := cert_Eexp_bound
    unfold E_exp_cols at h0 hb ⊢
    cases hce : pSub2 (pAdd2 (pScale2 2 (pShift polyE_int)) ([] :: pShift polyE_int)) (pSub2 [pScale 2 polyE_int] [[], polyE_int]) with
    | nil =>
      simp [pEval2]
      have hDnn : (0 : Rat) ≤ (D_etay_int : Rat) := intCast_nonneg (by decide)
      have := Rat.mul_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 1000000000) (by grind : 0 ≤ 2 * (D_etay_int : Rat))) hh0
      grind
    | cons col0 rest =>
      rw [hce] at h0 hb; simp only [List.headD] at h0; simp only [pEval2]
      have hc0 : pEval col0 x = 0 := by rw [← pEval_trim, h0]; rfl
      rw [hc0]
      unfold checkExpStepBound at hb; simp only [decide_eq_true_eq] at hb
      have h54 : ((5 : Int) : Rat) / ((4 : Int) : Rat) = (5 : Rat) / 4 := rfl
      have hbd := pEval2BoundInt_sound (tNum := 5) (tDen := 4) (hNum := 1) (hDen := 5000000)
                    (by decide) (by decide) (by decide) (by decide) hx0 (by rw [h54]; exact hx1) hh0 hh1 rest
      let v := (pEval2BoundInt 5 4 1 5000000 rest).1
      let d := (pEval2BoundInt 5 4 1 5000000 rest).2
      have hcmp1 : (v : Rat) / (d : Rat) ≤ ((1 * (2 * D_etay_int) : Int) : Rat) / (1000000000 : Rat) :=
        rat_frac_le hbd.1 (by decide) hb
      have hcmp : (v : Rat) / (d : Rat) ≤ (1 : Rat) / 1000000000 * (2 * (D_etay_int : Rat)) := by
        simp only [Rat.intCast_mul] at hcmp1
        have h1 : ((1 : Int) : Rat) = 1 := rfl; have h2 : ((2 : Int) : Rat) = 2 := rfl
        rw [h1, h2] at hcmp1; simp only [Rat.div_def] at hcmp1 ⊢; grind
      have hhi := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hbd.2.2 hcmp) hh0
      have hlo := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (by grind : -((1 : Rat) / 1000000000 * (2 * (D_etay_int : Rat))) ≤ -((v : Rat) / (d : Rat))) hbd.2.1) hh0
      grind
  have hDpos : (0 : Rat) < (D_etay_int : Rat) := intCast_pos (by decide)
  have hsc_pos : 0 < (2 + h) * (D_etay_int : Rat) := Rat.mul_pos (by grind) hDpos
  have h2le : 2 * (D_etay_int : Rat) ≤ (2 + h) * (D_etay_int : Rat) := rat_mul_le_mul_of_nonneg_right (by grind) (by grind)
  have hstep_le : (1 : Rat) / 1000000000 * (2 * (D_etay_int : Rat)) * h ≤ ((2 + h) * (D_etay_int : Rat)) * ((1 : Rat) / 1000000000 * h) := by
    have := Rat.mul_le_mul_of_nonneg_left (rat_mul_le_mul_of_nonneg_right h2le hh0) (by grind : (0 : Rat) ≤ (1 : Rat) / 1000000000); grind
  exact ⟨rat_le_of_mul_le_mul_left hsc_pos (by rw [hid]; grind),
         rat_le_of_mul_le_mul_left hsc_pos (by rw [hid]; grind)⟩

theorem rho_track {n : Nat} (hn : 10000000 ≤ n) :
    ∀ m : Nat, m ≤ n →
      let h := (5 : Rat) / (4 * (n : Rat));
      -((1 : Rat) / 1000000000 * ((m : Rat) * h)) ≤ ratPow (rhoN n) m - E_tay ((m : Rat) * h) ∧
      ratPow (rhoN n) m - E_tay ((m : Rat) * h) ≤ (1 : Rat) / 1000000000 * ((m : Rat) * h)
  | 0, _ => by
    have h0c : ((0 : Nat) : Rat) = 0 := rfl
    have he0 : E_tay 0 = 1 := by unfold E_tay polyE_int D_etay_int; simp [pEval]; grind
    simp only [ratPow, h0c]
    have h0m : (0 : Rat) * ((5 : Rat) / (4 * (n : Rat))) = 0 := by grind
    rw [h0m, he0]; grind
  | m + 1, hm => by
    let h := (5 : Rat) / (4 * (n : Rat))
    have ih := rho_track hn m (by omega)
    have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
    have hh0 : 0 ≤ h := rat_div_nonneg (by grind) (by grind)
    have hx0 : 0 ≤ (m : Rat) * h := Rat.mul_nonneg (natCast_nonneg m) hh0
    have hx1 : (m : Rat) * h ≤ (5 : Rat) / 4 := by
      have h1 := rat_mul_le_mul_of_nonneg_right (natCast_le_natCast (a := m) (b := n) (by omega)) hh0
      have hc4n := Rat.mul_inv_cancel (4 * (n : Rat)) (by grind)
      have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
      have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
      have hinv : (4 * (n : Rat))⁻¹ = (4 : Rat)⁻¹ * (n : Rat)⁻¹ := by grind
      have h2 : (n : Rat) * ((5 : Rat) / (4 * (n : Rat))) = (5 : Rat) / 4 := by simp only [Rat.div_def]; rw [hinv]; grind
      grind
    have hst := E_exp_one_step hn hx0 hx1
    have hrho_nn : 0 ≤ rhoN n := rhoN_nonneg (by omega)
    have hrho_le : rhoN n ≤ 1 := rhoN_le_one (by omega)
    have herr_nn : 0 ≤ (1 : Rat) / 1000000000 * ((m : Rat) * h) := Rat.mul_nonneg (by grind) hx0
    have hmul_hi := Rat.mul_le_mul_of_nonneg_left ih.2 hrho_nn
    have hmul_lo := Rat.mul_le_mul_of_nonneg_left ih.1 hrho_nn
    have hle1 := rat_mul_le_mul_of_nonneg_right hrho_le herr_nn
    have hcast : ((m + 1 : Nat) : Rat) * h = (m : Rat) * h + h := by rw [natCast_succ_rat]; grind
    change -((1 : Rat) / 1000000000 * (((m + 1 : Nat) : Rat) * h)) ≤ ratPow (rhoN n) (m + 1) - E_tay (((m + 1 : Nat) : Rat) * h) ∧
           ratPow (rhoN n) (m + 1) - E_tay (((m + 1 : Nat) : Rat) * h) ≤ (1 : Rat) / 1000000000 * (((m + 1 : Nat) : Rat) * h)
    rw [ratPow_succ, hcast]; grind

def e_base_rat : Rat := (e_base_num : Rat) / (e_base_den : Rat)

theorem E_tay_lam_near_ebase :
    -((1 : Rat) / 1000000000) ≤ E_tay ((5 : Rat) / 4) - e_base_rat ∧
    E_tay ((5 : Rat) / 4) - e_base_rat ≤ (1 : Rat) / 1000000000 := by
  have hb := pEvalBox_sound 5 4 (by decide) (by decide) polyE_int
  let lo := (pEvalBox 5 4 polyE_int).1
  let hi := (pEvalBox 5 4 polyE_int).2
  have h1 : (e_base_num - 1) * D_etay_int ≤ lo * e_base_den := by decide
  have h2 : hi * e_base_den ≤ (e_base_num + 1) * D_etay_int := by decide
  have hDpos : (0 : Rat) < (D_etay_int : Rat) := intCast_pos (by decide)
  have hloR := rat_div_le_div_of_pos hb.1 hDpos
  have hhiR := rat_div_le_div_of_pos hb.2 hDpos
  have h54 : ((5 : Int) : Rat) / ((4 : Int) : Rat) = (5 : Rat) / 4 := rfl
  rw [h54] at hloR hhiR
  have hf1 := rat_frac_le (a := e_base_num - 1) (b := e_base_den) (c := lo) (d := D_etay_int) (by decide) (by decide) h1
  have hf2 := rat_frac_le (a := hi) (b := D_etay_int) (c := e_base_num + 1) (d := e_base_den) (by decide) (by decide) h2
  have heq1 : ((e_base_num - 1 : Int) : Rat) / (e_base_den : Rat) = e_base_rat - (1 : Rat) / 1000000000 := by
    unfold e_base_rat e_base_num e_base_den; grind
  have heq2 : ((e_base_num + 1 : Int) : Rat) / (e_base_den : Rat) = e_base_rat + (1 : Rat) / 1000000000 := by
    unfold e_base_rat e_base_num e_base_den; grind
  rw [heq1] at hf1; rw [heq2] at hf2
  unfold E_tay; grind

theorem rhoN_pow_n_near_ebase {n : Nat} (hn : 10000000 ≤ n) :
    -((3 : Rat) / 1000000000) ≤ ratPow (rhoN n) n - e_base_rat ∧
    ratPow (rhoN n) n - e_base_rat ≤ (3 : Rat) / 1000000000 := by
  have htr := rho_track hn n (Nat.le_refl n)
  have hnh : (n : Rat) * ((5 : Rat) / (4 * (n : Rat))) = (5 : Rat) / 4 := by
    have hn_ne : (n : Rat) ≠ 0 := by have := natCast_pos (n := n) (by omega); grind
    have hc4n := Rat.mul_inv_cancel (4 * (n : Rat)) (by grind)
    have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
    have hcn := Rat.mul_inv_cancel (n : Rat) hn_ne
    have hinv : (4 * (n : Rat))⁻¹ = (4 : Rat)⁻¹ * (n : Rat)⁻¹ := by grind
    simp only [Rat.div_def]; rw [hinv]; grind
  dsimp only at htr; rw [hnh] at htr
  have heb := E_tay_lam_near_ebase
  grind

theorem rhoN_pow_n1_near_ebase {n : Nat} (hn : 10000000 ≤ n) :
    -((128 : Rat) / 1000000000) ≤ ratPow (rhoN n) (n + 1) - e_base_rat ∧
    ratPow (rhoN n) (n + 1) - e_base_rat ≤ (128 : Rat) / 1000000000 := by
  have h1 := rhoN_pow_n_near_ebase hn
  rw [ratPow_succ]
  have hsub := rhoN_sub_one (n := n) (by omega)
  have hnn := ratPow_nonneg (rhoN_nonneg (n := n) (by omega)) n
  have hle1 := ratPow_le_one (rhoN_nonneg (n := n) (by omega)) (rhoN_le_one (n := n) (by omega)) n
  have hstep_le : (10 : Rat) / (8 * (n : Rat) + 5) ≤ (125 : Rat) / 1000000000 := by
    rw [rat_div_le_iff_le_mul (by have := natCast_pos (n := n) (by omega); grind)]
    have hnR : (10000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
    have h2c := Rat.mul_le_mul_of_nonneg_left (by grind : 8 * (10000000 : Rat) + 5 ≤ 8 * (n : Rat) + 5) (by grind : (0 : Rat) ≤ (125 : Rat) / 1000000000)
    grind
  have hneg_lo : -((125 : Rat) / 1000000000) ≤ rhoN n - 1 := by rw [hsub]; rw [Rat.div_def] at hstep_le ⊢; grind
  have hneg_hi : rhoN n - 1 ≤ 0 := by have := rhoN_le_one (n := n) (by omega); grind
  have hprod_lo : -((125 : Rat) / 1000000000) ≤ (rhoN n - 1) * ratPow (rhoN n) n := by
    have ha := rat_mul_le_mul_of_nonneg_right hneg_lo hnn
    have hb := rat_mul_le_mul_of_nonneg_right hle1 (by grind : (0 : Rat) ≤ (125 : Rat) / 1000000000)
    grind
  have hprod_hi : (rhoN n - 1) * ratPow (rhoN n) n ≤ 0 := by
    have := rat_mul_le_mul_of_nonneg_right hneg_hi hnn; grind
  grind

theorem S0_laplace_bound {n : Nat} (hn : 10000000 ≤ n) :
    sumRangeRat (fun m => ratPow (rhoN n) m) (n + 1)
      ≤ ((I0_ub_int : Rat) / (D_I_int : Rat) + (1 : Rat) / 5000000) * (n : Rat) := by
  have hg := rhoN_geomSum (rhoN n) n
  have hsub := rhoN_sub_one (n := n) (by omega)
  have h1mr : 1 - rhoN n = (10 : Rat) / (8 * (n : Rat) + 5) := by rw [← Rat.neg_sub, hsub]; simp only [Rat.div_def]; grind
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hS_eq : sumRangeRat (fun m => ratPow (rhoN n) m) (n + 1) = (8 * (n : Rat) + 5) / 10 * (1 - ratPow (rhoN n) (n + 1)) := by
    have hc10 := Rat.mul_inv_cancel (10 : Rat) (by grind)
    have hc8 := Rat.mul_inv_cancel (8 * (n : Rat) + 5) (by grind)
    rw [h1mr] at hg
    have hmul := congrArg (fun t => ((8 * (n : Rat) + 5) / 10) * t) hg
    simp only [Rat.div_def] at hmul ⊢; grind
  rw [hS_eq]
  have hn1 := rhoN_pow_n1_near_ebase hn
  have h1me : 1 - ratPow (rhoN n) (n + 1) ≤ (1 - e_base_rat) + (128 : Rat) / 1000000000 := by grind
  have hmul := Rat.mul_le_mul_of_nonneg_left h1me (rat_div_nonneg (by grind : 0 ≤ 8 * (n : Rat) + 5) (by grind : (0 : Rat) < 10))
  have hI0_le : ((4 : Rat) / 5) * (1 - e_base_rat) ≤ (I0_ub_int : Rat) / (D_I_int : Rat) := by
    have hint : (4 * (e_base_den - e_base_num)) * D_I_int ≤ I0_ub_int * (5 * e_base_den) := by decide
    have hf := rat_frac_le (a := 4 * (e_base_den - e_base_num)) (b := 5 * e_base_den) (c := I0_ub_int) (d := D_I_int) (by decide) (by decide) hint
    have heq : ((4 : Rat) / 5) * (1 - e_base_rat) = ((4 * (e_base_den - e_base_num) : Int) : Rat) / ((5 * e_base_den : Int) : Rat) := by
      unfold e_base_rat e_base_num e_base_den; grind
    rw [heq]; exact hf
  have h1_le_n : (1 : Rat) ≤ (n : Rat) / 10000000 := by
    rw [rat_le_div_iff_mul_le (by grind)]
    have := natCast_le_natCast hn; grind
  have he_le1 : 1 - e_base_rat ≤ 1 := by unfold e_base_rat e_base_num e_base_den; grind
  have htail : (8 * (n : Rat) + 5) / 10 * ((1 - e_base_rat) + (128 : Rat) / 1000000000)
             = (n : Rat) * (((4 : Rat) / 5) * (1 - e_base_rat) + ((4 : Rat) / 5) * ((128 : Rat) / 1000000000))
               + (1 : Rat) / 2 * ((1 - e_base_rat) + (128 : Rat) / 1000000000) := by
    have hc10 := Rat.mul_inv_cancel (10 : Rat) (by grind)
    have hc5 := Rat.mul_inv_cancel (5 : Rat) (by grind)
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    simp only [Rat.div_def]; grind
  rw [htail] at hmul
  have hrem_le : (1 : Rat) / 2 * ((1 - e_base_rat) + (128 : Rat) / 1000000000)
               ≤ ((1 : Rat) / 2 * (1 + (128 : Rat) / 1000000000)) / 10000000 * (n : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (by grind : (1 - e_base_rat) + (128 : Rat) / 1000000000 ≤ 1 + (128 : Rat) / 1000000000) (by grind : (0 : Rat) ≤ (1 : Rat) / 2)
    have h2 := Rat.mul_le_mul_of_nonneg_left h1_le_n (by grind : (0 : Rat) ≤ (1 : Rat) / 2 * (1 + (128 : Rat) / 1000000000))
    have h3 : (1 : Rat) / 2 * (1 + (128 : Rat) / 1000000000) * ((n : Rat) / 10000000)
            = ((1 : Rat) / 2 * (1 + (128 : Rat) / 1000000000)) / 10000000 * (n : Rat) := by simp only [Rat.div_def]; grind
    grind
  have hconst : ((4 : Rat) / 5) * ((128 : Rat) / 1000000000) + ((1 : Rat) / 2 * (1 + (128 : Rat) / 1000000000)) / 10000000 ≤ (1 : Rat) / 5000000 := by grind
  have hmain := Rat.mul_le_mul_of_nonneg_left
    (by grind : ((4 : Rat) / 5) * (1 - e_base_rat) + ((4 : Rat) / 5) * ((128 : Rat) / 1000000000) + ((1 : Rat) / 2 * (1 + (128 : Rat) / 1000000000)) / 10000000 ≤ (I0_ub_int : Rat) / (D_I_int : Rat) + (1 : Rat) / 5000000)
    (by grind : 0 ≤ (n : Rat))
  grind

theorem mul_I_lam_alg {ar ai lam w : Rat} (hden : lam * lam + w * w ≠ 0) :
    (⟨-lam, w⟩ : Qi) * ⟨(-ar * lam + ai * w) / (lam * lam + w * w), (-ar * w - ai * lam) / (lam * lam + w * w)⟩ = ⟨ar, ai⟩ := by
  have hc := Rat.mul_inv_cancel (lam * lam + w * w) hden
  apply Qi.ext
  · rw [Qi.mul_re]; simp only [Rat.div_def]; grind
  · rw [Qi.mul_im]; simp only [Rat.div_def]; grind

theorem I_lam_normSq_alg {u v : Qi} {d : Rat} (hd : 0 < d) (huv : u.normSq * v.normSq ≤ 4) (hdu : d * d ≤ u.normSq) :
    v.normSq ≤ (2 / d) * (2 / d) := by
  have hd2 : 0 < d * d := Rat.mul_pos hd hd
  have hcd := Rat.mul_inv_cancel d (by grind)
  have hR : (d * d) * ((2 / d) * (2 / d)) = 4 := by simp only [Rat.div_def]; grind
  have h1 : (d * d) * v.normSq ≤ 4 := Rat.le_trans (rat_mul_le_mul_of_nonneg_right hdu (Qi.normSq_nonneg v)) huv
  exact rat_le_of_mul_le_mul_left hd2 (by rw [hR]; exact h1)

theorem smul_div_n_mul_alg {lam r a n : Rat} {z : Qi} (hn : n ≠ 0) :
    (⟨-lam / n, r * (a / n)⟩ : Qi) * Qi.smul n z = (⟨-lam, r * a⟩ : Qi) * z := by
  have hcn := Rat.inv_mul_cancel n hn
  apply Qi.ext
  · unfold Qi.smul; rw [Qi.mul_re, Qi.mul_re]; simp only [Rat.div_def]; grind
  · unfold Qi.smul; rw [Qi.mul_im, Qi.mul_im]; simp only [Rat.div_def]; grind

theorem geomSum_sq_cancel3_alg {r a n : Rat} (hr : r ≠ 0) (ha : a ≠ 0) (hn : n ≠ 0) :
    (3 * ((r * (a / n)) * (r * (a / n)))) * (3 * ((r * (a / n)) * (r * (a / n)))) *
    ((n * n) * ((2 / (r * a)) * (2 / (r * a))))
    = (6 * r * (a / n)) * (6 * r * (a / n)) := by
  have hcr := Rat.mul_inv_cancel r hr
  have hca := Rat.mul_inv_cancel a ha
  have hcn := Rat.mul_inv_cancel n hn
  have hcra := Rat.mul_inv_cancel (r * a) (by grind)
  have hinv_ra : (r * a)⁻¹ = r⁻¹ * a⁻¹ := by grind
  simp only [Rat.div_def]; rw [hinv_ra]; grind

def I_lam6 (r : Nat) : Qi :=
  let ar := e_base_rat * (hexPow r).re - 1
  let ai := e_base_rat * (hexPow r).im
  let lam := (5 : Rat) / 4
  let w := (r : Rat) * alpha6_rat
  let den := lam * lam + w * w
  ⟨(-ar * lam + ai * w) / den, (-ar * w - ai * lam) / den⟩

theorem mul_I_lam6 (r : Nat) :
    (⟨-((5 : Rat) / 4), (r : Rat) * alpha6_rat⟩ : Qi) * I_lam6 r = Qi.smul e_base_rat (hexPow r) - Qi.one := by
  have hden_pos : 0 < ((5 : Rat) / 4) * ((5 : Rat) / 4) + ((r : Rat) * alpha6_rat) * ((r : Rat) * alpha6_rat) := by
    have := rat_sq_nonneg ((r : Rat) * alpha6_rat); grind
  have heq : Qi.smul e_base_rat (hexPow r) - Qi.one = ⟨e_base_rat * (hexPow r).re - 1, e_base_rat * (hexPow r).im⟩ := by
    unfold Qi.smul Qi.one; apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im] <;> grind
  rw [heq]
  exact mul_I_lam_alg (by grind)

theorem I_lam6_normSq_le {r : Nat} (hr : 1 ≤ r) :
    (I_lam6 r).normSq ≤ (2 / ((r : Rat) * alpha6_rat)) * (2 / ((r : Rat) * alpha6_rat)) := by
  have hns : ((⟨-((5 : Rat) / 4), (r : Rat) * alpha6_rat⟩ : Qi) * I_lam6 r).normSq
           = (Qi.smul e_base_rat (hexPow r) - Qi.one).normSq := congrArg Qi.normSq (mul_I_lam6 r)
  rw [Qi.normSq_mul] at hns
  have hfac_ge : ((r : Rat) * alpha6_rat) * ((r : Rat) * alpha6_rat)
               ≤ (⟨-((5 : Rat) / 4), (r : Rat) * alpha6_rat⟩ : Qi).normSq := by
    unfold Qi.normSq; simp only []; have := rat_sq_nonneg (-((5 : Rat) / 4)); grind
  have hdiff : (Qi.smul e_base_rat (hexPow r) - Qi.one).normSq ≤ 4 := by
    have heb_nn : 0 ≤ e_base_rat := by unfold e_base_rat e_base_num e_base_den; grind
    have heb_le1 : e_base_rat ≤ 1 := by unfold e_base_rat e_base_num e_base_den; grind
    have h1 : (Qi.smul e_base_rat (hexPow r)).normSq ≤ 1 * 1 := by
      rw [Qi.normSq_smul_rat, hexPow_normSq r]; have := rat_mul_le_mul heb_le1 heb_le1 heb_nn (by grind); grind
    have h2 : Qi.one.normSq ≤ 1 * 1 := by unfold Qi.one Qi.normSq; grind
    have hc := Qi.normSq_sub_le (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) ≤ 1) h1 h2
    grind
  exact I_lam_normSq_alg (Rat.mul_pos (natCast_pos (by omega)) alpha6_pos) (by rw [hns]; exact hdiff) hfac_ge

def hexPowInt (r : Nat) : Int × Int :=
  match r % 6 with
  | 0 => (d6_int, 0)
  | 1 => (c6_int, s6_int)
  | 2 => (-c6_int, s6_int)
  | 3 => (-d6_int, 0)
  | 4 => (-c6_int, -s6_int)
  | _ => (c6_int, -s6_int)

theorem hexPow_eq_int (r : Nat) :
    hexPow r = ⟨((hexPowInt r).1 : Rat) / (d6_int : Rat), ((hexPowInt r).2 : Rat) / (d6_int : Rat)⟩ := by
  unfold hexPow hexPowInt
  have hc := Rat.mul_inv_cancel (d6_int : Rat) (by have := intCast_pos (a := d6_int) (by decide); grind)
  have hmod : r % 6 = 0 ∨ r % 6 = 1 ∨ r % 6 = 2 ∨ r % 6 = 3 ∨ r % 6 = 4 ∨ r % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · simp only [h]; apply Qi.ext <;> simp only [Rat.div_def] <;> grind
  · simp only [h]
  · simp only [h]; apply Qi.ext <;> simp only [Rat.intCast_neg, Rat.div_def] <;> grind
  · simp only [h]; apply Qi.ext <;> simp only [Rat.intCast_neg, Rat.div_def] <;> grind
  · simp only [h]; apply Qi.ext <;> simp only [Rat.intCast_neg, Rat.div_def] <;> grind
  · simp only [h]; apply Qi.ext <;> simp only [Rat.intCast_neg, Rat.div_def] <;> grind

def checkITable : Nat → List Int → List Int → List Int → Bool
  | _, [], [], [] => true
  | r, rn :: rns, in_ :: ins, ub :: ubs =>
    let (hr, hi) := hexPowInt r
    let dx := (-25000000 * rn - 20943948 * Int.ofNat r * in_) * d6_int - 2000000 * (e_base_num * hr - e_base_den * d6_int)
    let dy := (-25000000 * in_ + 20943948 * Int.ofNat r * rn) * d6_int - 2000000 * (e_base_num * hi)
    let rhs := (25000000 * 25000000 + (20943948 * Int.ofNat r) * (20943948 * Int.ofNat r)) * (d6_int * d6_int)
    decide (dx * dx + dy * dy ≤ rhs) &&
    decide ((0 : Int) ≤ ub) &&
    decide (rn * rn + in_ * in_ ≤ ub * ub) &&
    checkITable (r + 1) rns ins ubs
  | _, _, _, _ => false

theorem cert_ITable : checkITable 1 I_re_list I_im_list I_abs_ub_list = true := by decide

theorem I_table_hRR_alg {d6 r : Rat} :
    (((2000000000000000 : Rat) * d6) * ((2000000000000000 : Rat) * d6)) *
    ((((5 : Rat) / 4) * ((5 : Rat) / 4) + (r * ((10471974 : Rat) / 10000000)) * (r * ((10471974 : Rat) / 10000000))) *
     (((1 : Rat) / 100000000) * ((1 : Rat) / 100000000)))
    = (25000000 * 25000000 + (20943948 * r) * (20943948 * r)) * (d6 * d6) := by
  have h1 : ((2000000000000000 : Rat) * ((5 : Rat) / 4)) * ((1 : Rat) / 100000000) = 25000000 := by grind
  have h2 : ((2000000000000000 : Rat) * ((10471974 : Rat) / 10000000)) * ((1 : Rat) / 100000000) = 20943948 := by grind
  have hgen : ∀ (S a b s : Rat),
      ((S * d6) * (S * d6)) * ((a * a + (r * b) * (r * b)) * (s * s))
      = ((S * a * s) * (S * a * s) + (S * b * s * r) * (S * b * s * r)) * (d6 * d6) := fun _ _ _ _ => by grind
  rw [hgen 2000000000000000 ((5 : Rat) / 4) ((10471974 : Rat) / 10000000) ((1 : Rat) / 100000000), h1, h2]

theorem I_table_elem_sound {r : Nat} {rn in_ ub : Int}
    (h1 : let (hr, hi) := hexPowInt r
          let dx := (-25000000 * rn - 20943948 * Int.ofNat r * in_) * d6_int - 2000000 * (e_base_num * hr - e_base_den * d6_int)
          let dy := (-25000000 * in_ + 20943948 * Int.ofNat r * rn) * d6_int - 2000000 * (e_base_num * hi)
          dx * dx + dy * dy ≤ (25000000 * 25000000 + (20943948 * Int.ofNat r) * (20943948 * Int.ofNat r)) * (d6_int * d6_int))
    (h2 : (0 : Int) ≤ ub) (h3 : rn * rn + in_ * in_ ≤ ub * ub) :
    let Ia : Qi := ⟨(rn : Rat) / (D_I_int : Rat), (in_ : Rat) / (D_I_int : Rat)⟩
    (I_lam6 r - Ia).normSq ≤ ((1 : Rat) / (D_I_int : Rat)) * ((1 : Rat) / (D_I_int : Rat)) ∧
    Ia.normSq ≤ ((ub : Rat) / (D_I_int : Rat)) * ((ub : Rat) / (D_I_int : Rat)) ∧
    0 ≤ (ub : Rat) / (D_I_int : Rat) := by
  intro Ia
  have hDI_pos : (0 : Rat) < (D_I_int : Rat) := intCast_pos (by decide)
  have hd6_pos : (0 : Rat) < (d6_int : Rat) := intCast_pos (by decide)
  have hS_pos : (0 : Rat) < (2000000000000000 : Rat) * (d6_int : Rat) := Rat.mul_pos (by grind) hd6_pos
  have hden_pos : (0 : Rat) < ((5 : Rat) / 4) * ((5 : Rat) / 4) + ((r : Rat) * alpha6_rat) * ((r : Rat) * alpha6_rat) := by
    have := rat_sq_nonneg ((r : Rat) * alpha6_rat); grind
  have hmul : (⟨-((5 : Rat) / 4), (r : Rat) * alpha6_rat⟩ : Qi) * (Ia - I_lam6 r)
            = (⟨-((5 : Rat) / 4), (r : Rat) * alpha6_rat⟩ : Qi) * Ia - (Qi.smul e_base_rat (hexPow r) - Qi.one) := by
    rw [Qi.mul_sub, mul_I_lam6 r]
  have hdx_eq : ((⟨-((5 : Rat) / 4), (r : Rat) * alpha6_rat⟩ : Qi) * (Ia - I_lam6 r)).re * ((2000000000000000 : Rat) * (d6_int : Rat))
              = (((-25000000 * rn - 20943948 * Int.ofNat r * in_) * d6_int - 2000000 * (e_base_num * (hexPowInt r).1 - e_base_den * d6_int) : Int) : Rat) := by
    rw [hmul, hexPow_eq_int r]
    unfold Ia Qi.smul Qi.one alpha6_rat e_base_rat D_I_int e_base_den
    rw [Qi.sub_re, Qi.mul_re, Qi.sub_re]; simp only []
    have hinv4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
    have hinv7 := Rat.mul_inv_cancel (10000000 : Rat) (by grind)
    have hinv8 := Rat.mul_inv_cancel (100000000 : Rat) (by grind)
    have hinv9 := Rat.mul_inv_cancel (1000000000 : Rat) (by grind)
    have hinvd := Rat.mul_inv_cancel (d6_int : Rat) (by grind)
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg, Rat.div_def]
    have h25m : ((25000000 : Int) : Rat) = 25000000 := rfl
    have h20m : ((20943948 : Int) : Rat) = 20943948 := rfl
    have h2m : ((2000000 : Int) : Rat) = 2000000 := rfl
    have h1e9 : ((1000000000 : Int) : Rat) = 1000000000 := rfl
    have hrC : ((Int.ofNat r : Int) : Rat) = (r : Rat) := rfl
    rw [h25m, h20m, h2m, h1e9, hrC]; grind
  have hdy_eq : ((⟨-((5 : Rat) / 4), (r : Rat) * alpha6_rat⟩ : Qi) * (Ia - I_lam6 r)).im * ((2000000000000000 : Rat) * (d6_int : Rat))
              = (((-25000000 * in_ + 20943948 * Int.ofNat r * rn) * d6_int - 2000000 * (e_base_num * (hexPowInt r).2) : Int) : Rat) := by
    rw [hmul, hexPow_eq_int r]
    unfold Ia Qi.smul Qi.one alpha6_rat e_base_rat D_I_int e_base_den
    rw [Qi.sub_im, Qi.mul_im, Qi.sub_im]; simp only []
    have hinv4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
    have hinv7 := Rat.mul_inv_cancel (10000000 : Rat) (by grind)
    have hinv8 := Rat.mul_inv_cancel (100000000 : Rat) (by grind)
    have hinv9 := Rat.mul_inv_cancel (1000000000 : Rat) (by grind)
    have hinvd := Rat.mul_inv_cancel (d6_int : Rat) (by grind)
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg, Rat.div_def]
    have h25m : ((25000000 : Int) : Rat) = 25000000 := rfl
    have h20m : ((20943948 : Int) : Rat) = 20943948 := rfl
    have h2m : ((2000000 : Int) : Rat) = 2000000 := rfl
    have hrC : ((Int.ofNat r : Int) : Rat) = (r : Rat) := rfl
    rw [h25m, h20m, h2m, hrC]; grind
  have h1R := Rat.intCast_le_intCast.mpr h1
  simp only [Rat.intCast_add, Rat.intCast_mul] at h1R
  have hprod_le : (((2000000000000000 : Rat) * (d6_int : Rat)) * ((2000000000000000 : Rat) * (d6_int : Rat))) *
                  (((⟨-((5 : Rat) / 4), (r : Rat) * alpha6_rat⟩ : Qi) * (Ia - I_lam6 r)).normSq)
                ≤ (((2000000000000000 : Rat) * (d6_int : Rat)) * ((2000000000000000 : Rat) * (d6_int : Rat))) *
                  ((((5 : Rat) / 4) * ((5 : Rat) / 4) + ((r : Rat) * alpha6_rat) * ((r : Rat) * alpha6_rat)) *
                   (((1 : Rat) / (D_I_int : Rat)) * ((1 : Rat) / (D_I_int : Rat)))) := by
    have hL : (((2000000000000000 : Rat) * (d6_int : Rat)) * ((2000000000000000 : Rat) * (d6_int : Rat))) *
              (((⟨-((5 : Rat) / 4), (r : Rat) * alpha6_rat⟩ : Qi) * (Ia - I_lam6 r)).normSq)
            = (((-25000000 * rn - 20943948 * Int.ofNat r * in_) * d6_int - 2000000 * (e_base_num * (hexPowInt r).1 - e_base_den * d6_int) : Int) : Rat) *
              (((-25000000 * rn - 20943948 * Int.ofNat r * in_) * d6_int - 2000000 * (e_base_num * (hexPowInt r).1 - e_base_den * d6_int) : Int) : Rat) +
              (((-25000000 * in_ + 20943948 * Int.ofNat r * rn) * d6_int - 2000000 * (e_base_num * (hexPowInt r).2) : Int) : Rat) *
              (((-25000000 * in_ + 20943948 * Int.ofNat r * rn) * d6_int - 2000000 * (e_base_num * (hexPowInt r).2) : Int) : Rat) := by
      rw [← hdx_eq, ← hdy_eq]; unfold Qi.normSq; grind
    have hRR : (((2000000000000000 : Rat) * (d6_int : Rat)) * ((2000000000000000 : Rat) * (d6_int : Rat))) *
               ((((5 : Rat) / 4) * ((5 : Rat) / 4) + ((r : Rat) * alpha6_rat) * ((r : Rat) * alpha6_rat)) *
                (((1 : Rat) / (D_I_int : Rat)) * ((1 : Rat) / (D_I_int : Rat))))
             = (((25000000 : Int) : Rat) * ((25000000 : Int) : Rat) + (((20943948 : Int) : Rat) * ((Int.ofNat r : Int) : Rat)) * (((20943948 : Int) : Rat) * ((Int.ofNat r : Int) : Rat))) *
               ((d6_int : Rat) * (d6_int : Rat)) := by
      unfold alpha6_rat D_I_int
      have h25m : ((25000000 : Int) : Rat) = 25000000 := rfl
      have h20m : ((20943948 : Int) : Rat) = 20943948 := rfl
      have hDI : ((100000000 : Int) : Rat) = 100000000 := rfl
      have hrC : ((Int.ofNat r : Int) : Rat) = (r : Rat) := rfl
      rw [h25m, h20m, hDI, hrC]; exact I_table_hRR_alg
    rw [hL, hRR]; exact h1R
  have hstep1 := rat_le_of_mul_le_mul_left (Rat.mul_pos hS_pos hS_pos) hprod_le
  rw [Qi.normSq_mul] at hstep1
  have hfac_eq : (⟨-((5 : Rat) / 4), (r : Rat) * alpha6_rat⟩ : Qi).normSq
               = ((5 : Rat) / 4) * ((5 : Rat) / 4) + ((r : Rat) * alpha6_rat) * ((r : Rat) * alpha6_rat) := by
    unfold Qi.normSq; simp only []; grind
  rw [hfac_eq] at hstep1
  have hstep2 := rat_le_of_mul_le_mul_left hden_pos hstep1
  refine ⟨by rw [Qi.normSq_sub_comm]; exact hstep2, ?_, rat_div_nonneg (intCast_nonneg h2) hDI_pos⟩
  unfold Ia Qi.normSq; simp only []
  have h3R := Rat.intCast_le_intCast.mpr h3
  simp only [Rat.intCast_add, Rat.intCast_mul] at h3R
  have := rat_mul_le_mul_of_nonneg_right h3R (rat_sq_nonneg (D_I_int : Rat)⁻¹)
  rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind

theorem geomSum_step67_close {n r : Nat} {wr : Qi} (hn : 10000000 ≤ n) (hr1 : 1 ≤ r)
    (hrh_sm : (r : Rat) * (alpha6_rat / (n : Rat)) ≤ (1 : Rat) / 100000)
    (hwr_lin : ((wr - Qi.one) - ⟨-((5 : Rat) / 4) / (n : Rat), (r : Rat) * (alpha6_rat / (n : Rat))⟩).normSq
             ≤ (3 * (((r : Rat) * (alpha6_rat / (n : Rat))) * ((r : Rat) * (alpha6_rat / (n : Rat)))))
               * (3 * (((r : Rat) * (alpha6_rat / (n : Rat))) * ((r : Rat) * (alpha6_rat / (n : Rat))))))
    (hrhs_le : ((wr - Qi.one) * (Qi.geomSum wr n - Qi.smul (n : Rat) (I_lam6 r))).normSq
             ≤ ((r : Rat) * ((867 : Rat) / 1000000000)) * ((r : Rat) * ((867 : Rat) / 1000000000))) :
    (Qi.geomSum wr n - Qi.smul (n : Rat) (I_lam6 r)).normSq
      ≤ (((89 : Rat) / 100000000) * (n : Rat)) * (((89 : Rat) / 100000000) * (n : Rat)) := by
  let h := alpha6_rat / (n : Rat)
  let lam := (5 : Rat) / 4
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hh_pos : 0 < h := rat_div_pos alpha6_pos hn_pos
  have hr_pos : (0 : Rat) < (r : Rat) := natCast_pos (by omega)
  have hrh_pos : 0 < (r : Rat) * h := Rat.mul_pos hr_pos hh_pos
  have hden_lb : (((99 : Rat) / 100) * ((r : Rat) * h)) * (((99 : Rat) / 100) * ((r : Rat) * h)) ≤ (wr - Qi.one).normSq := by
    by_cases hge : (((99 : Rat) / 100) * ((r : Rat) * h)) * (((99 : Rat) / 100) * ((r : Rat) * h)) ≤ (wr - Qi.one).normSq
    · exact hge
    · exfalso
      have hlt := Rat.not_le.mp hge
      have hrev : (⟨-lam / (n : Rat), (r : Rat) * h⟩ : Qi) = (wr - Qi.one) - ((wr - Qi.one) - ⟨-lam / (n : Rat), (r : Rat) * h⟩) := by
        apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im] <;> grind
      have hns_ge : ((r : Rat) * h) * ((r : Rat) * h) ≤ (⟨-lam / (n : Rat), (r : Rat) * h⟩ : Qi).normSq := by
        unfold Qi.normSq; simp only []; have := rat_sq_nonneg (-lam / (n : Rat)); grind
      have hcomb := Qi.normSq_sub_le (Rat.mul_nonneg (by grind) (by grind : 0 ≤ (r : Rat) * h))
                                     (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 3) (rat_sq_nonneg ((r : Rat) * h)))
                                     (Rat.le_of_lt hlt) hwr_lin
      rw [← hrev] at hcomb
      have h3rh2_sm : 3 * (((r : Rat) * h) * ((r : Rat) * h)) ≤ ((1 : Rat) / 1000) * ((r : Rat) * h) := by
        have h1 : 3 * ((r : Rat) * h) ≤ (1 : Rat) / 1000 := by grind
        have := rat_mul_le_mul_of_nonneg_right h1 (by grind : 0 ≤ (r : Rat) * h); grind
      have hsum_lt : ((99 : Rat) / 100) * ((r : Rat) * h) + 3 * (((r : Rat) * h) * ((r : Rat) * h)) < (r : Rat) * h := by
        have := Rat.mul_pos (by grind : 0 < 1 - ((99 : Rat) / 100 + (1 : Rat) / 1000)) hrh_pos; grind
      have hsq_lt : (((99 : Rat) / 100) * ((r : Rat) * h) + 3 * (((r : Rat) * h) * ((r : Rat) * h))) *
                    (((99 : Rat) / 100) * ((r : Rat) * h) + 3 * (((r : Rat) * h) * ((r : Rat) * h)))
                  < ((r : Rat) * h) * ((r : Rat) * h) := by
        have hm := Rat.mul_pos
          (by grind : 0 < (r : Rat) * h - (((99 : Rat) / 100) * ((r : Rat) * h) + 3 * (((r : Rat) * h) * ((r : Rat) * h))))
          (by have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (99 : Rat) / 100) (by grind : 0 ≤ (r : Rat) * h); have := rat_sq_nonneg ((r : Rat) * h); grind : 0 < (r : Rat) * h + (((99 : Rat) / 100) * ((r : Rat) * h) + 3 * (((r : Rat) * h) * ((r : Rat) * h))))
        grind
      grind
  have hden_pos : 0 < (((99 : Rat) / 100) * ((r : Rat) * h)) * (((99 : Rat) / 100) * ((r : Rat) * h)) :=
    Rat.mul_pos (Rat.mul_pos (by grind) hrh_pos) (Rat.mul_pos (by grind) hrh_pos)
  have hmul_le : (((99 : Rat) / 100) * ((r : Rat) * h)) * (((99 : Rat) / 100) * ((r : Rat) * h)) *
                 (Qi.geomSum wr n - Qi.smul (n : Rat) (I_lam6 r)).normSq
               ≤ ((r : Rat) * ((867 : Rat) / 1000000000)) * ((r : Rat) * ((867 : Rat) / 1000000000)) := by
    have h1 := rat_mul_le_mul_of_nonneg_right hden_lb (Qi.normSq_nonneg (Qi.geomSum wr n - Qi.smul (n : Rat) (I_lam6 r)))
    rw [← Qi.normSq_mul] at h1; exact Rat.le_trans h1 hrhs_le
  have hnh : h * (n : Rat) = alpha6_rat := by
    show (alpha6_rat / (n : Rat)) * (n : Rat) = alpha6_rat
    rw [Rat.div_def]; have := Rat.inv_mul_cancel (n : Rat) (by grind); grind
  have hfac_eq : ((99 : Rat) / 100) * ((r : Rat) * h) * (((89 : Rat) / 100000000) * (n : Rat))
               = (r : Rat) * (((99 : Rat) / 100) * alpha6_rat * ((89 : Rat) / 100000000)) := by grind
  have hconst_le : (867 : Rat) / 1000000000 ≤ ((99 : Rat) / 100) * alpha6_rat * ((89 : Rat) / 100000000) := by
    unfold alpha6_rat; grind
  have hstep_sq : ((r : Rat) * ((867 : Rat) / 1000000000)) * ((r : Rat) * ((867 : Rat) / 1000000000))
                ≤ (((99 : Rat) / 100) * ((r : Rat) * h)) * (((99 : Rat) / 100) * ((r : Rat) * h)) *
                  ((((89 : Rat) / 100000000) * (n : Rat)) * (((89 : Rat) / 100000000) * (n : Rat))) := by
    have hr_nn := natCast_nonneg r
    have hle1 := Rat.mul_le_mul_of_nonneg_left hconst_le hr_nn
    have hsq := rat_mul_le_mul hle1 hle1 (Rat.mul_nonneg hr_nn (by grind))
                  (Rat.mul_nonneg hr_nn (Rat.mul_nonneg (Rat.mul_nonneg (by grind) alpha6_nonneg) (by grind)))
    rw [← hfac_eq] at hsq; grind
  exact rat_le_of_mul_le_mul_left hden_pos (Rat.le_trans hmul_le hstep_sq)

theorem geomSum_laplace_approx {n r : Nat} (hn : 10000000 ≤ n) (hr1 : 1 ≤ r) (hrR : r ≤ R_max_nat) :
    let wr := Qi.smul (rhoN n) ((zetaN n).pow r)
    (Qi.geomSum wr n - Qi.smul (n : Rat) (I_lam6 r)).normSq
      ≤ (((89 : Rat) / 100000000) * (n : Rat)) * (((89 : Rat) / 100000000) * (n : Rat)) := by
  intro wr
  let h := alpha6_rat / (n : Rat)
  let lam := (5 : Rat) / 4
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hh_pos : 0 < h := rat_div_pos alpha6_pos hn_pos
  have hrh_le : (r : Rat) * h ≤ (1 : Rat) / 100000 := by
    have hrR_le : (r : Rat) ≤ (72 : Rat) := natCast_le_natCast hrR
    have hnR : (10000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
    have h1 : (r : Rat) * h = ((r : Rat) * alpha6_rat) / (n : Rat) := by
      show (r : Rat) * (alpha6_rat / (n : Rat)) = _; rw [Rat.div_def, Rat.div_def]; grind
    rw [h1, rat_div_le_iff_le_mul hn_pos]
    have h2 : (r : Rat) * alpha6_rat ≤ (100 : Rat) := by
      have := rat_mul_le_mul hrR_le alpha6_le_11_10 alpha6_nonneg (by grind); grind
    have h4 := Rat.mul_le_mul_of_nonneg_left hnR (by grind : (0 : Rat) ≤ (1 : Rat) / 100000)
    grind
  have hh_sm : h ≤ (110 : Rat) / 1000000000 := by
    show alpha6_rat / (n : Rat) ≤ (110 : Rat) / 1000000000
    rw [rat_div_le_iff_le_mul hn_pos]
    have hnR : (10000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
    have h4 := Rat.mul_le_mul_of_nonneg_left hnR (by grind : (0 : Rat) ≤ (110 : Rat) / 1000000000)
    have := alpha6_le_11_10; grind
  have hzn1 : ((zetaN n).pow (n + 1) - w6).normSq ≤ ((264 : Rat) / 1000000000) * ((264 : Rat) / 1000000000) := by
    have hzn := zetaN_pow_n_near_w6 hn
    have h1step := zetaN_sub_one_normSq hn
    have hsplit : (zetaN n).pow (n + 1) - w6 = ((zetaN n).pow n - w6) + (zetaN n - Qi.one) * (zetaN n).pow n := by
      rw [Qi.pow_succ, Qi.sub_mul, Qi.one_mul]
      exact Qi.ext (by rw [Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re]; grind)
                   (by rw [Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im]; grind)
    rw [hsplit]
    have h2 : ((zetaN n - Qi.one) * (zetaN n).pow n).normSq ≤ ((110 : Rat) / 1000000000) * ((110 : Rat) / 1000000000) := by
      rw [Qi.normSq_mul, Qi.normSq_pow_one (zetaN_normSq n) n]
      have hsq := rat_mul_le_mul hh_sm hh_sm (by grind) (by grind); grind
    have hc := Qi.normSq_add_le (by grind) (by grind) hzn h2
    have heq : (154 : Rat) / 1000000000 + (110 : Rat) / 1000000000 = (264 : Rat) / 1000000000 := by grind
    rw [heq] at hc; exact hc
  have hzr_n1 : (((zetaN n).pow r).pow (n + 1) - hexPow r).normSq
              ≤ ((r : Rat) * ((269 : Rat) / 1000000000)) * ((r : Rat) * ((269 : Rat) / 1000000000)) := by
    have hpow_comm : ((zetaN n).pow r).pow (n + 1) = ((zetaN n).pow (n + 1)).pow r := by
      rw [← Qi.pow_mul, ← Qi.pow_mul, Nat.mul_comm]
    rw [hpow_comm]
    have hsplit : ((zetaN n).pow (n + 1)).pow r - hexPow r
                = (((zetaN n).pow (n + 1)).pow r - w6.pow r) + (w6.pow r - hexPow r) :=
      Qi.ext (by rw [Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re]; grind)
             (by rw [Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im]; grind)
    rw [hsplit]
    have h1 := Qi.pow_unit_diff_le (Qi.normSq_pow_one (zetaN_normSq n) (n + 1)) w6_normSq (by grind) hzn1 r
    have h2 := w6_pow_near_hexPow r
    have hc := Qi.normSq_add_le (Rat.mul_nonneg (natCast_nonneg r) (by grind)) (Rat.mul_nonneg (natCast_nonneg r) (by grind)) h1 h2
    have hle : (r : Rat) * ((264 : Rat) / 1000000000) + (r : Rat) * ((5 : Rat) / 1000000000) = (r : Rat) * ((269 : Rat) / 1000000000) := by grind
    rw [hle] at hc; exact hc
  have hwr_n1 : (wr.pow (n + 1) - Qi.smul e_base_rat (hexPow r)).normSq
              ≤ ((r : Rat) * ((207 : Rat) / 1000000000)) * ((r : Rat) * ((207 : Rat) / 1000000000)) := by
    rw [Qi.pow_smul (rhoN n) ((zetaN n).pow r) (n + 1)]
    have hsplit : Qi.smul (ratPow (rhoN n) (n + 1)) (((zetaN n).pow r).pow (n + 1)) - Qi.smul e_base_rat (hexPow r)
                = Qi.smul (ratPow (rhoN n) (n + 1) - e_base_rat) (((zetaN n).pow r).pow (n + 1))
                + Qi.smul e_base_rat (((zetaN n).pow r).pow (n + 1) - hexPow r) := by
      apply Qi.ext <;> unfold Qi.smul <;> simp only [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im] <;> grind
    rw [hsplit]
    have hrho_e := rhoN_pow_n1_near_ebase hn
    have h1 : (Qi.smul (ratPow (rhoN n) (n + 1) - e_base_rat) (((zetaN n).pow r).pow (n + 1))).normSq
            ≤ ((128 : Rat) / 1000000000) * ((128 : Rat) / 1000000000) := by
      rw [Qi.normSq_smul_rat, Qi.normSq_pow_one (Qi.normSq_pow_one (zetaN_normSq n) r) (n + 1)]
      have := rat_sq_le_of_abs_le hrho_e.1 hrho_e.2; grind
    have h2 : (Qi.smul e_base_rat (((zetaN n).pow r).pow (n + 1) - hexPow r)).normSq
            ≤ ((r : Rat) * ((79 : Rat) / 1000000000)) * ((r : Rat) * ((79 : Rat) / 1000000000)) := by
      rw [Qi.normSq_smul_rat]
      have heb_le : e_base_rat ≤ (29 : Rat) / 100 := by unfold e_base_rat e_base_num e_base_den; grind
      have heb_nn : 0 ≤ e_base_rat := by unfold e_base_rat e_base_num e_base_den; grind
      have heb_sq := rat_mul_le_mul heb_le heb_le heb_nn (by grind)
      have hm := rat_mul_le_mul heb_sq hzr_n1 (Qi.normSq_nonneg _) (by grind)
      have h79 : ((29 : Rat) / 100) * ((269 : Rat) / 1000000000) ≤ (79 : Rat) / 1000000000 := by grind
      have hr79 := Rat.mul_le_mul_of_nonneg_left h79 (natCast_nonneg r)
      have hsq79 := rat_mul_le_mul hr79 hr79 (Rat.mul_nonneg (natCast_nonneg r) (by grind)) (Rat.mul_nonneg (natCast_nonneg r) (by grind))
      exact Rat.le_trans (by grind) hsq79
    have hc := Qi.normSq_add_le (by grind) (Rat.mul_nonneg (natCast_nonneg r) (by grind)) h1 h2
    have hle : (128 : Rat) / 1000000000 + (r : Rat) * ((79 : Rat) / 1000000000) ≤ (r : Rat) * ((207 : Rat) / 1000000000) := by
      have hr1R : (1 : Rat) ≤ (r : Rat) := natCast_le_natCast hr1
      have := rat_mul_le_mul_of_nonneg_right hr1R (by grind : (0 : Rat) ≤ (128 : Rat) / 1000000000)
      grind
    exact Rat.le_trans hc (rat_mul_le_mul hle hle (by have := Rat.mul_nonneg (natCast_nonneg r) (by grind : (0 : Rat) ≤ (79 : Rat) / 1000000000); grind) (Rat.mul_nonneg (natCast_nonneg r) (by grind)))
  have h1n_le_rh : (1 : Rat) / (n : Rat) ≤ (r : Rat) * h := by
    show (1 : Rat) / (n : Rat) ≤ (r : Rat) * (alpha6_rat / (n : Rat))
    have hmul := rat_mul_le_mul (natCast_le_natCast hr1) alpha6_ge_one (by grind) (by have := natCast_nonneg r; grind)
    have := rat_mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt (Rat.inv_pos.mpr hn_pos))
    simp only [Rat.div_def] at this ⊢; grind
  have hwr_lin : ((wr - Qi.one) - ⟨-lam / (n : Rat), (r : Rat) * h⟩).normSq
               ≤ (3 * (((r : Rat) * h) * ((r : Rat) * h))) * (3 * (((r : Rat) * h) * ((r : Rat) * h))) := by
    have hsplit : (wr - Qi.one) - ⟨-lam / (n : Rat), (r : Rat) * h⟩
                = (((zetaN n).pow r - Qi.one) - ⟨0, (r : Rat) * h⟩)
                + (⟨(rhoN n - 1) - (-lam / (n : Rat)), 0⟩ + Qi.smul (rhoN n - 1) ((zetaN n).pow r - Qi.one)) := by
      unfold wr Qi.smul Qi.one; apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im] <;> grind
    rw [hsplit]
    have h1' : (((zetaN n).pow r - Qi.one) - ⟨0, (r : Rat) * h⟩).normSq ≤ (((r : Rat) * h) * ((r : Rat) * h)) * (((r : Rat) * h) * ((r : Rat) * h)) := by
      have h1 := zetaN_pow_linear_err hn r; grind
    have h2' : (⟨(rhoN n - 1) - (-lam / (n : Rat)), 0⟩ : Qi).normSq
             ≤ (((4 : Rat) / 5) * (((r : Rat) * h) * ((r : Rat) * h))) * (((4 : Rat) / 5) * (((r : Rat) * h) * ((r : Rat) * h))) := by
      have hsub := rhoN_sub_one (n := n) (by omega)
      have heq : (rhoN n - 1) - (-lam / (n : Rat)) = (25 : Rat) / (4 * (n : Rat) * (8 * (n : Rat) + 5)) := by
        rw [hsub]; unfold lam
        have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
        have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
        have hc8np := Rat.mul_inv_cancel (8 * (n : Rat) + 5) (by grind)
        have hcbig := Rat.mul_inv_cancel (4 * (n : Rat) * (8 * (n : Rat) + 5)) (by grind)
        simp only [Rat.div_def]; grind
      have hpos_d : 0 < 4 * (n : Rat) * (8 * (n : Rat) + 5) := Rat.mul_pos (by grind) (by grind)
      have hle_a : (25 : Rat) / (4 * (n : Rat) * (8 * (n : Rat) + 5)) ≤ ((4 : Rat) / 5) * (((1 : Rat) / (n : Rat)) * ((1 : Rat) / (n : Rat))) := by
        rw [rat_div_le_iff_le_mul hpos_d]
        have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
        have hc5 := Rat.mul_inv_cancel (5 : Rat) (by grind)
        have h1 : (25 : Rat) * 5 ≤ 4 * (32 * ((n : Rat) * (n : Rat)) + 20 * (n : Rat)) * ((n : Rat)⁻¹ * (n : Rat)⁻¹) := by
          have ha : 32 * ((n : Rat) * (n : Rat)) * ((n : Rat)⁻¹ * (n : Rat)⁻¹) = 32 := by grind
          have hb : 0 ≤ 20 * (n : Rat) * ((n : Rat)⁻¹ * (n : Rat)⁻¹) :=
            Rat.mul_nonneg (by grind) (rat_sq_nonneg _)
          grind
        simp only [Rat.div_def]; grind
      have hsq_rh := rat_mul_le_mul h1n_le_rh h1n_le_rh (rat_div_nonneg (by grind) hn_pos) (Rat.mul_nonneg (natCast_nonneg r) (Rat.le_of_lt hh_pos))
      have hle_b := Rat.le_trans hle_a (Rat.mul_le_mul_of_nonneg_left hsq_rh (by grind))
      have hpos_a := rat_div_nonneg (by grind : (0 : Rat) ≤ 25) hpos_d
      unfold Qi.normSq; simp only []; rw [heq]
      have hsq := rat_mul_le_mul hle_b hle_b hpos_a (Rat.mul_nonneg (by grind) (rat_sq_nonneg _))
      grind
    have h3' : (Qi.smul (rhoN n - 1) ((zetaN n).pow r - Qi.one)).normSq
             ≤ (((6 : Rat) / 5) * (((r : Rat) * h) * ((r : Rat) * h))) * (((6 : Rat) / 5) * (((r : Rat) * h) * ((r : Rat) * h))) := by
      rw [Qi.normSq_smul_rat]
      have hzr := Qi.pow_unit_diff_le (zetaN_normSq n) (by unfold Qi.one Qi.normSq; grind) (by grind) (zetaN_sub_one_normSq hn) r
      rw [Qi.one_pow] at hzr
      have hsub := rhoN_sub_one (n := n) (by omega)
      have hle_b : (10 : Rat) / (8 * (n : Rat) + 5) ≤ ((6 : Rat) / 5) * ((r : Rat) * h) := by
        have h1 : (10 : Rat) / (8 * (n : Rat) + 5) ≤ ((5 : Rat) / 4) * ((1 : Rat) / (n : Rat)) := by
          rw [rat_div_le_iff_le_mul (by grind)]
          have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
          have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
          have := Rat.inv_pos.mpr hn_pos
          simp only [Rat.div_def]; grind
        have h2 : ((5 : Rat) / 4) * ((1 : Rat) / (n : Rat)) ≤ ((6 : Rat) / 5) * ((r : Rat) * h) := by
          show ((5 : Rat) / 4) * ((1 : Rat) / (n : Rat)) ≤ ((6 : Rat) / 5) * ((r : Rat) * (alpha6_rat / (n : Rat)))
          have hc1 : (5 : Rat) / 4 ≤ ((6 : Rat) / 5) * alpha6_rat := by unfold alpha6_rat; grind
          have hr1R : (1 : Rat) ≤ (r : Rat) := natCast_le_natCast hr1
          have hm1 := rat_mul_le_mul hc1 hr1R (by grind) (Rat.mul_nonneg (by grind) alpha6_nonneg)
          have hm2 := rat_mul_le_mul_of_nonneg_right hm1 (Rat.le_of_lt (Rat.inv_pos.mpr hn_pos))
          simp only [Rat.div_def] at hm2 ⊢; grind
        exact Rat.le_trans h1 h2
      have hlo : -(((6 : Rat) / 5) * ((r : Rat) * h)) ≤ rhoN n - 1 := by rw [hsub]; rw [Rat.div_def] at hle_b ⊢; grind
      have hhi : rhoN n - 1 ≤ ((6 : Rat) / 5) * ((r : Rat) * h) := by
        have := rhoN_le_one (n := n) (by omega)
        have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (6 : Rat) / 5) (Rat.mul_nonneg (natCast_nonneg r) (by grind : 0 ≤ h))
        grind
      have hm := rat_mul_le_mul (rat_sq_le_of_abs_le hlo hhi) hzr (Qi.normSq_nonneg _) (rat_sq_nonneg _)
      grind
    have hrh2_nn : 0 ≤ ((r : Rat) * h) * ((r : Rat) * h) := rat_sq_nonneg _
    have hc23 := Qi.normSq_add_le (Rat.mul_nonneg (by grind) hrh2_nn) (Rat.mul_nonneg (by grind) hrh2_nn) h2' h3'
    have hc123 := Qi.normSq_add_le hrh2_nn (by grind) h1' hc23
    have hsum3 : ((r : Rat) * h) * ((r : Rat) * h) + (((4 : Rat) / 5) * (((r : Rat) * h) * ((r : Rat) * h)) + ((6 : Rat) / 5) * (((r : Rat) * h) * ((r : Rat) * h)))
               = 3 * (((r : Rat) * h) * ((r : Rat) * h)) := by grind
    rw [hsum3] at hc123; exact hc123
  have hlin_aux : (⟨-lam / (n : Rat), (r : Rat) * h⟩ : Qi) * Qi.smul (n : Rat) (I_lam6 r) = Qi.smul e_base_rat (hexPow r) - Qi.one := by
    rw [smul_div_n_mul_alg (by grind)]; exact mul_I_lam6 r
  have hident := Qi.hident_alg (wr - Qi.one) (Qi.geomSum wr n) (Qi.smul (n : Rat) (I_lam6 r))
    (wr.pow (n + 1)) (Qi.smul e_base_rat (hexPow r)) ⟨-lam / (n : Rat), (r : Rat) * h⟩
    (Qi.geomSum_mul wr n) hlin_aux
  have hterm2 : (((wr - Qi.one) - ⟨-lam / (n : Rat), (r : Rat) * h⟩) * Qi.smul (n : Rat) (I_lam6 r)).normSq
              ≤ ((r : Rat) * ((660 : Rat) / 1000000000)) * ((r : Rat) * ((660 : Rat) / 1000000000)) := by
    rw [Qi.normSq_mul, Qi.normSq_smul]
    have hIn := I_lam6_normSq_le hr1
    have hprod_le := rat_mul_le_mul hwr_lin (Rat.mul_le_mul_of_nonneg_left hIn (rat_sq_nonneg (n : Rat)))
                       (Rat.mul_nonneg (rat_sq_nonneg (n : Rat)) (Qi.normSq_nonneg _)) (rat_sq_nonneg _)
    have hsq_eq := geomSum_sq_cancel3_alg (r := (r : Rat)) (a := alpha6_rat) (n := (n : Rat))
                     (by have := natCast_pos (n := r) (by omega); grind) (by have := alpha6_pos; grind) (by grind)
    rw [hsq_eq] at hprod_le
    have h6h_le : 6 * (r : Rat) * h ≤ (r : Rat) * ((660 : Rat) / 1000000000) := by
      have := Rat.mul_le_mul_of_nonneg_left hh_sm (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 6) (natCast_nonneg r))
      grind
    have h6rh_nn : 0 ≤ 6 * (r : Rat) * h := Rat.mul_nonneg (Rat.mul_nonneg (by grind) (natCast_nonneg r)) (by grind)
    exact Rat.le_trans hprod_le (rat_mul_le_mul h6h_le h6h_le h6rh_nn (Rat.mul_nonneg (natCast_nonneg r) (by grind)))
  have hrhs_le := Qi.normSq_sub_le (Rat.mul_nonneg (natCast_nonneg r) (by grind)) (Rat.mul_nonneg (natCast_nonneg r) (by grind)) hwr_n1 hterm2
  have hrhs_eq : (r : Rat) * ((207 : Rat) / 1000000000) + (r : Rat) * ((660 : Rat) / 1000000000) = (r : Rat) * ((867 : Rat) / 1000000000) := by grind
  rw [hrhs_eq, ← hident] at hrhs_le
  exact geomSum_step67_close hn hr1 hrh_le hwr_lin hrhs_le


/-! ## Section 6: Degree-12 Derivative-SOS Trigonometric Lower Envelope -/

def funcE_deriv_go (z : Qi) : Nat → List Int → List Int → Rat
  | _, [], _ => 0
  | _, _, [] => 0
  | r, a :: as, b :: bs =>
    (r : Rat) * (-(a : Rat) * (z.pow r).im + (b : Rat) * (z.pow r).re) + funcE_deriv_go z (r + 1) as bs

def funcE_deriv (z : Qi) : Rat :=
  funcE_deriv_go z 1 aE_list bE_list / (D_E_int : Rat)

def mkUH : Nat → List Int → List Int → List Int
  | _, [], _ => []
  | _, _, [] => []
  | r, a :: as, b :: bs => (c_lam_int * a - (r : Int) * c_alp_int * b) :: mkUH (r + 1) as bs

def mkVH : Nat → List Int → List Int → List Int
  | _, [], _ => []
  | _, _, [] => []
  | r, a :: as, b :: bs => (c_lam_int * b + (r : Int) * c_alp_int * a) :: mkVH (r + 1) as bs

def uH_list : List Int := mkUH 1 aE_list bE_list
def vH_list : List Int := mkVH 1 aE_list bE_list
def c0_H_int : Int := B_up_int * 500000 + c_lam_int * e0_E_int

theorem cert_env_deriv :
    checkTrigArcGen D_H_int 4 7 (-8) D_pq_env_int c0_H_int P_env_list Q_env_list uH_list vH_list = true := by decide +kernel

theorem funcTrigInt_mkUVH (z : Qi) : ∀ (r : Nat) (as bs : List Int),
    as.length = bs.length →
    funcTrigInt z r (mkUH r as bs) (mkVH r as bs) =
    (c_lam_int : Rat) * funcTrigInt z r as bs - (c_alp_int : Rat) * funcE_deriv_go z r as bs
  | _, [], [], _ => by simp [mkUH, mkVH, funcTrigInt, funcE_deriv_go]; grind
  | r, a :: as, b :: bs, hlen => by
    simp only [List.length_cons] at hlen
    simp only [mkUH, mkVH, funcTrigInt, funcE_deriv_go]
    rw [funcTrigInt_mkUVH z (r + 1) as bs (by omega)]
    have hrc : ((r : Int) : Rat) = (r : Rat) := rfl
    simp only [Rat.intCast_sub, Rat.intCast_add, Rat.intCast_mul, hrc]; grind
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

theorem funcE_deriv_bound {z : Qi} (hz : z.normSq = 1) (hd : 0 ≤ 8 * z.re + 14 * z.im - 8) :
    alpha6_rat * funcE_deriv z - ((5 : Rat) / 4) * funcE z ≤ (B_up_int : Rat) / 1000000 := by
  have hd' : 0 ≤ 2 * ((4 : Int) : Rat) * z.re + 2 * ((7 : Int) : Rat) * z.im + ((-8 : Int) : Rat) := by
    have h4 : ((4 : Int) : Rat) = 4 := rfl
    have h7 : ((7 : Int) : Rat) = 7 := rfl
    have h8 : ((-8 : Int) : Rat) = -8 := rfl
    rw [h4, h7, h8]; grind
  have hsos := trigArcGen_nonneg cert_env_deriv hz hd'
  unfold uH_list vH_list at hsos
  rw [funcTrigInt_mkUVH z 1 aE_list bE_list (by decide)] at hsos
  unfold c0_H_int c_lam_int c_alp_int D_H_int at hsos
  unfold funcE funcE_deriv D_E_int alpha6_rat
  simp only [Rat.intCast_add, Rat.intCast_mul] at hsos
  have hc1 := Rat.mul_inv_cancel (500000000000 : Rat) (by grind)
  have hc2 := Rat.mul_inv_cancel (100000 : Rat) (by grind)
  have hc3 := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
  have hc4 := Rat.mul_inv_cancel (10000000 : Rat) (by grind)
  have hc5 := Rat.mul_inv_cancel (4 : Rat) (by grind)
  simp only [Rat.div_def] at hsos ⊢
  have h500k : ((500000 : Int) : Rat) = 500000 := rfl
  have h625 : ((6250000 : Int) : Rat) = 6250000 := rfl
  have h523 : ((5235987 : Int) : Rat) = 5235987 := rfl
  have hDH : ((500000000000 : Int) : Rat) = 500000000000 := rfl
  have hDE : ((100000 : Int) : Rat) = 100000 := rfl
  rw [h500k, h625, h523, hDH] at hsos
  rw [hDE]
  grind

def sumAbsPair : List Int → List Int → Int
  | a :: as, b :: bs => Int.ofNat a.natAbs + Int.ofNat b.natAbs + sumAbsPair as bs
  | _, _ => 0

def sumAbsPair1 : Nat → List Int → List Int → Int
  | r, a :: as, b :: bs => (r : Int) * (Int.ofNat a.natAbs + Int.ofNat b.natAbs) + sumAbsPair1 (r + 1) as bs
  | _, _, _ => 0

def sumAbsPair2 : Nat → List Int → List Int → Int
  | r, a :: as, b :: bs => (r : Int) * (r : Int) * (Int.ofNat a.natAbs + Int.ofNat b.natAbs) + sumAbsPair2 (r + 1) as bs
  | _, _, _ => 0

theorem funcTrigInt_abs_le {z : Qi} (hz : z.normSq = 1) : ∀ (r : Nat) (as bs : List Int),
    as.length = bs.length →
    -(sumAbsPair as bs : Rat) ≤ funcTrigInt z r as bs ∧ funcTrigInt z r as bs ≤ (sumAbsPair as bs : Rat)
  | _, [], [], _ => by simp [sumAbsPair, funcTrigInt]
  | r, a :: as, b :: bs, hlen => by
    simp only [List.length_cons] at hlen
    have ih := funcTrigInt_abs_le hz (r + 1) as bs (by omega)
    have hb := unit_pow_abs_le hz r
    have ha_hi := int_mul_unit_le a hb.1.1 hb.1.2
    have ha_lo := int_mul_unit_le (-a) hb.1.1 hb.1.2
    have hb_hi := int_mul_unit_le b hb.2.1 hb.2.2
    have hb_lo := int_mul_unit_le (-b) hb.2.1 hb.2.2
    rw [Int.natAbs_neg] at ha_lo hb_lo
    simp only [sumAbsPair, funcTrigInt, Rat.intCast_add, Rat.intCast_neg] at *
    grind
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

theorem funcE_abs_le {z : Qi} (hz : z.normSq = 1) :
    -45 ≤ funcE z ∧ funcE z ≤ 45 := by
  have hb := funcTrigInt_abs_le hz 1 aE_list bE_list (by decide)
  have hnorm : e0_E_int + sumAbsPair aE_list bE_list ≤ 45 * D_E_int ∧
               -45 * D_E_int ≤ e0_E_int - sumAbsPair aE_list bE_list := by decide
  have hR1 := Rat.intCast_le_intCast.mpr hnorm.1
  have hR2 := Rat.intCast_le_intCast.mpr hnorm.2
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg] at hR1 hR2
  have h45 : ((45 : Int) : Rat) = 45 := rfl; rw [h45] at hR1 hR2
  have hDpos : (0 : Rat) < (D_E_int : Rat) := intCast_pos (by decide)
  have hhi := rat_div_le_div_of_pos (by grind : (e0_E_int : Rat) + funcTrigInt z 1 aE_list bE_list ≤ 45 * (D_E_int : Rat)) hDpos
  have hlo := rat_div_le_div_of_pos (by grind : -(45 * (D_E_int : Rat)) ≤ (e0_E_int : Rat) + funcTrigInt z 1 aE_list bE_list) hDpos
  have hcD := Rat.mul_inv_cancel (D_E_int : Rat) (by grind)
  unfold funcE; simp only [Rat.div_def] at hhi hlo ⊢; grind

theorem funcE_deriv_go_abs_le {z : Qi} (hz : z.normSq = 1) : ∀ (r : Nat) (as bs : List Int),
    as.length = bs.length →
    -(sumAbsPair1 r as bs : Rat) ≤ funcE_deriv_go z r as bs ∧ funcE_deriv_go z r as bs ≤ (sumAbsPair1 r as bs : Rat)
  | _, [], [], _ => by simp [sumAbsPair1, funcE_deriv_go]
  | r, a :: as, b :: bs, hlen => by
    simp only [List.length_cons] at hlen
    have ih := funcE_deriv_go_abs_le hz (r + 1) as bs (by omega)
    have hb := unit_pow_abs_le hz r
    have ha_hi := int_mul_unit_le (-a) hb.2.1 hb.2.2
    have ha_lo := int_mul_unit_le a hb.2.1 hb.2.2
    have hb_hi := int_mul_unit_le b hb.1.1 hb.1.2
    have hb_lo := int_mul_unit_le (-b) hb.1.1 hb.1.2
    rw [Int.natAbs_neg] at ha_hi hb_lo
    simp only [Rat.intCast_neg] at ha_hi hb_lo
    have hr_nn : (0 : Rat) ≤ (r : Rat) := natCast_nonneg r
    have hm_hi := Rat.mul_le_mul_of_nonneg_left (by grind : -(a : Rat) * (z.pow r).im + (b : Rat) * (z.pow r).re ≤ ((Int.ofNat a.natAbs : Int) : Rat) + ((Int.ofNat b.natAbs : Int) : Rat)) hr_nn
    have hm_lo := Rat.mul_le_mul_of_nonneg_left (by grind : -(((Int.ofNat a.natAbs : Int) : Rat) + ((Int.ofNat b.natAbs : Int) : Rat)) ≤ -(a : Rat) * (z.pow r).im + (b : Rat) * (z.pow r).re) hr_nn
    have hrc : ((r : Int) : Rat) = (r : Rat) := rfl
    simp only [sumAbsPair1, funcE_deriv_go, Rat.intCast_add, Rat.intCast_mul, hrc] at *
    grind
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

theorem funcE_deriv_abs_le {z : Qi} (hz : z.normSq = 1) :
    -44 ≤ funcE_deriv z ∧ funcE_deriv z ≤ 44 := by
  have hb := funcE_deriv_go_abs_le hz 1 aE_list bE_list (by decide)
  have hnorm : sumAbsPair1 1 aE_list bE_list ≤ 44 * D_E_int := by decide
  have hR := Rat.intCast_le_intCast.mpr hnorm
  rw [Rat.intCast_mul] at hR
  have h44 : ((44 : Int) : Rat) = 44 := rfl; rw [h44] at hR
  have hDpos : (0 : Rat) < (D_E_int : Rat) := intCast_pos (by decide)
  have hhi := rat_div_le_div_of_pos (Rat.le_trans hb.2 hR) hDpos
  have hlo := rat_div_le_div_of_pos (Rat.le_trans (by grind : -(44 * (D_E_int : Rat)) ≤ -(sumAbsPair1 1 aE_list bE_list : Rat)) hb.1) hDpos
  have hcD := Rat.mul_inv_cancel (D_E_int : Rat) (by grind)
  unfold funcE_deriv; simp only [Rat.div_def] at hhi hlo ⊢; grind

theorem int_mul_bounded_le (a : Int) {x B : Rat} (hB : 0 ≤ B) (hx1 : -B ≤ x) (hx2 : x ≤ B) :
    (a : Rat) * x ≤ ((Int.ofNat a.natAbs : Int) : Rat) * B := by
  by_cases h0 : B = 0
  · have hx0 : x = 0 := by grind
    rw [h0, hx0]; grind
  · have hBp : 0 < B := by grind
    have hcB := Rat.mul_inv_cancel B (by grind)
    have hu1 : -1 ≤ x / B := by
      have hm := rat_mul_le_mul_of_nonneg_right hx1 (Rat.le_of_lt (Rat.inv_pos.mpr hBp))
      rw [Rat.div_def]; grind
    have hu2 : x / B ≤ 1 := by
      have hm := rat_mul_le_mul_of_nonneg_right hx2 (Rat.le_of_lt (Rat.inv_pos.mpr hBp))
      rw [Rat.div_def]; grind
    have hm := rat_mul_le_mul_of_nonneg_right (int_mul_unit_le a hu1 hu2) hB
    rw [Rat.div_def] at hm; grind

theorem Qi_re_im_abs_of_normSq {u : Qi} {B : Rat} (hB : 0 ≤ B) (h : u.normSq ≤ B * B) :
    (-B ≤ u.re ∧ u.re ≤ B) ∧ (-B ≤ u.im ∧ u.im ≤ B) := by
  unfold Qi.normSq at h
  have h1 : u.re * u.re ≤ B * B := by have := rat_sq_nonneg u.im; grind
  have h2 : u.im * u.im ≤ B * B := by have := rat_sq_nonneg u.re; grind
  exact ⟨rat_abs_le_of_sq_le hB h1, rat_abs_le_of_sq_le hB h2⟩

theorem funcTrigInt_step2_le {n : Nat} (hn : 10000000 ≤ n) {z : Qi} (hz : z.normSq = 1) :
    let h := alpha6_rat / (n : Rat);
    ∀ (r : Nat) (as bs : List Int),
      as.length = bs.length →
      -((sumAbsPair2 r as bs : Rat) * (h * h)) ≤ (funcTrigInt (zetaN n * z) r as bs - funcTrigInt z r as bs) - h * funcE_deriv_go z r as bs ∧
      (funcTrigInt (zetaN n * z) r as bs - funcTrigInt z r as bs) - h * funcE_deriv_go z r as bs ≤ (sumAbsPair2 r as bs : Rat) * (h * h) := by
  intro h
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hh0 : 0 ≤ h := rat_div_nonneg alpha6_nonneg hn_pos
  intro r as bs hlen
  induction as generalizing r bs with
  | nil =>
    cases bs with
    | nil => simp [sumAbsPair2, funcTrigInt, funcE_deriv_go]; grind
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have ih1 := ih (r + 1) bs (by omega)
      have hpow_mul : ∀ (u v : Qi) (k : Nat), (u * v).pow k = u.pow k * v.pow k := by
        intro u v k; induction k with
        | zero => simp [Qi.pow, Qi.mul_one]
        | succ k ihk =>
          rw [Qi.pow_succ, Qi.pow_succ, Qi.pow_succ, ihk]
          rw [← Qi.mul_assoc, Qi.mul_assoc u v (u.pow k), Qi.mul_comm v (u.pow k), ← Qi.mul_assoc, Qi.mul_assoc]
      let δ := (((zetaN n).pow r - Qi.one) - ⟨0, (r : Rat) * h⟩) * z.pow r
      have hδ_ns : δ.normSq ≤ (((r : Rat) * (r : Rat)) * (h * h)) * (((r : Rat) * (r : Rat)) * (h * h)) := by
        dsimp only [δ]; rw [Qi.normSq_mul, Qi.normSq_pow_one hz r]
        have hl := zetaN_pow_linear_err hn r; grind
      have hB_nn : 0 ≤ ((r : Rat) * (r : Rat)) * (h * h) := Rat.mul_nonneg (rat_sq_nonneg _) (rat_sq_nonneg h)
      have hδ_abs := Qi_re_im_abs_of_normSq hB_nn hδ_ns
      have hterm_eq : ((a : Rat) * (((zetaN n * z).pow r).re) + (b : Rat) * (((zetaN n * z).pow r).im))
                    - ((a : Rat) * (z.pow r).re + (b : Rat) * (z.pow r).im)
                    - h * ((r : Rat) * (-(a : Rat) * (z.pow r).im + (b : Rat) * (z.pow r).re))
                    = (a : Rat) * δ.re + (b : Rat) * δ.im := by
        rw [hpow_mul]
        dsimp only [δ]
        unfold Qi.one
        simp only [Qi.mul_re, Qi.mul_im, Qi.sub_re, Qi.sub_im]
        grind
      have ha_hi := int_mul_bounded_le a hB_nn hδ_abs.1.1 hδ_abs.1.2
      have ha_lo := int_mul_bounded_le (-a) hB_nn hδ_abs.1.1 hδ_abs.1.2
      have hb_hi := int_mul_bounded_le b hB_nn hδ_abs.2.1 hδ_abs.2.2
      have hb_lo := int_mul_bounded_le (-b) hB_nn hδ_abs.2.1 hδ_abs.2.2
      rw [Int.natAbs_neg] at ha_lo hb_lo
      simp only [Rat.intCast_neg] at ha_lo hb_lo
      have hrc : ((r : Int) : Rat) = (r : Rat) := rfl
      simp only [sumAbsPair2, funcTrigInt, funcE_deriv_go, Rat.intCast_add, Rat.intCast_mul, hrc] at *
      grind

theorem funcE_step2_le {n : Nat} (hn : 10000000 ≤ n) {z : Qi} (hz : z.normSq = 1) :
    let h := alpha6_rat / (n : Rat);
    -(75 * (h * h)) ≤ (funcE (zetaN n * z) - funcE z) - h * funcE_deriv z ∧
    (funcE (zetaN n * z) - funcE z) - h * funcE_deriv z ≤ 75 * (h * h) := by
  intro h
  have hb := funcTrigInt_step2_le hn hz 1 aE_list bE_list (by decide)
  have hnorm : sumAbsPair2 1 aE_list bE_list ≤ 75 * D_E_int := by decide
  have hR := Rat.intCast_le_intCast.mpr hnorm
  rw [Rat.intCast_mul] at hR
  have h75 : ((75 : Int) : Rat) = 75 := rfl; rw [h75] at hR
  have hh2_nn : 0 ≤ h * h := rat_sq_nonneg h
  have hm := rat_mul_le_mul_of_nonneg_right hR hh2_nn
  have hDpos : (0 : Rat) < (D_E_int : Rat) := intCast_pos (by decide)
  have hhi := rat_div_le_div_of_pos (Rat.le_trans hb.2 hm) hDpos
  have hlo := rat_div_le_div_of_pos (Rat.le_trans (by grind : -(75 * (D_E_int : Rat) * (h * h)) ≤ -((sumAbsPair2 1 aE_list bE_list : Rat) * (h * h))) hb.1) hDpos
  have hcD := Rat.mul_inv_cancel (D_E_int : Rat) (by grind)
  unfold funcE funcE_deriv; simp only [Rat.div_def] at hhi hlo ⊢; grind

theorem env_one_step {n m : Nat} (hn : 10000000 ≤ n) (hm : m ≤ 2 * n) :
    ratPow (rhoN n) (m + 1) * funcE ((zetaN n).pow (m + 1)) - ratPow (rhoN n) m * funcE ((zetaN n).pow m)
      ≤ ((316 : Rat) / 1000000) / (n : Rat) := by
  let z := (zetaN n).pow m
  let h := alpha6_rat / (n : Rat)
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hnR : (10000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
  have hh_pos : 0 < h := rat_div_pos alpha6_pos hn_pos
  have hh_le : h ≤ ((11 : Rat) / 10) / (n : Rat) := rat_div_le_div_of_pos alpha6_le_11_10 hn_pos
  have hh_sm : h ≤ (11 : Rat) / 100000000 := by
    show alpha6_rat / (n : Rat) ≤ (11 : Rat) / 100000000
    rw [rat_div_le_iff_le_mul hn_pos]
    have := Rat.mul_le_mul_of_nonneg_left hnR (by grind : (0 : Rat) ≤ (11 : Rat) / 100000000)
    have := alpha6_le_11_10; grind
  have hz : z.normSq = 1 := Qi.normSq_pow_one (zetaN_normSq n) m
  have hwgt : 0 ≤ 8 * z.re + 14 * z.im - 8 := zetaN_pow_arc6_weight hn hm
  have hderiv := funcE_deriv_bound hz hwgt
  have hfE := funcE_abs_le hz
  have hfEd := funcE_deriv_abs_le hz
  have hst2 := funcE_step2_le hn hz
  have hpow_succ : (zetaN n).pow (m + 1) = zetaN n * z := Qi.pow_succ (zetaN n) m
  have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
  have ht1 : h * funcE_deriv z - ((5 : Rat) / (4 * (n : Rat))) * funcE z ≤ ((295 : Rat) / 1000000) / (n : Rat) := by
    have heq : h * funcE_deriv z - ((5 : Rat) / (4 * (n : Rat))) * funcE z
             = (alpha6_rat * funcE_deriv z - ((5 : Rat) / 4) * funcE z) / (n : Rat) := by
      dsimp only [h]
      have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
      have hc4n := Rat.mul_inv_cancel (4 * (n : Rat)) (by grind)
      have hinv : (4 * (n : Rat))⁻¹ = (4 : Rat)⁻¹ * (n : Rat)⁻¹ := by grind
      simp only [Rat.div_def]; rw [hinv]; grind
    rw [heq]; unfold B_up_int at hderiv
    have h295 : ((295 : Int) : Rat) = 295 := rfl; rw [h295] at hderiv
    exact rat_div_le_div_of_pos hderiv hn_pos
  have ht2 : (funcE (zetaN n * z) - funcE z) - h * funcE_deriv z ≤ ((10 : Rat) / 1000000) / (n : Rat) := by
    have h1 : 75 * (h * h) ≤ (75 * h) * (((11 : Rat) / 10) / (n : Rat)) := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left hh_le (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 75) (Rat.le_of_lt hh_pos))
      grind
    have h2 : 75 * h ≤ (83 : Rat) / 10000000 := by
      have := Rat.mul_le_mul_of_nonneg_left hh_sm (by grind : (0 : Rat) ≤ 75); grind
    have h3 := rat_mul_le_mul_of_nonneg_right h2 (rat_div_nonneg (by grind : (0 : Rat) ≤ (11 : Rat) / 10) hn_pos)
    have h4 : ((83 : Rat) / 10000000) * (((11 : Rat) / 10) / (n : Rat)) ≤ ((10 : Rat) / 1000000) / (n : Rat) := by
      simp only [Rat.div_def]
      have := rat_mul_le_mul_of_nonneg_right (by grind : ((83 : Rat) * 10000000⁻¹) * (11 * 10⁻¹) ≤ 10 * 1000000⁻¹) (Rat.le_of_lt (Rat.inv_pos.mpr hn_pos))
      grind
    exact Rat.le_trans hst2.2 (Rat.le_trans h1 (Rat.le_trans h3 h4))
  have hdiff_abs : -(45 * h) ≤ funcE (zetaN n * z) - funcE z ∧ funcE (zetaN n * z) - funcE z ≤ 45 * h := by
    have hd1 := Rat.mul_le_mul_of_nonneg_left hfEd.1 (Rat.le_of_lt hh_pos)
    have hd2 := Rat.mul_le_mul_of_nonneg_left hfEd.2 (Rat.le_of_lt hh_pos)
    have h75h : 75 * (h * h) ≤ h := by
      have := rat_mul_le_mul_of_nonneg_right (by have := Rat.mul_le_mul_of_nonneg_left hh_sm (by grind : (0 : Rat) ≤ 75); grind : 75 * h ≤ 1) (Rat.le_of_lt hh_pos)
      grind
    grind
  have hrho_sub := rhoN_sub_one (n := n) (by omega)
  have ht3 : (rhoN n - 1) * (funcE (zetaN n * z) - funcE z) ≤ ((7 : Rat) / 1000000) / (n : Rat) := by
    have hsub_neg : rhoN n - 1 ≤ 0 := by have := rhoN_le_one (n := n) (by omega); grind
    have h1 := Rat.mul_le_mul_of_nonneg_left hdiff_abs.1 (by grind : 0 ≤ -(rhoN n - 1))
    have h2 : -(rhoN n - 1) ≤ ((5 : Rat) / 4) / (n : Rat) := by
      rw [hrho_sub]
      have hpos8 : 0 < 8 * (n : Rat) + 5 := by grind
      have heq : -((-10 : Rat) / (8 * (n : Rat) + 5)) = (10 : Rat) / (8 * (n : Rat) + 5) := by rw [Rat.div_def, Rat.div_def]; grind
      rw [heq, rat_div_le_iff_le_mul hpos8]
      simp only [Rat.div_def]; have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind); grind
    have h3 := rat_mul_le_mul_of_nonneg_right h2 (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 45) (Rat.le_of_lt hh_pos))
    have h4 : (((5 : Rat) / 4) / (n : Rat)) * (45 * h) ≤ ((7 : Rat) / 1000000) / (n : Rat) := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left hh_sm (Rat.mul_nonneg (rat_div_nonneg (by grind : (0 : Rat) ≤ (5 : Rat) / 4) hn_pos) (by grind : (0 : Rat) ≤ 45))
      have hconst : (((5 : Rat) / 4) * (45 * ((11 : Rat) / 100000000))) ≤ (7 : Rat) / 1000000 := by grind
      have hm2 := rat_mul_le_mul_of_nonneg_right hconst (Rat.le_of_lt (Rat.inv_pos.mpr hn_pos))
      simp only [Rat.div_def] at hm1 hm2 ⊢
      grind
    exact Rat.le_trans (by grind : (rhoN n - 1) * (funcE (zetaN n * z) - funcE z) ≤ (-(rhoN n - 1)) * (45 * h)) (Rat.le_trans h3 h4)
  have ht4 : ((rhoN n - 1) + ((5 : Rat) / (4 * (n : Rat)))) * funcE z ≤ ((4 : Rat) / 1000000) / (n : Rat) := by
    have heq : (rhoN n - 1) + ((5 : Rat) / (4 * (n : Rat))) = (25 : Rat) / (4 * (n : Rat) * (8 * (n : Rat) + 5)) := by
      rw [hrho_sub]
      have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
      have hc8 := Rat.mul_inv_cancel (8 * (n : Rat) + 5) (by grind)
      have hcbig := Rat.mul_inv_cancel (4 * (n : Rat) * (8 * (n : Rat) + 5)) (by grind)
      simp only [Rat.div_def]; grind
    rw [heq]
    have hpos_d : 0 < 4 * (n : Rat) * (8 * (n : Rat) + 5) := Rat.mul_pos (by grind) (by grind)
    have hnn_q : 0 ≤ (25 : Rat) / (4 * (n : Rat) * (8 * (n : Rat) + 5)) := rat_div_nonneg (by grind) hpos_d
    have hm1 := Rat.mul_le_mul_of_nonneg_left hfE.2 hnn_q
    have hle_q : ((25 : Rat) / (4 * (n : Rat) * (8 * (n : Rat) + 5))) * 45 ≤ ((4 : Rat) / 1000000) / (n : Rat) := by
      have h1 : (25 : Rat) * 45 / (4 * (n : Rat) * (8 * (n : Rat) + 5)) ≤ ((4 : Rat) / 1000000) / (n : Rat) := by
        rw [rat_div_le_iff_le_mul hpos_d]
        have h1e6 : ((4 : Rat) / 1000000) / (n : Rat) * (4 * (n : Rat) * (8 * (n : Rat) + 5)) = ((4 : Rat) / 1000000) * (32 * (n : Rat) + 20) := by
          simp only [Rat.div_def]; grind
        rw [h1e6]
        have hmul32 := Rat.mul_le_mul_of_nonneg_left (by grind : 32 * (10000000 : Rat) + 20 ≤ 32 * (n : Rat) + 20) (by grind : (0 : Rat) ≤ (4 : Rat) / 1000000)
        grind
      rw [Rat.div_def] at h1 ⊢; grind
    exact Rat.le_trans hm1 hle_q
  have hbr : rhoN n * (funcE (zetaN n * z) - funcE z) + (rhoN n - 1) * funcE z ≤ ((316 : Rat) / 1000000) / (n : Rat) := by
    have hid : rhoN n * (funcE (zetaN n * z) - funcE z) + (rhoN n - 1) * funcE z
             = (h * funcE_deriv z - ((5 : Rat) / (4 * (n : Rat))) * funcE z)
             + ((funcE (zetaN n * z) - funcE z) - h * funcE_deriv z)
             + (rhoN n - 1) * (funcE (zetaN n * z) - funcE z)
             + ((rhoN n - 1) + ((5 : Rat) / (4 * (n : Rat)))) * funcE z := by grind
    rw [hid]; grind
  have hpow_nn : 0 ≤ ratPow (rhoN n) m := ratPow_nonneg (rhoN_nonneg (by omega)) m
  have hpow_le1 : ratPow (rhoN n) m ≤ 1 := ratPow_le_one (rhoN_nonneg (by omega)) (rhoN_le_one (by omega)) m
  have hmul1 := Rat.mul_le_mul_of_nonneg_left hbr hpow_nn
  have hmul2 := rat_mul_le_mul_of_nonneg_right hpow_le1 (rat_div_nonneg (by grind : (0 : Rat) ≤ (316 : Rat) / 1000000) hn_pos)
  rw [ratPow_succ, hpow_succ]
  change (rhoN n * ratPow (rhoN n) m) * funcE (zetaN n * z) - ratPow (rhoN n) m * funcE z ≤ ((316 : Rat) / 1000000) / (n : Rat)
  have halg : (rhoN n * ratPow (rhoN n) m) * funcE (zetaN n * z) - ratPow (rhoN n) m * funcE z
            = ratPow (rhoN n) m * (rhoN n * (funcE (zetaN n * z) - funcE z) + (rhoN n - 1) * funcE z) := by grind
  rw [halg]; grind

theorem env_d_steps {n : Nat} (hn : 10000000 ≤ n) :
    ∀ (m0 d : Nat), m0 + d ≤ 2 * n →
      ratPow (rhoN n) (m0 + d) * funcE ((zetaN n).pow (m0 + d)) - ratPow (rhoN n) m0 * funcE ((zetaN n).pow m0)
        ≤ (d : Rat) * (((316 : Rat) / 1000000) / (n : Rat))
  | _, 0, _ => by have h0 : ((0 : Nat) : Rat) = 0 := rfl; simp [h0]; grind
  | m0, d + 1, hmd => by
    have ih := env_d_steps hn m0 d (by omega)
    have hst := env_one_step hn (m := m0 + d) (by omega)
    have hadd : m0 + (d + 1) = (m0 + d) + 1 := by omega
    rw [hadd, natCast_succ_rat]; grind

theorem Qi_pow_diff_near_unit {z w : Qi} {R ε : Rat}
    (hz : z.normSq = 1) (hw : w.normSq ≤ R * R) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hzw : (z - w).normSq ≤ ε * ε) :
    ∀ r : Nat,
      (z.pow r - w.pow r).normSq ≤ ((r : Rat) * ratPow R r * ε) * ((r : Rat) * ratPow R r * ε)
  | 0 => by
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0, Qi.pow_zero, Qi.pow_zero]
    have hsub : Qi.one - Qi.one = Qi.zero := by unfold Qi.one Qi.zero; apply Qi.ext <;> simp [Qi.sub_re, Qi.sub_im] <;> grind
    rw [hsub]; unfold Qi.normSq Qi.zero; grind
  | r + 1 => by
    have ih := Qi_pow_diff_near_unit hz hw hR hε hzw r
    have hsplit : z.pow (r + 1) - w.pow (r + 1) = z * (z.pow r - w.pow r) + (z - w) * w.pow r := by
      rw [Qi.pow_succ, Qi.pow_succ, Qi.mul_sub, Qi.sub_mul]
      apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im] <;> grind
    rw [hsplit]
    have hRr_pos : 0 ≤ ratPow R r := ratPow_nonneg (by grind) r
    have hRr1_pos : 0 ≤ ratPow R (r + 1) := ratPow_nonneg (by grind) (r + 1)
    have hRr_le : ratPow R r ≤ ratPow R (r + 1) := by
      rw [ratPow_succ]; have := rat_mul_le_mul_of_nonneg_right hR hRr_pos; grind
    have h1 : (z * (z.pow r - w.pow r)).normSq ≤ ((r : Rat) * ratPow R (r + 1) * ε) * ((r : Rat) * ratPow R (r + 1) * ε) := by
      rw [Qi.normSq_mul, hz]
      have hle := rat_mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hRr_le (natCast_nonneg r)) hε
      have hsq := rat_mul_le_mul hle hle (Rat.mul_nonneg (Rat.mul_nonneg (natCast_nonneg r) hRr_pos) hε)
                    (Rat.mul_nonneg (Rat.mul_nonneg (natCast_nonneg r) hRr1_pos) hε)
      grind
    have hw_pow : ∀ k : Nat, (w.pow k).normSq ≤ ratPow R k * ratPow R k := by
      intro k; induction k with
      | zero => simp [Qi.pow, Qi.one, Qi.normSq, ratPow]; grind
      | succ k ihk =>
        rw [Qi.pow_succ, Qi.normSq_mul, ratPow_succ]
        have hRk_nn : 0 ≤ ratPow R k := ratPow_nonneg (by grind) k
        have hm := rat_mul_le_mul hw ihk (Qi.normSq_nonneg _) (Rat.mul_nonneg (by grind) (by grind))
        grind
    have h2 : ((z - w) * w.pow r).normSq ≤ (ratPow R (r + 1) * ε) * (ratPow R (r + 1) * ε) := by
      rw [Qi.normSq_mul]
      have hm := rat_mul_le_mul hzw (hw_pow r) (Qi.normSq_nonneg _) (rat_sq_nonneg ε)
      have hle := rat_mul_le_mul_of_nonneg_right hRr_le hε
      have hsq := rat_mul_le_mul hle hle (Rat.mul_nonneg hRr_pos hε) (Rat.mul_nonneg hRr1_pos hε)
      grind
    have hc := Qi.normSq_add_le
      (Rat.mul_nonneg (Rat.mul_nonneg (natCast_nonneg r) hRr1_pos) hε)
      (Rat.mul_nonneg hRr1_pos hε) h1 h2
    rw [natCast_succ_rat]
    have heq : (r : Rat) * ratPow R (r + 1) * ε + ratPow R (r + 1) * ε = ((r : Rat) + 1) * ratPow R (r + 1) * ε := by grind
    rw [heq] at hc; exact hc

theorem ratPow_mono_exp {R : Rat} (hR : 1 ≤ R) : ∀ {a b : Nat}, a ≤ b → ratPow R a ≤ ratPow R b := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact rat_le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · have h1 := ih h
      rw [ratPow_succ]
      have hRb : 0 ≤ ratPow R b := ratPow_nonneg (by grind) b
      have h2 := rat_mul_le_mul_of_nonneg_right hR hRb
      grind
    · have ha : a = b + 1 := by omega
      rw [ha]; exact rat_le_refl _

theorem ratPow_1001_12_le : ratPow ((1001 : Rat) / 1000) 12 ≤ (102 : Rat) / 100 := by
  have heq : ∀ k : Nat, ratPow ((1001 : Rat) / 1000) k = ((Int.ofNat (1001 ^ k) : Int) : Rat) / ((Int.ofNat (1000 ^ k) : Int) : Rat) := by
    intro k; induction k with
    | zero => simp [ratPow]; grind
    | succ k ih =>
      rw [ratPow_succ, ih, Nat.pow_succ, Nat.pow_succ]
      have h1 : ((Int.ofNat (1001 ^ k * 1001) : Int) : Rat) = ((Int.ofNat (1001 ^ k) : Int) : Rat) * 1001 := by
        have : Int.ofNat (1001 ^ k * 1001) = Int.ofNat (1001 ^ k) * 1001 := rfl
        rw [this, Rat.intCast_mul]; rfl
      have h2 : ((Int.ofNat (1000 ^ k * 1000) : Int) : Rat) = ((Int.ofNat (1000 ^ k) : Int) : Rat) * 1000 := by
        have : Int.ofNat (1000 ^ k * 1000) = Int.ofNat (1000 ^ k) * 1000 := rfl
        rw [this, Rat.intCast_mul]; rfl
      have hpos : (0 : Rat) < ((Int.ofNat (1000 ^ k) : Int) : Rat) := intCast_pos (by exact Int.ofNat_lt.mpr (Nat.pow_pos (by decide)))
      have hmul : (1001 : Rat) / 1000 * (((Int.ofNat (1001 ^ k) : Int) : Rat) / ((Int.ofNat (1000 ^ k) : Int) : Rat))
                = (((Int.ofNat (1001 ^ k) : Int) : Rat) * 1001) / (((Int.ofNat (1000 ^ k) : Int) : Rat) * 1000) := by
        rw [← rat_mul_div_mul (by grind) (by grind), Rat.mul_comm (1001 : Rat), Rat.mul_comm (1000 : Rat)]
      rw [h1, h2, hmul]
  rw [heq 12]
  exact rat_frac_le (by decide) (by decide) (by decide)

theorem funcTrigInt_lip_go {z w : Qi} {ε : Rat} (hz : z.normSq = 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ (1 : Rat) / 1000) (hzw : (z - w).normSq ≤ ε * ε) :
    ∀ (r : Nat) (as bs : List Int),
      as.length = bs.length → r + as.length ≤ 13 →
      -(((102 : Rat) / 100) * (sumAbsPair1 r as bs : Rat) * ε) ≤ funcTrigInt z r as bs - funcTrigInt w r as bs ∧
      funcTrigInt z r as bs - funcTrigInt w r as bs ≤ ((102 : Rat) / 100) * (sumAbsPair1 r as bs : Rat) * ε := by
  have hw_ns : w.normSq ≤ ((1001 : Rat) / 1000) * ((1001 : Rat) / 1000) := by
    have hw_eq : w = z - (z - w) := Qi.ext (by rw [Qi.sub_re, Qi.sub_re]; grind) (by rw [Qi.sub_im, Qi.sub_im]; grind)
    have h1 := Qi.normSq_sub_le (A := (1 : Rat)) (B := ε) (by grind) hε0 (by rw [hz]; grind) hzw
    rw [← hw_eq] at h1
    have hle : 1 + ε ≤ (1001 : Rat) / 1000 := by grind
    exact Rat.le_trans h1 (rat_mul_le_mul hle hle (by grind) (by grind))
  intro r as bs hlen hr13
  induction as generalizing r bs with
  | nil =>
    cases bs with
    | nil => simp [sumAbsPair1, funcTrigInt]; grind
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen hr13
      have ih1 := ih (r + 1) bs (by omega) (by omega)
      have hr12 : r ≤ 12 := by omega
      have hpow_d := Qi_pow_diff_near_unit hz hw_ns (by grind) hε0 hzw r
      have hRr_le : ratPow ((1001 : Rat) / 1000) r ≤ (102 : Rat) / 100 :=
        Rat.le_trans (ratPow_mono_exp (by grind) hr12) ratPow_1001_12_le
      have hRr_nn : 0 ≤ ratPow ((1001 : Rat) / 1000) r := ratPow_nonneg (by grind) r
      let B := (r : Rat) * ((102 : Rat) / 100) * ε
      have hB_nn : 0 ≤ B := Rat.mul_nonneg (Rat.mul_nonneg (natCast_nonneg r) (by grind)) hε0
      have hle_B : (r : Rat) * ratPow ((1001 : Rat) / 1000) r * ε ≤ B :=
        rat_mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hRr_le (natCast_nonneg r)) hε0
      have hns_B : (z.pow r - w.pow r).normSq ≤ B * B :=
        Rat.le_trans hpow_d (rat_mul_le_mul hle_B hle_B (Rat.mul_nonneg (Rat.mul_nonneg (natCast_nonneg r) hRr_nn) hε0) hB_nn)
      have habs_zw := Qi_re_im_abs_of_normSq hB_nn hns_B
      have hre_b := habs_zw.1
      have him_b := habs_zw.2
      rw [Qi.sub_re] at hre_b; rw [Qi.sub_im] at him_b
      have ha_hi := int_mul_bounded_le a hB_nn hre_b.1 hre_b.2
      have ha_lo := int_mul_bounded_le (-a) hB_nn hre_b.1 hre_b.2
      have hb_hi := int_mul_bounded_le b hB_nn him_b.1 him_b.2
      have hb_lo := int_mul_bounded_le (-b) hB_nn him_b.1 him_b.2
      rw [Int.natAbs_neg] at ha_lo hb_lo
      simp only [Rat.intCast_neg] at ha_lo hb_lo
      have hrc : ((r : Int) : Rat) = (r : Rat) := rfl
      dsimp only [B] at ha_hi ha_lo hb_hi hb_lo
      simp only [sumAbsPair1, funcTrigInt, Rat.intCast_add, Rat.intCast_mul, hrc] at *
      grind

theorem funcE_lip {z w : Qi} {ε : Rat} (hz : z.normSq = 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ (1 : Rat) / 1000) (hzw : (z - w).normSq ≤ ε * ε) :
    -(44 * ε) ≤ funcE z - funcE w ∧ funcE z - funcE w ≤ 44 * ε := by
  have hb := funcTrigInt_lip_go hz hε0 hε1 hzw 1 aE_list bE_list (by decide) (by decide)
  have hnorm : 102 * sumAbsPair1 1 aE_list bE_list ≤ 44 * 100 * D_E_int := by decide
  have hR := Rat.intCast_le_intCast.mpr hnorm
  simp only [Rat.intCast_mul] at hR
  have h102 : ((102 : Int) : Rat) = 102 := rfl
  have h44 : ((44 : Int) : Rat) = 44 := rfl
  have h100 : ((100 : Int) : Rat) = 100 := rfl
  rw [h102, h44, h100] at hR
  have hle1 : ((102 : Rat) / 100) * (sumAbsPair1 1 aE_list bE_list : Rat) ≤ 44 * (D_E_int : Rat) := by
    rw [Rat.div_def]; have := Rat.mul_inv_cancel (100 : Rat) (by grind); grind
  have hm := rat_mul_le_mul_of_nonneg_right hle1 hε0
  have hDpos : (0 : Rat) < (D_E_int : Rat) := intCast_pos (by decide)
  have hhi := rat_div_le_div_of_pos (Rat.le_trans hb.2 hm) hDpos
  have hlo := rat_div_le_div_of_pos (Rat.le_trans (by grind : -(44 * (D_E_int : Rat) * ε) ≤ -(((102 : Rat) / 100) * (sumAbsPair1 1 aE_list bE_list : Rat) * ε)) hb.1) hDpos
  have hcD := Rat.mul_inv_cancel (D_E_int : Rat) (by grind)
  unfold funcE; simp only [Rat.div_def] at hhi hlo ⊢; grind

def withStrictBox (b : Int × Int) (k : Int × Int → α) : α :=
  match b.1, b.2 with
  | .ofNat a, .ofNat c => if a == a && c == c then k (.ofNat a, .ofNat c) else k b
  | .ofNat a, .negSucc c => if a == a && c == c then k (.ofNat a, .negSucc c) else k b
  | .negSucc a, .ofNat c => if a == a && c == c then k (.negSucc a, .ofNat c) else k b
  | .negSucc a, .negSucc c => if a == a && c == c then k (.negSucc a, .negSucc c) else k b

theorem withStrictBox_eq (b : Int × Int) (k : Int × Int → α) : withStrictBox b k = k b := by
  rcases b with ⟨x, y⟩; cases x <;> cases y <;> simp [withStrictBox]

def withStrictQiBox (b : (Int × Int) × (Int × Int)) (k : (Int × Int) × (Int × Int) → α) : α :=
  withStrictBox b.1 fun b1 => withStrictBox b.2 fun b2 => k (b1, b2)

theorem withStrictQiBox_eq (b : (Int × Int) × (Int × Int)) (k : (Int × Int) × (Int × Int) → α) :
    withStrictQiBox b k = k b := by
  rcases b with ⟨b1, b2⟩; simp [withStrictQiBox, withStrictBox_eq]

def boxFuncEGo (zBox zPow : (Int × Int) × (Int × Int)) (acc : Int × Int) : List Int → List Int → Int × Int
  | a :: as, b :: bs =>
    withStrictQiBox zPow fun zPow' =>
    withStrictBox (boxAdd acc (boxAdd (boxScaleE a zPow'.1) (boxScaleE b zPow'.2))) fun acc2 =>
      match as with
      | [] => acc2
      | _ => boxFuncEGo zBox (boxQiMul zBox zPow') acc2 as bs
  | _, _ => acc

def boxFuncE (zBox : (Int × Int) × (Int × Int)) : Int × Int :=
  withStrictQiBox zBox fun zBox' =>
    withStrictBox (scalePolyBox D_E_int (e0_E_int, e0_E_int)) fun acc0 =>
      boxFuncEGo zBox' zBox' acc0 aE_list bE_list

theorem boxFuncEGo_sound {zBox : (Int × Int) × (Int × Int)} {z : Qi} (hz : inQiBox zBox z) :
    ∀ (r : Nat) (zPow : (Int × Int) × (Int × Int)) (acc : Int × Int) (vAcc : Rat) (as bs : List Int),
      as.length = bs.length →
      inQiBox zPow (z.pow r) →
      inBox acc vAcc →
      inBox (boxFuncEGo zBox zPow acc as bs) (vAcc + funcTrigInt z r as bs / (D_E_int : Rat)) := by
  intro r zPow acc vAcc as bs hlen hzP hAcc
  induction as generalizing r zPow acc vAcc bs with
  | nil =>
    cases bs with
    | nil =>
      simp only [boxFuncEGo, funcTrigInt]
      have h0 : vAcc + 0 / (D_E_int : Rat) = vAcc := by rw [Rat.div_def]; grind
      rw [h0]; exact hAcc
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have hAcc2 : inBox (boxAdd acc (boxAdd (boxScaleE a zPow.1) (boxScaleE b zPow.2)))
                     (vAcc + (((a : Rat) / (D_E_int : Rat)) * (z.pow r).re + ((b : Rat) / (D_E_int : Rat)) * (z.pow r).im)) :=
        boxAdd_sound hAcc (boxAdd_sound (boxScaleE_sound a hzP.1) (boxScaleE_sound b hzP.2))
      cases as with
      | nil =>
        cases bs with
        | nil =>
          simp only [boxFuncEGo, withStrictQiBox_eq, withStrictBox_eq, funcTrigInt]
          have heq : vAcc + (((a : Rat) / (D_E_int : Rat)) * (z.pow r).re + ((b : Rat) / (D_E_int : Rat)) * (z.pow r).im)
                   = vAcc + ((a : Rat) * (z.pow r).re + (b : Rat) * (z.pow r).im + 0) / (D_E_int : Rat) := by
            simp only [Rat.div_def]; grind
          rw [← heq]; exact hAcc2
        | cons _ _ => simp at hlen
      | cons a2 as2 =>
        have hzP2 : inQiBox (boxQiMul zBox zPow) (z.pow (r + 1)) := by
          rw [Qi.pow_succ]; exact boxQiMul_sound hz hzP
        have ih1 := ih (r + 1) (boxQiMul zBox zPow) (boxAdd acc (boxAdd (boxScaleE a zPow.1) (boxScaleE b zPow.2)))
                      (vAcc + (((a : Rat) / (D_E_int : Rat)) * (z.pow r).re + ((b : Rat) / (D_E_int : Rat)) * (z.pow r).im)) bs (by omega) hzP2 hAcc2
        simp only [boxFuncEGo, withStrictQiBox_eq, withStrictBox_eq, funcTrigInt]
        have heq : (vAcc + (((a : Rat) / (D_E_int : Rat)) * (z.pow r).re + ((b : Rat) / (D_E_int : Rat)) * (z.pow r).im)) +
                   funcTrigInt z (r + 1) (a2 :: as2) bs / (D_E_int : Rat)
                 = vAcc + ((a : Rat) * (z.pow r).re + (b : Rat) * (z.pow r).im + funcTrigInt z (r + 1) (a2 :: as2) bs) / (D_E_int : Rat) := by
          simp only [Rat.div_def]; grind
        rw [← heq]; exact ih1

theorem boxFuncE_sound {zBox : (Int × Int) × (Int × Int)} {z : Qi} (hz : inQiBox zBox z) :
    inBox (boxFuncE zBox) (funcE z) := by
  unfold boxFuncE funcE
  simp only [withStrictQiBox_eq, withStrictBox_eq]
  have hz1 : z.pow 1 = z := by rw [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
  exact boxFuncEGo_sound hz 1 zBox (scalePolyBox D_E_int (e0_E_int, e0_E_int))
    ((e0_E_int : Rat) / (D_E_int : Rat)) aE_list bE_list (by decide)
    (by rw [hz1]; exact hz) (scalePolyBox_sound (by decide) (rat_le_refl _) (rat_le_refl _))

def w6Box : (Int × Int) × (Int × Int) :=
  (scalePolyBox d6_int (c6_int, c6_int), scalePolyBox d6_int (s6_int, s6_int))

def ebaseBox : Int × Int :=
  scalePolyBox e_base_den (e_base_num, e_base_num)

def checkEnvAnchorIdx (j : Nat) : Bool :=
  withStrictBox (scalePolyBox D_tay_int (pEvalBox ((j : Int) * 10471974) (32 * 10000000) polyC_int)) fun cB =>
  withStrictBox (scalePolyBox D_tay_int (pEvalBox ((j : Int) * 10471974) (32 * 10000000) polyS_int)) fun sB =>
  withStrictBox (scalePolyBox D_etay_int (pEvalBox ((j : Int) * 5) (32 * 4) polyE_int)) fun eB =>
  withStrictQiBox w6Box fun w6B =>
  withStrictBox ebaseBox fun ebB =>
  withStrictQiBox (boxQiMul w6B (cB, sB)) fun wzB =>
  withStrictBox (boxFuncE (cB, sB)) fun fe1 =>
  withStrictBox (boxFuncE wzB) fun fe2 =>
  withStrictBox (boxMul ebB eB) fun ebE =>
  let g1 := boxMul eB fe1
  let g2 := boxMul ebE fe2
  decide ((0 : Int) ≤ eB.1) && decide (eB.2 ≤ D_box_int) &&
  decide ((0 : Int) ≤ ebE.1) && decide (ebE.2 ≤ 29000000) &&
  decide (g1.2 ≤ 99994543) && decide (g2.2 ≤ 99995489)

def checkEnvGridGo : Nat → Bool
  | 0 => true
  | k + 1 => checkEnvAnchorIdx k && checkEnvGridGo k

theorem cert_env_grid : checkEnvGridGo 32 = true := by decide +kernel

theorem checkEnvGridGo_mem : ∀ (k j : Nat), j < k → checkEnvGridGo k = true → checkEnvAnchorIdx j = true
  | 0, _, hj, _ => by omega
  | k + 1, j, hj, hchk => by
    unfold checkEnvGridGo at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hjk : j = k
    · rw [hjk]; exact hchk.1
    · exact checkEnvGridGo_mem k j (by omega) hchk.2

theorem anchor_grid_bounds {j : Nat} (hj : j < 32) :
    let θa := ((j : Rat) * alpha6_rat) / 32
    let xa := ((j : Rat) * 5) / 128
    (0 ≤ E_tay xa ∧ E_tay xa ≤ 1) ∧
    (0 ≤ e_base_rat * E_tay xa ∧ e_base_rat * E_tay xa ≤ (29 : Rat) / 100) ∧
    E_tay xa * funcE (tayQi θa) ≤ (99994543 : Rat) / 100000000 ∧
    (e_base_rat * E_tay xa) * funcE (w6 * tayQi θa) ≤ (99995489 : Rat) / 100000000 := by
  intro θa xa
  have hchk := checkEnvGridGo_mem 32 j hj cert_env_grid
  unfold checkEnvAnchorIdx at hchk
  simp only [withStrictBox_eq, withStrictQiBox_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨he1, he2⟩, heb1⟩, heb2⟩, hg1⟩, hg2⟩
  have hθ_eq : (((j : Int) * 10471974 : Int) : Rat) / ((32 * 10000000 : Int) : Rat) = θa := by
    dsimp only [θa]; unfold alpha6_rat
    have hjc : ((j : Int) : Rat) = (j : Rat) := rfl
    simp only [Rat.intCast_mul, hjc]
    have hc32 := Rat.mul_inv_cancel (32 : Rat) (by grind)
    have hc1e7 := Rat.mul_inv_cancel (10000000 : Rat) (by grind)
    have hcp := Rat.mul_inv_cancel (32 * (10000000 : Rat)) (by grind)
    have h1 : ((10471974 : Int) : Rat) = 10471974 := rfl
    have h2 : ((32 : Int) : Rat) = 32 := rfl
    have h3 : ((10000000 : Int) : Rat) = 10000000 := rfl
    rw [h1, h2, h3]; simp only [Rat.div_def]; grind
  have hx_eq : (((j : Int) * 5 : Int) : Rat) / ((32 * 4 : Int) : Rat) = xa := by
    dsimp only [xa]
    have hjc : ((j : Int) : Rat) = (j : Rat) := rfl
    simp only [Rat.intCast_mul, hjc]
    have h1 : ((5 : Int) : Rat) = 5 := rfl
    have h2 : ((32 : Int) : Rat) = 32 := rfl
    have h3 : ((4 : Int) : Rat) = 4 := rfl
    rw [h1, h2, h3]; simp only [Rat.div_def]; grind
  have hjn_nn : (0 : Int) ≤ (j : Int) * 10471974 := Int.mul_nonneg (Int.natCast_nonneg j) (by decide)
  have hj5_nn : (0 : Int) ≤ (j : Int) * 5 := Int.mul_nonneg (Int.natCast_nonneg j) (by decide)
  have hcP := pEvalBox_sound ((j : Int) * 10471974) (32 * 10000000) hjn_nn (by decide) polyC_int
  have hsP := pEvalBox_sound ((j : Int) * 10471974) (32 * 10000000) hjn_nn (by decide) polyS_int
  have heP := pEvalBox_sound ((j : Int) * 5) (32 * 4) hj5_nn (by decide) polyE_int
  rw [hθ_eq] at hcP hsP; rw [hx_eq] at heP
  let cB := scalePolyBox D_tay_int (pEvalBox ((j : Int) * 10471974) (32 * 10000000) polyC_int)
  let sB := scalePolyBox D_tay_int (pEvalBox ((j : Int) * 10471974) (32 * 10000000) polyS_int)
  let eB := scalePolyBox D_etay_int (pEvalBox ((j : Int) * 5) (32 * 4) polyE_int)
  have hcB : inBox cB (C_tay θa) := scalePolyBox_sound (by decide) hcP.1 hcP.2
  have hsB : inBox sB (S_tay θa) := scalePolyBox_sound (by decide) hsP.1 hsP.2
  have heB : inBox eB (E_tay xa) := scalePolyBox_sound (by decide) heP.1 heP.2
  have hw6B : inQiBox w6Box w6 :=
    ⟨scalePolyBox_sound (by decide) (rat_le_refl _) (rat_le_refl _),
     scalePolyBox_sound (by decide) (rat_le_refl _) (rat_le_refl _)⟩
  have hebB : inBox ebaseBox e_base_rat :=
    scalePolyBox_sound (by decide) (rat_le_refl _) (rat_le_refl _)
  have htayB : inQiBox (cB, sB) (tayQi θa) := ⟨hcB, hsB⟩
  have hwzB : inQiBox (boxQiMul w6Box (cB, sB)) (w6 * tayQi θa) := boxQiMul_sound hw6B htayB
  have hfe1 : inBox (boxFuncE (cB, sB)) (funcE (tayQi θa)) := boxFuncE_sound htayB
  have hfe2 : inBox (boxFuncE (boxQiMul w6Box (cB, sB))) (funcE (w6 * tayQi θa)) := boxFuncE_sound hwzB
  have hebE : inBox (boxMul ebaseBox eB) (e_base_rat * E_tay xa) := boxMul_sound hebB heB
  have hg1B : inBox (boxMul eB (boxFuncE (cB, sB))) (E_tay xa * funcE (tayQi θa)) := boxMul_sound heB hfe1
  have hg2B : inBox (boxMul (boxMul ebaseBox eB) (boxFuncE (boxQiMul w6Box (cB, sB)))) ((e_base_rat * E_tay xa) * funcE (w6 * tayQi θa)) :=
    boxMul_sound hebE hfe2
  unfold inBox D_box_int at heB hebE hg1B hg2B
  have hDBpos : (0 : Rat) < ((100000000 : Int) : Rat) := intCast_pos (by decide)
  have h100m : ((100000000 : Int) : Rat) = 100000000 := rfl
  have he1R := rat_div_le_div_of_pos (Rat.intCast_le_intCast.mpr he1) hDBpos
  have he2R := rat_div_le_div_of_pos (Rat.intCast_le_intCast.mpr he2) hDBpos
  have heb1R := rat_div_le_div_of_pos (Rat.intCast_le_intCast.mpr heb1) hDBpos
  have heb2R := rat_div_le_div_of_pos (Rat.intCast_le_intCast.mpr heb2) hDBpos
  have hg1R := rat_div_le_div_of_pos (Rat.intCast_le_intCast.mpr hg1) hDBpos
  have hg2R := rat_div_le_div_of_pos (Rat.intCast_le_intCast.mpr hg2) hDBpos
  unfold D_box_int at he2R
  rw [h100m] at heB hebE hg1B hg2B he1R he2R heb1R heb2R hg1R hg2R
  have h0c : ((0 : Int) : Rat) = 0 := rfl
  have h29c : ((29000000 : Int) : Rat) = 29000000 := rfl
  have hg1c : ((99994543 : Int) : Rat) = 99994543 := rfl
  have hg2c : ((99995489 : Int) : Rat) = 99995489 := rfl
  rw [h0c] at he1R heb1R; rw [h29c] at heb2R; rw [hg1c] at hg1R; rw [hg2c] at hg2R
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, by grind, by grind⟩

def pDiffCols (p : List Int) : List (List Int) := pSub2 (pShift p) [p]

def checkPolyLip (p : List Int) (tNum tDen D_scale L_int : Int) : Bool :=
  match pDiffCols p with
  | [] => true
  | col0 :: rest =>
    let (v, d) := pEval2BoundInt tNum tDen 1 100 rest
    decide (pTrim col0 = []) && decide (v ≤ L_int * D_scale * d)

theorem cert_C_lip : checkPolyLip polyC_int 11 10 D_tay_int 2 = true := by decide +kernel
theorem cert_S_lip : checkPolyLip polyS_int 11 10 D_tay_int 2 = true := by decide +kernel
theorem cert_E_lip : checkPolyLip polyE_int 5 4 D_etay_int 4 = true := by decide +kernel

theorem poly_lip_bound {p : List Int} {tNum tDen D_scale L_int : Int}
    (htNum : (0 : Int) ≤ tNum) (htDen : (0 : Int) < tDen)
    (hD : (0 : Int) < D_scale) (hL : (0 : Int) ≤ L_int)
    (hchk : checkPolyLip p tNum tDen D_scale L_int = true)
    {t δ : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ (tNum : Rat) / (tDen : Rat))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ (1 : Rat) / 100) :
    -((L_int : Rat) * δ) ≤ pEval p (t + δ) / (D_scale : Rat) - pEval p t / (D_scale : Rat) ∧
    pEval p (t + δ) / (D_scale : Rat) - pEval p t / (D_scale : Rat) ≤ (L_int : Rat) * δ := by
  have hid : pEval2 (pDiffCols p) t δ = pEval p (t + δ) - pEval p t := by
    unfold pDiffCols; rw [pEval2_sub, ← pEval2_shift]; simp [pEval2]; grind
  have hDpos : (0 : Rat) < (D_scale : Rat) := intCast_pos hD
  have hLD_nn : 0 ≤ (L_int : Rat) * (D_scale : Rat) * δ :=
    Rat.mul_nonneg (Rat.mul_nonneg (intCast_nonneg hL) (intCast_pos hD |> Rat.le_of_lt)) hδ0
  have hcol_b : -((L_int : Rat) * (D_scale : Rat) * δ) ≤ pEval2 (pDiffCols p) t δ ∧
                pEval2 (pDiffCols p) t δ ≤ (L_int : Rat) * (D_scale : Rat) * δ := by
    unfold checkPolyLip at hchk
    cases hce : pDiffCols p with
    | nil => simp [pEval2]; grind
    | cons col0 rest =>
      rw [hce] at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [pEval2]
      have hc0 : pEval col0 t = 0 := by rw [← pEval_trim, hchk.1]; rfl
      rw [hc0]
      have h100 : ((1 : Int) : Rat) / ((100 : Int) : Rat) = (1 : Rat) / 100 := rfl
      have hbd := pEval2BoundInt_sound htNum htDen (by decide : (0 : Int) ≤ 1) (by decide : (0 : Int) < 100) ht0 ht1 hδ0 (by rw [h100]; exact hδ1) rest
      let v := (pEval2BoundInt tNum tDen 1 100 rest).1
      let d := (pEval2BoundInt tNum tDen 1 100 rest).2
      have hcmp : (v : Rat) / (d : Rat) ≤ (L_int : Rat) * (D_scale : Rat) := by
        rw [rat_div_le_iff_le_mul (intCast_pos hbd.1)]
        have hR := Rat.intCast_le_intCast.mpr hchk.2
        simp only [Rat.intCast_mul] at hR; exact hR
      have hhi := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hbd.2.2 hcmp) hδ0
      have hlo := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (by grind : -((L_int : Rat) * (D_scale : Rat)) ≤ -((v : Rat) / (d : Rat))) hbd.2.1) hδ0
      grind
  rw [hid] at hcol_b
  have hhi := rat_div_le_div_of_pos hcol_b.2 hDpos
  have hlo := rat_div_le_div_of_pos hcol_b.1 hDpos
  have hcD := Rat.mul_inv_cancel (D_scale : Rat) (by grind)
  simp only [Rat.div_def] at hhi hlo ⊢; grind

theorem rat_abs_mul_le {x y A B : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx1 : -A ≤ x) (hx2 : x ≤ A) (hy1 : -B ≤ y) (hy2 : y ≤ B) :
    -(A * B) ≤ x * y ∧ x * y ≤ A * B := by
  have hsq := rat_mul_le_mul (rat_sq_le_of_abs_le hx1 hx2) (rat_sq_le_of_abs_le hy1 hy2) (rat_sq_nonneg y) (Rat.mul_nonneg hA hA)
  exact rat_abs_le_of_sq_le (Rat.mul_nonneg hA hB) (by grind)

theorem anchor_index_props {n k : Nat} (hn : 1 ≤ n) (hk : k ≤ n) :
    let j := min ((32 * k) / n) 31
    let q := (j * n) / 32
    j < 32 ∧ q ≤ k ∧ 32 * q ≤ j * n ∧ j * n ≤ 32 * (q + 1) ∧ 32 * (k - q) ≤ n + 31 := by
  intro j q
  have hj31 : j ≤ 31 := Nat.min_le_right _ _
  have hj_div : j ≤ (32 * k) / n := Nat.min_le_left _ _
  have hjn_le : j * n ≤ 32 * k := Nat.le_trans (Nat.mul_le_mul_right n hj_div) (Nat.div_mul_le_self (32 * k) n)
  have hq_le : q ≤ k := by
    have : (j * n) / 32 ≤ (32 * k) / 32 := Nat.div_le_div_right hjn_le
    have hk32 : (32 * k) / 32 = k := Nat.mul_div_right k (by decide)
    omega
  have h32q : 32 * q ≤ j * n := Nat.mul_div_le (j * n) 32
  have hjn_mod : 32 * q + (j * n) % 32 = j * n := Nat.div_add_mod (j * n) 32
  have hmod_lt : (j * n) % 32 < 32 := Nat.mod_lt (j * n) (by decide)
  have h32k_mod : n * ((32 * k) / n) + (32 * k) % n = 32 * k := Nat.div_add_mod (32 * k) n
  have hmod_n : (32 * k) % n < n := Nat.mod_lt (32 * k) (by omega)
  have hdiff : 32 * (k - q) ≤ n + 31 := by
    by_cases hcase : (32 * k) / n ≤ 31
    · have hjeq : j = (32 * k) / n := Nat.min_eq_left hcase
      have hnj : n * ((32 * k) / n) = j * n := by rw [← hjeq, Nat.mul_comm]
      omega
    · have hjeq : j = 31 := Nat.min_eq_right (by omega)
      have h32n : n * 32 ≤ n * ((32 * k) / n) := Nat.mul_le_mul_left n (by omega)
      have hkeq : k = n := by omega
      dsimp only [q] at hjn_mod ⊢
      rw [hjeq] at hjn_mod hmod_lt ⊢
      rw [hkeq]
      omega
  exact ⟨by omega, hq_le, h32q, by omega, hdiff⟩

theorem anchor_base_closeness {n j q : Nat} (hn : 10000000 ≤ n) (_hj : j < 32) (hq : q ≤ n)
    (h1 : 32 * q ≤ j * n) (h2 : j * n ≤ 32 * (q + 1)) :
    let θa := ((j : Rat) * alpha6_rat) / 32
    let xa := ((j : Rat) * 5) / 128
    ((zetaN n).pow q - tayQi θa).normSq ≤ ((34 : Rat) / 100000000) * ((34 : Rat) / 100000000) ∧
    -((51 : Rat) / 100000000) ≤ ratPow (rhoN n) q - E_tay xa ∧
    ratPow (rhoN n) q - E_tay xa ≤ (51 : Rat) / 100000000 := by
  intro θa xa
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hnR : (10000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
  have hgap : 0 ≤ (j : Rat) / 32 - (q : Rat) / (n : Rat) ∧ (j : Rat) / 32 - (q : Rat) / (n : Rat) ≤ (1 : Rat) / (n : Rat) := by
    have hR1 : (q : Rat) * 32 ≤ (j : Rat) * (n : Rat) := by
      have h := natCast_le_natCast h1
      rw [natCast_mul_rat, natCast_mul_rat] at h
      have h32 : ((32 : Nat) : Rat) = 32 := rfl; rw [h32] at h; grind
    have hR2 : (j : Rat) * (n : Rat) ≤ ((q : Rat) + 1) * 32 := by
      have h := natCast_le_natCast h2
      have hm1 := natCast_mul_rat j n
      have hm2 := natCast_mul_rat 32 (q + 1)
      have hs := natCast_succ_rat q
      have h32 : ((32 : Nat) : Rat) = 32 := rfl
      grind
    exact rat_div_gap_aux (by grind : (0 : Rat) < 32) hn_pos hR1 hR2
  let δt := (j : Rat) / 32 - (q : Rat) / (n : Rat)
  let θ1 := (q : Rat) * (alpha6_rat / (n : Rat))
  let δθ := δt * alpha6_rat
  have hθ_sum : θ1 + δθ = θa := by
    dsimp only [θ1, δθ, δt, θa]; simp only [Rat.div_def]; grind
  have hθ1_0 : 0 ≤ θ1 := Rat.mul_nonneg (natCast_nonneg q) (rat_div_nonneg alpha6_nonneg hn_pos)
  have hθ1_1 : θ1 ≤ (11 : Rat) / 10 := by
    have hle : θ1 ≤ (n : Rat) * (alpha6_rat / (n : Rat)) := rat_mul_le_mul_of_nonneg_right (natCast_le_natCast hq) (rat_div_nonneg alpha6_nonneg hn_pos)
    have hnh : (n : Rat) * (alpha6_rat / (n : Rat)) = alpha6_rat := by rw [Rat.div_def]; have := Rat.mul_inv_cancel (n : Rat) (by grind); grind
    exact Rat.le_trans (by grind) alpha6_le_11_10
  have hδθ_0 : 0 ≤ δθ := Rat.mul_nonneg hgap.1 alpha6_nonneg
  have hδθ_le : δθ ≤ alpha6_rat / (n : Rat) := by
    have hm := rat_mul_le_mul_of_nonneg_right hgap.2 alpha6_nonneg
    dsimp only [δθ]; simp only [Rat.div_def] at hm ⊢; grind
  have hδθ_sm : δθ ≤ (11 : Rat) / 100000000 := by
    have h1 : alpha6_rat / (n : Rat) ≤ (11 : Rat) / 100000000 := by
      rw [rat_div_le_iff_le_mul hn_pos]
      have := Rat.mul_le_mul_of_nonneg_left hnR (by grind : (0 : Rat) ≤ (11 : Rat) / 100000000)
      have := alpha6_le_11_10; grind
    exact Rat.le_trans hδθ_le h1
  have hc_lip := poly_lip_bound (by decide) (by decide) (by decide) (by decide) cert_C_lip hθ1_0 (by have h11 : ((11 : Int) : Rat) / ((10 : Int) : Rat) = (11 : Rat) / 10 := rfl; rw [h11]; exact hθ1_1) hδθ_0 (by grind)
  have hs_lip := poly_lip_bound (by decide) (by decide) (by decide) (by decide) cert_S_lip hθ1_0 (by have h11 : ((11 : Int) : Rat) / ((10 : Int) : Rat) = (11 : Rat) / 10 := rfl; rw [h11]; exact hθ1_1) hδθ_0 (by grind)
  change -(((2 : Int) : Rat) * δθ) ≤ C_tay (θ1 + δθ) - C_tay θ1 ∧ C_tay (θ1 + δθ) - C_tay θ1 ≤ ((2 : Int) : Rat) * δθ at hc_lip
  change -(((2 : Int) : Rat) * δθ) ≤ S_tay (θ1 + δθ) - S_tay θ1 ∧ S_tay (θ1 + δθ) - S_tay θ1 ≤ ((2 : Int) : Rat) * δθ at hs_lip
  rw [hθ_sum] at hc_lip hs_lip
  have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c] at hc_lip hs_lip
  have htay_diff : (tayQi θ1 - tayQi θa).normSq ≤ (3 * δθ) * (3 * δθ) := by
    unfold tayQi Qi.normSq; rw [Qi.sub_re, Qi.sub_im]; simp only []
    have hcsq := rat_sq_le_of_abs_le (by grind : -(2 * δθ) ≤ C_tay θ1 - C_tay θa) (by grind : C_tay θ1 - C_tay θa ≤ 2 * δθ)
    have hssq := rat_sq_le_of_abs_le (by grind : -(2 * δθ) ≤ S_tay θ1 - S_tay θa) (by grind : S_tay θ1 - S_tay θa ≤ 2 * δθ)
    have h89 : 8 * (δθ * δθ) ≤ 9 * (δθ * δθ) := rat_mul_le_mul_of_nonneg_right (by grind) (rat_sq_nonneg δθ)
    grind
  have htr_z := taylor_track hn q hq
  have hz_sp : (zetaN n).pow q - tayQi θa = ((zetaN n).pow q - tayQi θ1) + (tayQi θ1 - tayQi θa) :=
    Qi.ext (by rw [Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re]; grind)
           (by rw [Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im]; grind)
  have hz_comb : ((zetaN n).pow q - tayQi θa).normSq ≤ ((34 : Rat) / 100000000) * ((34 : Rat) / 100000000) := by
    rw [hz_sp]
    have h1_nn : 0 ≤ ((1 : Rat) / 500000000) * θ1 := Rat.mul_nonneg (by grind) hθ1_0
    have hc := Qi.normSq_add_le h1_nn (Rat.mul_nonneg (by grind) hδθ_0) htr_z htay_diff
    have hsum_le : ((1 : Rat) / 500000000) * θ1 + 3 * δθ ≤ (34 : Rat) / 100000000 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left hθ1_1 (by grind : (0 : Rat) ≤ (1 : Rat) / 500000000)
      have hm2 := Rat.mul_le_mul_of_nonneg_left hδθ_sm (by grind : (0 : Rat) ≤ 3)
      grind
    exact Rat.le_trans hc (rat_mul_le_mul hsum_le hsum_le (by grind) (by grind))
  let x1 := (q : Rat) * ((5 : Rat) / (4 * (n : Rat)))
  let δx := δt * ((5 : Rat) / 4)
  have hx_sum : x1 + δx = xa := by
    dsimp only [x1, δx, δt, xa]
    have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
    have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
    have hc4n := Rat.mul_inv_cancel (4 * (n : Rat)) (by grind)
    have hinv : (4 * (n : Rat))⁻¹ = (4 : Rat)⁻¹ * (n : Rat)⁻¹ := by grind
    have hc32 := Rat.mul_inv_cancel (32 : Rat) (by grind)
    have hc128 := Rat.mul_inv_cancel (128 : Rat) (by grind)
    simp only [Rat.div_def]; rw [hinv]; grind
  have hx1_0 : 0 ≤ x1 := Rat.mul_nonneg (natCast_nonneg q) (rat_div_nonneg (by grind) (by grind))
  have hx1_1 : x1 ≤ (5 : Rat) / 4 := by
    have hle : x1 ≤ (n : Rat) * ((5 : Rat) / (4 * (n : Rat))) := rat_mul_le_mul_of_nonneg_right (natCast_le_natCast hq) (rat_div_nonneg (by grind) (by grind))
    have hnh : (n : Rat) * ((5 : Rat) / (4 * (n : Rat))) = (5 : Rat) / 4 := by
      have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
      have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
      have hc4n := Rat.mul_inv_cancel (4 * (n : Rat)) (by grind)
      have hinv : (4 * (n : Rat))⁻¹ = (4 : Rat)⁻¹ * (n : Rat)⁻¹ := by grind
      simp only [Rat.div_def]; rw [hinv]; grind
    grind
  have hδx_0 : 0 ≤ δx := Rat.mul_nonneg hgap.1 (by grind)
  have hδx_sm : δx ≤ (5 : Rat) / 40000000 := by
    have hm := rat_mul_le_mul_of_nonneg_right hgap.2 (by grind : (0 : Rat) ≤ (5 : Rat) / 4)
    have h1n : (1 : Rat) / (n : Rat) ≤ (1 : Rat) / 10000000 := by
      rw [rat_div_le_iff_le_mul hn_pos]
      have := Rat.mul_le_mul_of_nonneg_left hnR (by grind : (0 : Rat) ≤ (1 : Rat) / 10000000); grind
    have hm2 := rat_mul_le_mul_of_nonneg_right h1n (by grind : (0 : Rat) ≤ (5 : Rat) / 4)
    grind
  have he_lip := poly_lip_bound (by decide) (by decide) (by decide) (by decide) cert_E_lip hx1_0 (by have h54 : ((5 : Int) : Rat) / ((4 : Int) : Rat) = (5 : Rat) / 4 := rfl; rw [h54]; exact hx1_1) hδx_0 (by grind)
  change -(((4 : Int) : Rat) * δx) ≤ E_tay (x1 + δx) - E_tay x1 ∧ E_tay (x1 + δx) - E_tay x1 ≤ ((4 : Int) : Rat) * δx at he_lip
  rw [hx_sum] at he_lip
  have h4c : ((4 : Int) : Rat) = 4 := rfl; rw [h4c] at he_lip
  have htr_r := rho_track hn q hq
  dsimp only [] at htr_r
  have hm_err := Rat.mul_le_mul_of_nonneg_left hx1_1 (by grind : (0 : Rat) ≤ (1 : Rat) / 1000000000)
  have hm_lip := Rat.mul_le_mul_of_nonneg_left hδx_sm (by grind : (0 : Rat) ≤ 4)
  exact ⟨hz_comb, by grind, by grind⟩

theorem env_drift_bound_aux {n d : Nat} (hn : 10000000 ≤ n) (hdiff32 : 32 * d ≤ n + 31) :
    (d : Rat) * (((316 : Rat) / 1000000) / (n : Rat)) ≤ (1000 : Rat) / 100000000 := by
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hnR : (10000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
  have hR : ((d : Rat) * 32) ≤ (n : Rat) + 32 := by
    have h := natCast_le_natCast hdiff32
    rw [natCast_mul_rat, natCast_add_rat] at h
    have h32 : ((32 : Nat) : Rat) = 32 := rfl
    have h31 : ((31 : Nat) : Rat) = 31 := rfl
    rw [h32, h31] at h; grind
  have h1 := rat_div_add_aux (a := (d : Rat)) (b := 32) (d := (n : Rat)) (by grind) hn_pos hR
  have h1n : (1 : Rat) / (n : Rat) ≤ (1 : Rat) / 10000000 := by
    rw [rat_div_le_iff_le_mul hn_pos]
    have := Rat.mul_le_mul_of_nonneg_left hnR (by grind : (0 : Rat) ≤ (1 : Rat) / 10000000); grind
  have hd_div : (d : Rat) / (n : Rat) ≤ (1 : Rat) / 32 + (1 : Rat) / 10000000 := by grind
  have heq : (d : Rat) * (((316 : Rat) / 1000000) / (n : Rat)) = ((d : Rat) / (n : Rat)) * ((316 : Rat) / 1000000) := by
    simp only [Rat.div_def]; grind
  rw [heq]
  have hm := rat_mul_le_mul_of_nonneg_right hd_div (by grind : (0 : Rat) ≤ (316 : Rat) / 1000000)
  grind

theorem anchor_index_exists {n k : Nat} (hn : 1 ≤ n) (hk : k ≤ n) :
    ∃ j q : Nat, j < 32 ∧ q ≤ k ∧ 32 * q ≤ j * n ∧ j * n ≤ 32 * (q + 1) ∧ 32 * (k - q) ≤ n + 31 :=
  ⟨min ((32 * k) / n) 31, ((min ((32 * k) / n) 31) * n) / 32, anchor_index_props hn hk⟩

theorem prod_anchor_shift_le {r0 e0 f0 fa g0 dr mf me df U : Rat}
    (hg : e0 * fa ≤ g0)
    (ht1 : (r0 - e0) * f0 ≤ dr * mf)
    (he0 : 0 ≤ e0) (he1 : e0 ≤ me)
    (hlip : f0 - fa ≤ df) (hdf : 0 ≤ df)
    (hsum : g0 + dr * mf + me * df ≤ U) :
    r0 * f0 ≤ U := by
  have ht2 : e0 * (f0 - fa) ≤ me * df := by
    by_cases hs : 0 ≤ f0 - fa
    · exact rat_mul_le_mul he1 hlip hs (by grind)
    · have h1 : e0 * (f0 - fa) ≤ 0 := by
        have := rat_mul_le_mul_of_nonneg_right he0 (by grind : 0 ≤ -(f0 - fa)); grind
      have h2 : 0 ≤ me * df := Rat.mul_nonneg (by grind) hdf
      exact Rat.le_trans h1 h2
  grind

theorem step_close_le_one {g0 gm δ U d0 : Rat}
    (hg0 : g0 ≤ U) (hst : gm - g0 ≤ δ) (hd : δ ≤ d0) (h1 : U + d0 ≤ 1) :
    gm ≤ 1 := by grind

theorem abs_linear_comb_le {a eb b ea E1 E2 M2 U : Rat}
    (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hM2 : 0 ≤ M2)
    (ha1 : -E1 ≤ a - eb) (ha2 : a - eb ≤ E1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (heb0 : 0 ≤ eb) (heb1 : eb ≤ M2)
    (hd1 : -E2 ≤ b - ea) (hd2 : b - ea ≤ E2)
    (hU : E1 * 1 + M2 * E2 ≤ U) :
    -U ≤ a * b - eb * ea ∧ a * b - eb * ea ≤ U := by
  have hm1 := rat_abs_mul_le hE1 (by grind) ha1 ha2 (by grind : -1 ≤ b) hb1
  have hm2 := rat_abs_mul_le hM2 hE2 (by grind : -M2 ≤ eb) heb1 hd1 hd2
  have hid : a * b - eb * ea = (a - eb) * b + eb * (b - ea) := by grind
  rw [hid]; grind

private theorem env_rat_consts :
    ((0 : Rat) ≤ (34 : Rat) / 100000000) ∧
    ((34 : Rat) / 100000000 ≤ (1 : Rat) / 1000) ∧
    ((0 : Rat) ≤ (51 : Rat) / 100000000) ∧
    ((0 : Rat) ≤ (45 : Rat)) ∧
    ((0 : Rat) ≤ 44 * ((34 : Rat) / 100000000)) ∧
    ((99994543 : Rat) / 100000000 + ((51 : Rat) / 100000000) * 45 + 1 * (44 * ((34 : Rat) / 100000000)) ≤ (99998500 : Rat) / 100000000) ∧
    ((99998500 : Rat) / 100000000 + (1000 : Rat) / 100000000 ≤ 1) ∧
    ((0 : Rat) ≤ (154 : Rat) / 1000000000) ∧
    (((154 : Rat) / 1000000000 + (34 : Rat) / 100000000) * ((154 : Rat) / 1000000000 + (34 : Rat) / 100000000) ≤ ((50 : Rat) / 100000000) * ((50 : Rat) / 100000000)) ∧
    ((0 : Rat) ≤ (3 : Rat) / 1000000000) ∧
    ((0 : Rat) ≤ (29 : Rat) / 100) ∧
    ((0 : Rat) ≤ e_base_rat) ∧
    (e_base_rat ≤ (29 : Rat) / 100) ∧
    (((3 : Rat) / 1000000000) * 1 + ((29 : Rat) / 100) * ((51 : Rat) / 100000000) ≤ (18 : Rat) / 100000000) ∧
    ((0 : Rat) ≤ (50 : Rat) / 100000000) ∧
    ((50 : Rat) / 100000000 ≤ (1 : Rat) / 1000) ∧
    ((0 : Rat) ≤ (18 : Rat) / 100000000) ∧
    ((0 : Rat) ≤ 44 * ((50 : Rat) / 100000000)) ∧
    ((99995489 : Rat) / 100000000 + ((18 : Rat) / 100000000) * 45 + ((29 : Rat) / 100) * (44 * ((50 : Rat) / 100000000)) ≤ (99998500 : Rat) / 100000000) := by
  unfold e_base_rat e_base_num e_base_den; grind

theorem rho_mul_funcE_le_one {n m : Nat} (hn : 10000000 ≤ n) (hm : m ≤ 2 * n) :
    ratPow (rhoN n) m * funcE ((zetaN n).pow m) ≤ 1 := by
  rcases env_rat_consts with ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19⟩
  by_cases hhalf : m < n
  · obtain ⟨j, q, hj, hqm, h32q, hjn32, hdiff32⟩ := anchor_index_exists (n := n) (k := m) (by omega) (by omega)
    have hqn : q ≤ n := by omega
    have hcl := anchor_base_closeness hn hj hqn h32q hjn32
    have hanc := anchor_grid_bounds hj
    have hzq_ns : ((zetaN n).pow q).normSq = 1 := Qi.normSq_pow_one (zetaN_normSq n) q
    have hfE_q := funcE_abs_le hzq_ns
    have hlip := funcE_lip hzq_ns (ε := (34 : Rat) / 100000000) hc1 hc2 hcl.1
    have ht1 := (rat_abs_mul_le hc3 hc4 hcl.2.1 hcl.2.2 hfE_q.1 hfE_q.2).2
    have hq_val : ratPow (rhoN n) q * funcE ((zetaN n).pow q) ≤ (99998500 : Rat) / 100000000 :=
      prod_anchor_shift_le hanc.2.2.1 ht1 hanc.1.1 hanc.1.2 hlip.2 hc5 hc6
    obtain ⟨d, hd_eq⟩ : ∃ d : Nat, m - q = d := ⟨m - q, rfl⟩
    rw [hd_eq] at hdiff32
    have hmq : q + d = m := by omega
    have hstep := env_d_steps hn q d (by omega)
    rw [hmq] at hstep
    exact step_close_le_one hq_val hstep (env_drift_bound_aux hn hdiff32) hc7
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, m = n + k := ⟨m - n, by omega⟩
    have hkn : k ≤ n := by omega
    obtain ⟨j, q, hj, hqk, h32q, hjn32, hdiff32⟩ := anchor_index_exists (n := n) (k := k) (by omega) hkn
    have hqn : q ≤ n := by omega
    have hcl := anchor_base_closeness hn hj hqn h32q hjn32
    have hanc := anchor_grid_bounds hj
    have hznq_ns : ((zetaN n).pow (n + q)).normSq = 1 := Qi.normSq_pow_one (zetaN_normSq n) (n + q)
    have hfE_nq := funcE_abs_le hznq_ns
    have hz2_near : ((zetaN n).pow (n + q) - w6 * tayQi (((j : Rat) * alpha6_rat) / 32)).normSq ≤ ((50 : Rat) / 100000000) * ((50 : Rat) / 100000000) := by
      have hsp : ∀ zn w zq zt : Qi, zn * zq - w * zt = (zn - w) * zq + w * (zq - zt) := by
        intros; apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im, Qi.mul_re, Qi.mul_im] <;> grind
      rw [Qi.pow_add, hsp]
      have h1 : (((zetaN n).pow n - w6) * (zetaN n).pow q).normSq ≤ ((154 : Rat) / 1000000000) * ((154 : Rat) / 1000000000) := by
        rw [Qi.normSq_mul, Qi.normSq_pow_one (zetaN_normSq n) q, Rat.mul_one]
        exact zetaN_pow_n_near_w6 hn
      have h2 : (w6 * ((zetaN n).pow q - tayQi (((j : Rat) * alpha6_rat) / 32))).normSq ≤ ((34 : Rat) / 100000000) * ((34 : Rat) / 100000000) := by
        rw [Qi.normSq_mul, w6_normSq, Rat.one_mul]; exact hcl.1
      exact Rat.le_trans (Qi.normSq_add_le hc8 hc1 h1 h2) hc9
    have hrhon_eb := rhoN_pow_n_near_ebase hn
    have hrho2_near : -((18 : Rat) / 100000000) ≤ ratPow (rhoN n) (n + q) - e_base_rat * E_tay (((j : Rat) * 5) / 128) ∧
                      ratPow (rhoN n) (n + q) - e_base_rat * E_tay (((j : Rat) * 5) / 128) ≤ (18 : Rat) / 100000000 := by
      rw [ratPow_add]
      exact abs_linear_comb_le hc10 hc3 hc11 hrhon_eb.1 hrhon_eb.2
        (ratPow_nonneg (rhoN_nonneg (by omega)) q)
        (ratPow_le_one (rhoN_nonneg (by omega)) (rhoN_le_one (by omega)) q)
        hc12 hc13 hcl.2.1 hcl.2.2 hc14
    have hlip := funcE_lip hznq_ns (ε := (50 : Rat) / 100000000) hc15 hc16 hz2_near
    have ht1 := (rat_abs_mul_le hc17 hc4 hrho2_near.1 hrho2_near.2 hfE_nq.1 hfE_nq.2).2
    have hnq_val : ratPow (rhoN n) (n + q) * funcE ((zetaN n).pow (n + q)) ≤ (99998500 : Rat) / 100000000 :=
      prod_anchor_shift_le hanc.2.2.2 ht1 hanc.2.1.1 hanc.2.1.2 hlip.2 hc18 hc19
    obtain ⟨d, hd_eq⟩ : ∃ d : Nat, k - q = d := ⟨k - q, rfl⟩
    rw [hd_eq] at hdiff32
    have hmnq : (n + q) + d = n + k := by omega
    have hstep := env_d_steps hn (n + q) d (by omega)
    rw [hmnq] at hstep
    exact step_close_le_one hnq_val hstep (env_drift_bound_aux hn hdiff32) hc7


/-! ## Section 7: Combinatorial Sumset Identities, Dual Frequency Chains & Cone-Tree Coverage -/

def sumRangeQi (f : Nat → Qi) : Nat → Qi
  | 0 => Qi.zero
  | m + 1 => sumRangeQi f m + f m

def sumRangeNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumRangeNat f m + f m

def sumListQi (L : List Nat) (f : Nat → Qi) : Qi :=
  match L with
  | [] => Qi.zero
  | a :: rest => f a + sumListQi rest f

def sumListRat (L : List Nat) (f : Nat → Rat) : Rat :=
  match L with
  | [] => 0
  | a :: rest => f a + sumListRat rest f

def sumListInt : List Int → Int
  | [] => 0
  | a :: rest => a + sumListInt rest

theorem sumRangeQi_eq_geomSum (w : Qi) : ∀ n : Nat, sumRangeQi (fun m => w.pow m) (n + 1) = Qi.geomSum w n
  | 0 => by simp [sumRangeQi, Qi.geomSum, Qi.pow, Qi.zero_add]
  | n + 1 => by rw [sumRangeQi, Qi.geomSum, sumRangeQi_eq_geomSum w n]

theorem sumRangeQi_add (f g : Nat → Qi) : ∀ N : Nat,
    sumRangeQi (fun m => f m + g m) N = sumRangeQi f N + sumRangeQi g N
  | 0 => by simp [sumRangeQi, Qi.add_zero]
  | N + 1 => by
    simp only [sumRangeQi, sumRangeQi_add f g N]
    apply Qi.ext <;> simp only [Qi.add_re, Qi.add_im] <;> grind

theorem sumRangeQi_sub (f g : Nat → Qi) : ∀ N : Nat,
    sumRangeQi (fun m => f m - g m) N = sumRangeQi f N - sumRangeQi g N
  | 0 => by
    simp [sumRangeQi]; apply Qi.ext
    · rw [Qi.sub_re]; unfold Qi.zero; simp; grind
    · rw [Qi.sub_im]; unfold Qi.zero; simp; grind
  | N + 1 => by
    simp only [sumRangeQi, sumRangeQi_sub f g N]
    apply Qi.ext
    · rw [Qi.add_re, Qi.sub_re, Qi.sub_re, Qi.sub_re, Qi.add_re, Qi.add_re]; grind
    · rw [Qi.add_im, Qi.sub_im, Qi.sub_im, Qi.sub_im, Qi.add_im, Qi.add_im]; grind

theorem sumRangeQi_split (f : Nat → Qi) (n : Nat) :
    sumRangeQi (fun m => if m ≤ n then f m else Qi.zero) (2 * n + 1) = sumRangeQi f (n + 1) := by
  have hge : ∀ k : Nat, sumRangeQi (fun m => if m ≤ n then f m else Qi.zero) (n + 1 + k) = sumRangeQi f (n + 1) := by
    intro k; induction k with
    | zero =>
      have heq : ∀ j : Nat, j ≤ n + 1 → sumRangeQi (fun m => if m ≤ n then f m else Qi.zero) j = sumRangeQi f j := by
        intro j hj; induction j with
        | zero => rfl
        | succ j' ihj =>
          simp only [sumRangeQi, ihj (by omega)]
          have hle : j' ≤ n := by omega
          simp [hle]
      simpa using heq (n + 1) (Nat.le_refl _)
    | succ k' ihk =>
      have hstep : n + 1 + (k' + 1) = (n + 1 + k') + 1 := by omega
      rw [hstep, sumRangeQi, ihk]
      have hgt : ¬(n + 1 + k' ≤ n) := by omega
      simp [hgt, Qi.add_zero]
  have heq2 : 2 * n + 1 = n + 1 + n := by omega
  rw [heq2]; exact hge n

theorem sumRangeQi_smul_const (q : Rat) (f : Nat → Qi) : ∀ N : Nat,
    sumRangeQi (fun m => Qi.smul q (f m)) N = Qi.smul q (sumRangeQi f N)
  | 0 => by simp [sumRangeQi, Qi.smul_zero]
  | N + 1 => by simp [sumRangeQi, sumRangeQi_smul_const q f N, Qi.smul_add]

theorem sumRangeQi_normSq_le {f : Nat → Qi} {g : Nat → Rat} :
    ∀ N : Nat, (∀ m < N, 0 ≤ g m ∧ (f m).normSq ≤ g m * g m) →
      (sumRangeQi f N).normSq ≤ (sumRangeRat g N) * (sumRangeRat g N) ∧ 0 ≤ sumRangeRat g N
  | 0, _ => by simp [sumRangeQi, sumRangeRat, Qi.normSq, Qi.zero]; grind
  | N + 1, h => by
    have ih := sumRangeQi_normSq_le N (fun m hm => h m (by omega))
    have hN := h N (by omega)
    simp only [sumRangeQi, sumRangeRat]
    exact ⟨Qi.normSq_add_le ih.2 hN.1 ih.1 hN.2, by grind⟩

theorem sumRangeNat_cast (f : Nat → Nat) : ∀ N : Nat,
    ((sumRangeNat f N : Nat) : Rat) = sumRangeRat (fun m => (f m : Rat)) N
  | 0 => rfl
  | N + 1 => by rw [sumRangeNat, sumRangeRat, natCast_add_rat, sumRangeNat_cast f N]

theorem sumRangeRat_le {f g : Nat → Rat} :
    ∀ N : Nat, (∀ m < N, f m ≤ g m) → sumRangeRat f N ≤ sumRangeRat g N
  | 0, _ => by simp [sumRangeRat]
  | N + 1, h => by
    have ih := sumRangeRat_le N (fun m hm => h m (by omega))
    have hN := h N (by omega)
    simp only [sumRangeRat]; grind

theorem sumRangeRat_mul_left (c : Rat) (f : Nat → Rat) : ∀ N : Nat,
    sumRangeRat (fun m => c * f m) N = c * sumRangeRat f N
  | 0 => by simp [sumRangeRat]
  | N + 1 => by simp [sumRangeRat, sumRangeRat_mul_left c f N]; grind

theorem sumRangeRat_add (f g : Nat → Rat) : ∀ N : Nat,
    sumRangeRat (fun m => f m + g m) N = sumRangeRat f N + sumRangeRat g N
  | 0 => by simp [sumRangeRat]; grind
  | N + 1 => by simp [sumRangeRat, sumRangeRat_add f g N]; grind

theorem sumRangeQi_dot (c : Qi) (f : Nat → Qi) : ∀ N : Nat,
    Qi.dot c (sumRangeQi f N) = sumRangeRat (fun m => Qi.dot c (f m)) N
  | 0 => by simp [sumRangeQi, sumRangeRat, Qi.dot, Qi.zero]; grind
  | N + 1 => by
    simp only [sumRangeQi, sumRangeRat, ← sumRangeQi_dot c f N]
    unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind

theorem sumRangeQi_single (M x : Nat) (hx : x < M) (f : Nat → Qi) :
    sumRangeQi (fun m => if x = m then f m else Qi.zero) M = f x := by
  induction M with
  | zero => omega
  | succ M' ih =>
    simp only [sumRangeQi]
    by_cases hxm : x = M'
    · subst hxm
      have hz : ∀ k : Nat, k ≤ x → sumRangeQi (fun m => if x = m then f m else Qi.zero) k = Qi.zero := by
        intro k hk; induction k with
        | zero => rfl
        | succ k' ihk =>
          simp only [sumRangeQi, ihk (by omega)]
          have hne : ¬(x = k') := by omega
          simp [hne, Qi.add_zero]
      rw [hz x (Nat.le_refl x), Qi.zero_add]; simp
    · rw [ih (by omega)]; simp [hxm, Qi.add_zero]

theorem histogram_sumRangeQi (M : Nat) (L : List Nat) (hL : ∀ x ∈ L, x < M) (f : Nat → Qi) :
    sumRangeQi (fun m => Qi.smul ((L.count m : Nat) : Rat) (f m)) M = sumListQi L f := by
  induction L with
  | nil =>
    have hz : ∀ k : Nat, sumRangeQi (fun m => Qi.smul (([].count m : Nat) : Rat) (f m)) k = Qi.zero := by
      intro k; induction k with
      | zero => rfl
      | succ k' ihk =>
        have h0c : ((0 : Nat) : Rat) = 0 := rfl
        rw [sumRangeQi, ihk, List.count_nil, h0c, Qi.zero_smul, Qi.add_zero]
    simpa [sumListQi] using hz M
  | cons x rest ih =>
    have hx : x < M := hL x (by simp)
    have hrest : ∀ y ∈ rest, y < M := fun y hy => hL y (by simp [hy])
    have hcnt : ∀ m, Qi.smul (((x :: rest).count m : Nat) : Rat) (f m)
                   = (if x = m then f m else Qi.zero) + Qi.smul ((rest.count m : Nat) : Rat) (f m) := by
      intro m; rw [List.count_cons]
      by_cases hxm : x = m
      · subst hxm; simp [natCast_succ_rat, Qi.add_smul, Qi.one_smul, Qi.add_comm]
      · have hbeq : (x == m) = false := beq_false_of_ne hxm
        simp [hxm, hbeq, Qi.zero_add]
    rw [show (fun m => Qi.smul (((x :: rest).count m : Nat) : Rat) (f m))
           = (fun m => (if x = m then f m else Qi.zero) + Qi.smul ((rest.count m : Nat) : Rat) (f m)) from funext hcnt,
        sumRangeQi_add, sumRangeQi_single M x hx f, ih hrest]
    rfl

theorem histogram_sumRangeNat (M : Nat) (L : List Nat) (hL : ∀ x ∈ L, x < M) :
    sumRangeNat (fun m => L.count m) M = L.length := by
  have hq := histogram_sumRangeQi M L hL (fun _ => Qi.one)
  have h1 : (sumRangeQi (fun m => Qi.smul ((L.count m : Nat) : Rat) Qi.one) M).re
          = ((sumRangeNat (fun m => L.count m) M : Nat) : Rat) := by
    rw [sumRangeNat_cast]; clear hq hL
    induction M with
    | zero => rfl
    | succ M' ih =>
      simp only [sumRangeQi, sumRangeRat, Qi.add_re, ih]
      unfold Qi.smul Qi.one; simp
  have h2 : (sumListQi L (fun _ => Qi.one)).re = (L.length : Rat) := by
    clear hq hL h1
    induction L with
    | nil => rfl
    | cons _ rest ih =>
      simp only [sumListQi, List.length_cons, Qi.add_re, ih, natCast_succ_rat]
      unfold Qi.one; simp; grind
  have hre : (sumRangeQi (fun m => Qi.smul ((L.count m : Nat) : Rat) Qi.one) M).re = (sumListQi L (fun _ => Qi.one)).re :=
    congrArg Qi.re hq
  rw [h1, h2] at hre
  have hle1 : sumRangeNat (fun m => L.count m) M ≤ L.length := natCast_le_of_rat_le (by grind)
  have hle2 : L.length ≤ sumRangeNat (fun m => L.count m) M := natCast_le_of_rat_le (by grind)
  omega

theorem sumListQi_append (L1 L2 : List Nat) (f : Nat → Qi) :
    sumListQi (L1 ++ L2) f = sumListQi L1 f + sumListQi L2 f := by
  induction L1 with
  | nil => simp [sumListQi, Qi.zero_add]
  | cons _ _ ih => simp [sumListQi, ih, Qi.add_assoc]

theorem sumListQi_map (L : List Nat) (g : Nat → Nat) (f : Nat → Qi) :
    sumListQi (L.map g) f = sumListQi L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [sumListQi, ih]

theorem sumListQi_mul_left (c : Qi) (L : List Nat) (f : Nat → Qi) :
    c * sumListQi L f = sumListQi L (fun x => c * f x) := by
  induction L with
  | nil => simp [sumListQi, Qi.mul_zero]
  | cons _ _ ih => simp [sumListQi, Qi.mul_add, ih]

theorem sumListQi_flatMap_add (A : List Nat) (w : Qi) :
    sumListQi (A.flatMap (fun a => A.map (fun b => a + b))) (fun m => w.pow m)
    = sumListQi A (fun a => w.pow a) * sumListQi A (fun b => w.pow b) := by
  have hgo : ∀ L : List Nat,
      sumListQi (L.flatMap (fun a => A.map (fun b => a + b))) (fun m => w.pow m)
      = sumListQi L (fun a => w.pow a) * sumListQi A (fun b => w.pow b) := by
    intro L; induction L with
    | nil => simp [sumListQi, Qi.zero_mul]
    | cons a rest ih =>
      have hmap : sumListQi A (fun b => w.pow (a + b)) = sumListQi A (fun b => w.pow a * w.pow b) := by
        clear ih; induction A with | nil => rfl | cons _ _ _ => simp [Qi.pow_add]
      simp only [List.flatMap_cons, sumListQi_append, ih, sumListQi, Qi.add_mul]
      rw [sumListQi_map, hmap, ← sumListQi_mul_left]
  exact hgo A

theorem sumListRat_nonneg {L : List Nat} {f : Nat → Rat} (h : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ sumListRat L f := by
  induction L with
  | nil => simp [sumListRat]
  | cons a rest ih =>
    simp only [sumListRat]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    grind

theorem sumListRat_const (L : List Nat) (c : Rat) :
    sumListRat L (fun _ => c) = (L.length : Rat) * c := by
  induction L with
  | nil => simp [sumListRat]
  | cons _ _ ih => simp only [sumListRat, List.length_cons, ih, natCast_succ_rat]; grind

theorem sumListRat_add (L : List Nat) (f g : Nat → Rat) :
    sumListRat L (fun a => f a + g a) = sumListRat L f + sumListRat L g := by
  induction L with
  | nil => simp [sumListRat]; grind
  | cons _ _ ih => simp only [sumListRat, ih]; grind

theorem sumListRat_mul_left (c : Rat) (L : List Nat) (f : Nat → Rat) :
    sumListRat L (fun a => c * f a) = c * sumListRat L f := by
  induction L with
  | nil => simp [sumListRat]
  | cons _ _ ih => simp only [sumListRat, ih]; grind

theorem sumListQi_dot_right (c : Qi) (L : List Nat) (f : Nat → Qi) :
    Qi.dot c (sumListQi L f) = sumListRat L (fun x => Qi.dot c (f x)) := by
  induction L with
  | nil => simp [sumListQi, sumListRat, Qi.dot, Qi.zero]; grind
  | cons _ _ ih =>
    simp only [sumListQi, sumListRat, ← ih]
    unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind

theorem sumListQi_dot_left (L : List Nat) (f : Nat → Qi) (c : Qi) :
    Qi.dot (sumListQi L f) c = sumListRat L (fun x => Qi.dot (f x) c) := by
  induction L with
  | nil => simp [sumListQi, sumListRat, Qi.dot, Qi.zero]; grind
  | cons _ _ ih =>
    simp only [sumListQi, sumListRat, ← ih]
    unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind

theorem sumListQi_re (L : List Nat) (f : Nat → Qi) :
    (sumListQi L f).re = sumListRat L (fun a => (f a).re) := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [sumListQi, sumListRat, Qi.add_re, ih]

theorem sumListQi_im (L : List Nat) (f : Nat → Qi) :
    (sumListQi L f).im = sumListRat L (fun a => (f a).im) := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [sumListQi, sumListRat, Qi.add_im, ih]

theorem sumListRat_le {L : List Nat} {f g : Nat → Rat} (h : ∀ a ∈ L, f a ≤ g a) :
    sumListRat L f ≤ sumListRat L g := by
  induction L with
  | nil => simp [sumListRat]
  | cons a rest ih =>
    simp only [sumListRat]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    grind

theorem count_ge_one_of_mem {L : List Nat} {x : Nat} (h : x ∈ L) : 1 ≤ L.count x := by
  induction L with
  | nil => cases h
  | cons _ _ ih =>
    rw [List.count_cons]
    cases h with
    | head => simp
    | tail _ hmem => have := ih hmem; omega

theorem count_flatMap_add_ge_two {A : List Nat} (hnd : A.Nodup) {a b m : Nat}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (hsum : a + b = m) :
    2 ≤ (A.flatMap (fun x => A.map (fun y => x + y))).count m := by
  have hgen : ∀ L : List Nat, L.Nodup → a ∈ L → b ∈ L →
      2 ≤ (L.flatMap (fun x => A.map (fun y => x + y))).count m := by
    intro L hLnd haL hbL
    induction L with
    | nil => cases haL
    | cons _ rest ih =>
      rw [List.nodup_cons] at hLnd
      rw [List.flatMap_cons, List.count_append]
      have hmem_a : m ∈ A.map (fun y => a + y) := List.mem_map.mpr ⟨b, hb, hsum⟩
      have hmem_b : m ∈ A.map (fun y => b + y) := List.mem_map.mpr ⟨a, ha, by omega⟩
      cases haL with
      | head =>
        cases hbL with
        | head => exact absurd rfl hne
        | tail _ hbR =>
          have h1 : 1 ≤ (A.map (fun y => a + y)).count m := count_ge_one_of_mem hmem_a
          have h2 : 1 ≤ (rest.flatMap (fun x => A.map (fun y => x + y))).count m :=
            count_ge_one_of_mem (List.mem_flatMap.mpr ⟨b, hbR, hmem_b⟩)
          omega
      | tail _ haR =>
        cases hbL with
        | head =>
          have h1 : 1 ≤ (A.map (fun y => b + y)).count m := count_ge_one_of_mem hmem_b
          have h2 : 1 ≤ (rest.flatMap (fun x => A.map (fun y => x + y))).count m :=
            count_ge_one_of_mem (List.mem_flatMap.mpr ⟨a, haR, hmem_a⟩)
          omega
        | tail _ hbR =>
          have h2 := ih hLnd.2 haR hbR
          omega
  exact hgen A hnd ha hb

def checkCertLeaf : Nat → List (Option ConeData) → List Int → List Int → List Int → List Int → List Int → List Int → List Int → List Int → Bool
  | _, [], [], [], [], [], [], [], [], [] => true
  | r, c1 :: cs, wp1 :: wps, wm1 :: wms, u1 :: us, v1 :: vs, a1 :: as, b1 :: bs, ue1 :: ues, ve1 :: ves =>
    let baseOk :=
      decide ((0 : Int) ≤ wp1) &&
      decide ((0 : Int) ≤ wm1) &&
      decide (u1 * u1 + v1 * v1 ≤ (2 * wm1) * (2 * wm1)) &&
      decide (ue1 = u1 - a1) &&
      decide (ve1 = v1 - b1)
    let coneOk := match c1 with
      | none => decide (a1 = 0) && decide (b1 = 0)
      | some cd =>
        decide ((0 : Int) < cd.d1) &&
        decide ((0 : Int) < cd.d2) &&
        decide (cd.x1 * cd.x1 + cd.y1 * cd.y1 = cd.d1 * cd.d1) &&
        decide (cd.x2 * cd.x2 + cd.y2 * cd.y2 = cd.d2 * cd.d2) &&
        decide ((0 : Int) < cd.x1 * cd.y2 - cd.y1 * cd.x2) &&
        decide (2 * wp1 * cd.d1 ≤ a1 * cd.x1 + b1 * cd.y1) &&
        decide (2 * wp1 * cd.d2 ≤ a1 * cd.x2 + b1 * cd.y2)
    baseOk && coneOk && checkCertLeaf (r + 1) cs wps wms us vs as bs ues ves
  | _, _, _, _, _, _, _, _, _, _ => false

def conesHold (F : Nat → Qi) : Nat → List (Option ConeData) → Prop
  | _, [] => True
  | r, none :: cs => conesHold F (r + 1) cs
  | r, some cd :: cs => inCone cd.x1 cd.y1 cd.x2 cd.y2 (F r * F r) ∧ conesHold F (r + 1) cs

def sumWpFreeInt : List (Option ConeData) → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | none :: cs, wp1 :: wps => wp1 + sumWpFreeInt cs wps
  | some _ :: cs, _ :: wps => sumWpFreeInt cs wps

def sumWpIabsInt : List (Option ConeData) → List Int → List Int → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | none :: cs, wp1 :: wps, ub :: ubs => wp1 * ub + sumWpIabsInt cs wps ubs
  | some _ :: cs, _ :: wps, _ :: ubs => sumWpIabsInt cs wps ubs

def sumBI_lapInt : List Int → List Int → List Int → List Int → Int
  | [], _, _, _ => 0
  | _, [], _, _ => 0
  | _, _, [], _ => 0
  | _, _, _, [] => 0
  | u :: us, v :: vs, ir :: irs, ii :: iis => u * ir + v * ii + sumBI_lapInt us vs irs iis

def sumUvAbsInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | u :: us, v :: vs => Int.ofNat u.natAbs + Int.ofNat v.natAbs + sumUvAbsInt us vs

/-- Zero-pivot-safe PSD leaf harmonic verifier using exact integer SOS congruence (`checkPsdCongruence`). -/
def checkCertLeafPsd : Nat → List (Option ConeData) → List Int → List Int → List Int → List Int →
    List Int → List Int → List Int → List Int → List Int → List Int → List Int →
    List (Int × List (Int × List Int)) → Bool
  | _, [], [], [], [], [], [], [], [], [], [], [], [], [] => true
  | r, c1 :: cs, wp1 :: wps, wm1 :: wms, u1 :: us, v1 :: vs,
    s1 :: srs, p1 :: ps, q1 :: qs, a1 :: as, b1 :: bs, ue1 :: ues, ve1 :: ves,
    (D_Q, factors) :: blks =>
    let baseOk :=
      decide ((0 : Int) ≤ wp1) &&
      decide ((0 : Int) ≤ wm1) &&
      decide ((0 : Int) ≤ s1) &&
      decide (ue1 = u1 - a1) &&
      decide (ve1 = v1 - b1)
    let psdOk := checkPsdCongruence D_Q (mkHarmonicQ3 s1 p1 q1 wm1 u1 v1) factors
    let coneOk := match c1 with
      | none => decide (a1 = 0) && decide (b1 = 0)
      | some cd =>
        decide ((0 : Int) < cd.d1) &&
        decide ((0 : Int) < cd.d2) &&
        decide (cd.x1 * cd.x1 + cd.y1 * cd.y1 = cd.d1 * cd.d1) &&
        decide (cd.x2 * cd.x2 + cd.y2 * cd.y2 = cd.d2 * cd.d2) &&
        decide ((0 : Int) < cd.x1 * cd.y2 - cd.y1 * cd.x2) &&
        decide (2 * wp1 * cd.d1 ≤ a1 * cd.x1 + b1 * cd.y1) &&
        decide (2 * wp1 * cd.d2 ≤ a1 * cd.x2 + b1 * cd.y2)
    baseOk && psdOk && coneOk && checkCertLeafPsd (r + 1) cs wps wms us vs srs ps qs as bs ues ves blks
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false

def w0effInt (cert : LeafCert) : Int :=
  match cert.psd with
  | none => cert.w0_num
  | some pd => cert.w0_num + pd.Wmax_num + sumListInt pd.sr_num

def checkRatioPairedInt (cert : LeafCert) : Bool :=
  let sw := sumWpFreeInt cert.cones cert.wp_num
  let su := sumUvAbsInt cert.u_eff_num cert.v_eff_num
  let swI := sumWpIabsInt cert.cones cert.wp_num I_abs_ub_list
  let bi := sumBI_lapInt cert.u_eff_num cert.v_eff_num I_re_list I_im_list
  let w0eff := w0effInt cert
  let mFin := 10 * cert.M_base_num + cert.delta_M_num
  let A14 := 100000000 * mFin
  let B14 := 2 * (100000000 * mFin - w0eff * I0_ub_int - 2 * swI + bi) - 40 * w0eff - 400 * sw - 200 * su
  let C14 := 100000000 * (mFin + 2 * sw + su)
  decide ((0 : Int) < B14) &&
  decide (1000000 * A14 ≤ 422777 * B14) &&
  decide ((1000000 * A14 - 422777 * B14) * 4472 + 1000000 * C14 ≤ 9780000 * B14)

def checkLeaf (cert : LeafCert) : Bool :=
  let sw := sumWpFreeInt cert.cones cert.wp_num
  let w0eff := w0effInt cert
  let psdAndCertOk := match cert.psd with
    | none =>
      checkCertLeaf 1 cert.cones cert.wp_num cert.wm_num cert.ur_num cert.vr_num cert.ar_num cert.br_num cert.u_eff_num cert.v_eff_num
    | some pd =>
      decide (pd.sr_num.length = R_max_nat) &&
      decide (pd.pr_num.length = R_max_nat) &&
      decide (pd.qr_num.length = R_max_nat) &&
      checkCertLeafPsd 1 cert.cones cert.wp_num cert.wm_num cert.ur_num cert.vr_num
        pd.sr_num pd.pr_num pd.qr_num cert.ar_num cert.br_num cert.u_eff_num cert.v_eff_num pd.blocks &&
      checkTrigArcGen D_coeff_int 12 7 (-24) pd.D_pqW pd.Wmax_num pd.PW pd.QW (negList pd.pr_num) (negList pd.qr_num)
  decide ((0 : Int) < w0eff) &&
  decide ((0 : Int) < cert.M_base_num) &&
  decide ((0 : Int) ≤ cert.delta_M_num) &&
  decide (cert.wp_num.length = R_max_nat) &&
  decide (cert.wm_num.length = R_max_nat) &&
  decide (cert.u_eff_num.length = R_max_nat) &&
  decide (cert.v_eff_num.length = R_max_nat) &&
  psdAndCertOk &&
  checkTrigArcReal cert.D_pqK cert.w0_num cert.PKr cert.QKr cert.wp_num cert.wm_num &&
  checkTrigArcGLaplace cert w0eff sw &&
  checkRatioPairedInt cert

theorem L0_sq_eq (A : List Nat) (rho : Rat) :
    sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b)))
    = sumListRat A (fun a => ratPow rho a) * sumListRat A (fun b => ratPow rho b) := by
  have h1 : ∀ a, sumListRat A (fun b => ratPow rho (a + b))
               = ratPow rho a * sumListRat A (fun b => ratPow rho b) := by
    intro a
    rw [show (fun b => ratPow rho (a + b)) = (fun b => ratPow rho a * ratPow rho b) from funext (fun b => ratPow_add rho a b)]
    exact sumListRat_mul_left _ A _
  rw [show (fun a => sumListRat A (fun b => ratPow rho (a + b)))
         = (fun a => ratPow rho a * sumListRat A (fun b => ratPow rho b)) from funext h1]
  have hmr : ∀ (L : List Nat) (c : Rat), sumListRat L (fun a => ratPow rho a * c) = sumListRat L (fun a => ratPow rho a) * c := by
    intro L c; induction L with
    | nil => simp [sumListRat]
    | cons _ _ ih => simp only [sumListRat]; rw [ih]; grind
  exact hmr A (sumListRat A (fun b => ratPow rho b))

theorem expSum_weighted_normSq (A : List Nat) (rho : Rat) {z : Qi} (hz : z.normSq = 1) (r : Nat) :
    (sumListQi A (fun a => (Qi.smul rho (z.pow r)).pow a)).normSq
    = sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r).re)) := by
  have h1 : (sumListQi A (fun a => (Qi.smul rho (z.pow r)).pow a)).normSq
          = Qi.dot (sumListQi A (fun a => (Qi.smul rho (z.pow r)).pow a)) (sumListQi A (fun b => (Qi.smul rho (z.pow r)).pow b)) := rfl
  rw [h1, sumListQi_dot_left]
  have h2 : ∀ a, Qi.dot ((Qi.smul rho (z.pow r)).pow a) (sumListQi A (fun b => (Qi.smul rho (z.pow r)).pow b))
               = sumListRat A (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r).re) := by
    intro a; rw [sumListQi_dot_right]
    have h3 : ∀ b, Qi.dot ((Qi.smul rho (z.pow r)).pow a) ((Qi.smul rho (z.pow r)).pow b)
                 = ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r).re := by
      intro b
      rw [Qi.pow_smul, Qi.pow_smul, Qi.dot_smul, ← ratPow_add]
      rw [Qi.pow_diff_re (Qi.normSq_pow_one hz r) a b, ← Qi.pow_mul, ← Qi.pow_mul, Nat.mul_comm]
    rw [show (fun b => Qi.dot ((Qi.smul rho (z.pow r)).pow a) ((Qi.smul rho (z.pow r)).pow b))
           = (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r).re) from funext h3]
  rw [show (fun a => Qi.dot ((Qi.smul rho (z.pow r)).pow a) (sumListQi A (fun b => (Qi.smul rho (z.pow r)).pow b)))
         = (fun a => sumListRat A (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r).re)) from funext h2]

theorem L0_sq_laplace_bound {n : Nat} (hn : 10000000 ≤ n) (A : List Nat) (hA_le : ∀ a ∈ A, a ≤ n)
    (nu twoA : Nat → Nat)
    (hrep_id : ∀ m ≤ 2 * n,
      (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat)
      = (if m ≤ n then (2 : Rat) else 0) + (nu m : Rat) - (if m ≤ n then (twoA m : Rat) else 0)) :
    sumListRat A (fun a => sumListRat A (fun b => ratPow (rhoN n) (a + b)))
    ≤ 2 * ((I0_ub_int : Rat) / (D_I_int : Rat) + (1 : Rat) / 5000000) * (n : Rat)
      + sumRangeRat (fun m => (nu m : Rat) * ratPow (rhoN n) m) (2 * n + 1) := by
  let w0 : Qi := Qi.smul (rhoN n) Qi.one
  have hw0_pow : ∀ m : Nat, w0.pow m = ⟨ratPow (rhoN n) m, 0⟩ := by
    intro m; unfold w0; rw [Qi.pow_smul, Qi.one_pow]; unfold Qi.smul Qi.one; simp
  have hL0_eq : sumListRat A (fun a => sumListRat A (fun b => ratPow (rhoN n) (a + b)))
              = (sumListQi A (fun a => w0.pow a) * sumListQi A (fun b => w0.pow b)).re := by
    have hre : ∀ L : List Nat, (sumListQi L (fun a => w0.pow a)).re = sumListRat L (fun a => ratPow (rhoN n) a) := by
      intro L; induction L with | nil => rfl | cons a _ ih => simp only [sumListQi, sumListRat, Qi.add_re]; rw [hw0_pow a, ih]
    have him : ∀ L : List Nat, (sumListQi L (fun a => w0.pow a)).im = 0 := by
      intro L; induction L with | nil => rfl | cons a _ ih => simp only [sumListQi, Qi.add_im]; rw [hw0_pow a, ih]; grind
    rw [Qi.mul_re, hre A, him A, L0_sq_eq]; grind
  rw [hL0_eq, ← sumListQi_flatMap_add A w0]
  have hbound_fm : ∀ x ∈ A.flatMap (fun a => A.map (fun b => a + b)), x < 2 * n + 1 := by
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨a, ha, hmb⟩
    rcases List.mem_map.mp hmb with ⟨b, hb, _⟩
    have ha' := hA_le a ha; have hb' := hA_le b hb; omega
  rw [← histogram_sumRangeQi (2 * n + 1) (A.flatMap (fun a => A.map (fun b => a + b))) hbound_fm (fun m => w0.pow m)]
  have hre_range : ∀ (f : Nat → Qi) (N : Nat), (sumRangeQi f N).re = sumRangeRat (fun m => (f m).re) N := by
    intro f N; induction N with | zero => rfl | succ N ih => simp only [sumRangeQi, sumRangeRat, Qi.add_re, ih]
  rw [hre_range]
  have hterm : ∀ m < 2 * n + 1,
      (Qi.smul (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat) (w0.pow m)).re
      ≤ (if m ≤ n then 2 * ratPow (rhoN n) m else 0) + (nu m : Rat) * ratPow (rhoN n) m := by
    intro m hm
    rw [hw0_pow, hrep_id m (by omega)]
    unfold Qi.smul; simp only []
    have hr_nn := ratPow_nonneg (rhoN_nonneg (n := n) (by omega)) m
    by_cases hmn : m ≤ n
    · simp only [hmn, ↓reduceIte]
      have h2a_nn : 0 ≤ (twoA m : Rat) * ratPow (rhoN n) m := Rat.mul_nonneg (natCast_nonneg _) hr_nn
      grind
    · simp only [hmn, ↓reduceIte]; grind
  have hsum_le := sumRangeRat_le (2 * n + 1) hterm
  rw [sumRangeRat_add] at hsum_le
  have hsplit_rat : sumRangeRat (fun m => if m ≤ n then 2 * ratPow (rhoN n) m else 0) (2 * n + 1)
                  = 2 * sumRangeRat (fun m => ratPow (rhoN n) m) (n + 1) := by
    have hge : ∀ k : Nat, sumRangeRat (fun m => if m ≤ n then 2 * ratPow (rhoN n) m else 0) (n + 1 + k)
                        = 2 * sumRangeRat (fun m => ratPow (rhoN n) m) (n + 1) := by
      intro k; induction k with
      | zero =>
        have hlo : ∀ j : Nat, j ≤ n + 1 → sumRangeRat (fun m => if m ≤ n then 2 * ratPow (rhoN n) m else 0) j
                                         = 2 * sumRangeRat (fun m => ratPow (rhoN n) m) j := by
          intro j hj; induction j with
          | zero => simp [sumRangeRat]
          | succ j' ihj =>
            simp only [sumRangeRat, ihj (by omega)]
            have hle : j' ≤ n := by omega
            simp only [hle, ↓reduceIte]; grind
        simpa using hlo (n + 1) (Nat.le_refl _)
      | succ k' ihk =>
        have hs : n + 1 + (k' + 1) = (n + 1 + k') + 1 := by omega
        rw [hs, sumRangeRat, ihk]
        have hgt : ¬(n + 1 + k' ≤ n) := by omega
        simp only [hgt, ↓reduceIte]; grind
    have heq : 2 * n + 1 = n + 1 + n := by omega
    rw [heq]; exact hge n
  rw [hsplit_rat] at hsum_le
  have hS0 := S0_laplace_bound hn
  grind

theorem chain_step_none_alg {lhs diff rest wp wm dotA dotSn dotNu dotDn gTot gRest
    wpC swR sumNuRho k eps2 n wpI swIR bi1 biR uv1 uvR : Rat}
    (hLHS : lhs = diff + rest)
    (hdiff : diff = wp - wm)
    (hwp : wp ≤ wpC * (sumNuRho + k + eps2 * n) + 4 * n * wpI)
    (hwm : -wm ≤ dotA)
    (hdot : dotA = dotSn - dotNu + dotDn)
    (hSn : dotSn ≤ -2 * n * bi1 + eps2 * n * uv1)
    (hDn : dotDn ≤ k * uv1)
    (hG : gTot = dotNu + gRest)
    (hih : rest ≤ swR * (sumNuRho + k + eps2 * n) + 4 * n * swIR - 2 * n * biR + (eps2 * n + k) * uvR - gRest) :
    lhs ≤ (wpC + swR) * (sumNuRho + k + eps2 * n) + 4 * n * (wpI + swIR) - 2 * n * (bi1 + biR) + (eps2 * n + k) * (uv1 + uvR) - gTot := by
  grind

theorem chain_step_some_alg {lhs diff rest wp wm dotA dotC dotE dotSn dotNu dotDn gTot gRest
    swR sumNuRho k eps2 n swIR bi1 biR uv1 uvR : Rat}
    (hLHS : lhs = diff + rest)
    (hdiff : diff = wp - wm)
    (hwp : wp ≤ dotA)
    (hwm : -wm ≤ -dotC)
    (hsub : dotA - dotC = dotE)
    (hdot : dotE = dotSn - dotNu + dotDn)
    (hSn : dotSn ≤ -2 * n * bi1 + eps2 * n * uv1)
    (hDn : dotDn ≤ k * uv1)
    (hG : gTot = dotNu + gRest)
    (hih : rest ≤ swR * (sumNuRho + k + eps2 * n) + 4 * n * swIR - 2 * n * biR + (eps2 * n + k) * uvR - gRest) :
    lhs ≤ swR * (sumNuRho + k + eps2 * n) + 4 * n * swIR - 2 * n * (bi1 + biR) + (eps2 * n + k) * (uv1 + uvR) - gTot := by
  grind

theorem chain_wp_none_bound {n : Nat} {Fr Sn Ia nuHat Dn : Qi} {sumNuRho k : Rat} {wp1 ub1 : Int}
    (hwp_nn : (0 : Int) ≤ wp1) (hk_nn : 0 ≤ k) (hsumNuRho_nn : 0 ≤ sumNuRho)
    (hFsq : Fr * Fr = Qi.smul 2 Sn + nuHat - Dn)
    (hSn_Ia : (Sn - Qi.smul (n : Rat) Ia).normSq ≤ (((1 : Rat) / 1000000) * (n : Rat)) * (((1 : Rat) / 1000000) * (n : Rat)))
    (hIa_ns : Ia.normSq ≤ ((ub1 : Rat) / (D_I_int : Rat)) * ((ub1 : Rat) / (D_I_int : Rat)))
    (hub_nn : 0 ≤ (ub1 : Rat) / (D_I_int : Rat))
    (hnu_ns : nuHat.normSq ≤ sumNuRho * sumNuRho)
    (hD_ns : Dn.normSq ≤ k * k) :
    ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * Fr.normSq
    ≤ ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * (sumNuRho + k + ((2 : Rat) / 1000000) * (n : Rat))
    + 4 * (n : Rat) * (((wp1 * ub1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
  have hSn_ns : Sn.normSq ≤ ((n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)) + ((1 : Rat) / 1000000) * (n : Rat)) *
                            ((n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)) + ((1 : Rat) / 1000000) * (n : Rat)) := by
    have hsp : Sn = Qi.smul (n : Rat) Ia + (Sn - Qi.smul (n : Rat) Ia) :=
      Qi.ext (by simp only [Qi.add_re, Qi.sub_re]; grind) (by simp only [Qi.add_im, Qi.sub_im]; grind)
    rw [hsp]
    have h1 : (Qi.smul (n : Rat) Ia).normSq ≤ ((n : Rat) * ((ub1 : Rat) / (D_I_int : Rat))) * ((n : Rat) * ((ub1 : Rat) / (D_I_int : Rat))) := by
      rw [Qi.normSq_smul_rat]
      have := Rat.mul_le_mul_of_nonneg_left hIa_ns (rat_sq_nonneg (n : Rat)); grind
    exact Qi.normSq_add_le (Rat.mul_nonneg (natCast_nonneg n) hub_nn) (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 1000000) (natCast_nonneg n)) h1 hSn_Ia
  have h2Sn_ns : (Qi.smul 2 Sn).normSq ≤ (2 * (n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)) + ((2 : Rat) / 1000000) * (n : Rat)) *
                                         (2 * (n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)) + ((2 : Rat) / 1000000) * (n : Rat)) := by
    rw [Qi.normSq_smul]
    have := Rat.mul_le_mul_of_nonneg_left hSn_ns (by grind : (0 : Rat) ≤ 2 * 2); grind
  have h2sn_nn : 0 ≤ 2 * (n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)) + ((2 : Rat) / 1000000) * (n : Rat) := by
    have := Rat.mul_nonneg (natCast_nonneg n) hub_nn
    have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (2 : Rat) / 1000000) (natCast_nonneg n); grind
  have h12 := Qi.normSq_add_le h2sn_nn hsumNuRho_nn h2Sn_ns hnu_ns
  have h123 := Qi.normSq_sub_le (by grind) hk_nn h12 hD_ns
  rw [← hFsq, Qi.normSq_mul] at h123
  have hF_le := rat_le_of_sq_le (by grind : 0 ≤ 2 * (n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)) + ((2 : Rat) / 1000000) * (n : Rat) + sumNuRho + k) h123
  have hcoeff_nn : 0 ≤ ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) :=
    rat_div_nonneg (intCast_nonneg (by omega)) (intCast_pos (by decide))
  have hmul := Rat.mul_le_mul_of_nonneg_left hF_le hcoeff_nn
  have hterm_eq : ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * (2 * (n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)))
                = 4 * (n : Rat) * (((wp1 * ub1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
    have h1 := Rat.mul_inv_cancel (D_coeff_int : Rat) (by have := intCast_pos (a := D_coeff_int) (by decide); grind)
    have h2 := Rat.mul_inv_cancel (D_I_int : Rat) (by have := intCast_pos (a := D_I_int) (by decide); grind)
    have h3 := Rat.mul_inv_cancel ((D_coeff_int : Rat) * (D_I_int : Rat)) (by have := intCast_pos (a := D_coeff_int) (by decide); have := intCast_pos (a := D_I_int) (by decide); grind)
    have hinv : ((D_coeff_int : Rat) * (D_I_int : Rat))⁻¹ = (D_coeff_int : Rat)⁻¹ * (D_I_int : Rat)⁻¹ := by grind
    simp only [Rat.intCast_mul, Rat.div_def]; have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c, hinv]; grind
  grind

private theorem psd_chain_nil_aux {n : Nat} (A : List Nat) (nu : Nat → Nat) (rho : Rat) (z : Qi) (r0 : Nat) :
    sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) [] [])) = 0
    ∧ sumListRat A (fun a => ratPow rho a * funcGGo r0 (z.pow a) [] []) = 0
    ∧ sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) [] []) (2 * n + 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ∀ (L : List Nat) (a : Nat), sumListRat L (fun b => ratPow rho (a + b) * 0) = 0 := by
      intro L a; induction L with | nil => rfl | cons _ _ ih => simp only [sumListRat]; rw [ih]; grind
    simp only [kernelKGo]
    rw [show (fun a => sumListRat A (fun b => ratPow rho (a + b) * 0)) = (fun _ => 0) from funext (h0 A)]
    rw [sumListRat_const]; grind
  · have h0 : ∀ L : List Nat, sumListRat L (fun a => ratPow rho a * 0) = 0 := by
      intro L; induction L with | nil => rfl | cons _ _ ih => simp only [sumListRat]; rw [ih]; grind
    simpa [funcGGo] using h0 A
  · have hz : ∀ N, sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * 0) N = 0 := by
      intro N; induction N with | zero => rfl | succ _ ih => simp [sumRangeRat]; grind
    simpa [funcGGo] using hz (2 * n + 1)

private theorem psd_chain_LHS_split {n : Nat} (A : List Nat) (r0 : Nat) (wp1 wm1 : Int) (wps wms : List Int) :
    let z := zetaN n
    let rho := rhoN n
    let F := fun r => sumListQi A (fun a => (Qi.smul rho (z.pow r)).pow a)
    sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) (wp1 :: wps) (wm1 :: wms)))
    = ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq
    + sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo (r0 + 1) (z.pow (if a ≥ b then a - b else b - a)) wps wms)) := by
  intro z rho F
  have hstep : ∀ a, sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) (wp1 :: wps) (wm1 :: wms))
                  = ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * sumListRat A (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r0).re)
                  + sumListRat A (fun b => ratPow rho (a + b) * kernelKGo (r0 + 1) (z.pow (if a ≥ b then a - b else b - a)) wps wms) := by
    intro a
    have hfun : (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) (wp1 :: wps) (wm1 :: wms))
              = (fun b => ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * (ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r0).re)
                          + ratPow rho (a + b) * kernelKGo (r0 + 1) (z.pow (if a ≥ b then a - b else b - a)) wps wms) := by
      funext b; simp only [kernelKGo]; grind
    rw [hfun, sumListRat_add, sumListRat_mul_left]
  rw [show (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) (wp1 :: wps) (wm1 :: wms)))
         = (fun a => ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * sumListRat A (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r0).re)
                   + sumListRat A (fun b => ratPow rho (a + b) * kernelKGo (r0 + 1) (z.pow (if a ≥ b then a - b else b - a)) wps wms)) from funext hstep]
  rw [sumListRat_add, sumListRat_mul_left, ← expSum_weighted_normSq A rho (zetaN_normSq n) r0]

private theorem psd_chain_Fsq_bounds {n : Nat} (hn : 10000000 ≤ n) (A : List Nat)
    (hA_le : ∀ a ∈ A, a ≤ n) (nu twoA : Nat → Nat)
    (hsumTwoA : sumRangeNat twoA (2 * n + 1) ≤ A.length)
    (hrep_id : ∀ m ≤ 2 * n,
      (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat)
      = (if m ≤ n then (2 : Rat) else 0) + (nu m : Rat) - (if m ≤ n then (twoA m : Rat) else 0))
    (r0 : Nat) :
    let z := zetaN n
    let rho := rhoN n
    let wr := Qi.smul rho (z.pow r0)
    let F := sumListQi A (fun a => wr.pow a)
    let Sn := Qi.geomSum wr n
    let nuHat := sumRangeQi (fun m => Qi.smul (nu m : Rat) (wr.pow m)) (2 * n + 1)
    let Dn := sumRangeQi (fun m => if m ≤ n then Qi.smul (twoA m : Rat) (wr.pow m) else Qi.zero) (2 * n + 1)
    let sumNuRho := sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1)
    let k := (A.length : Rat)
    F * F = Qi.smul 2 Sn + nuHat - Dn
    ∧ nuHat.normSq ≤ sumNuRho * sumNuRho
    ∧ 0 ≤ sumNuRho
    ∧ Dn.normSq ≤ k * k := by
  intro z rho wr F Sn nuHat Dn sumNuRho k
  have hzr1 : (z.pow r0).normSq = 1 := Qi.normSq_pow_one (zetaN_normSq n) r0
  have hFsq : F * F = Qi.smul 2 Sn + nuHat - Dn := by
    have h1 := sumListQi_flatMap_add A wr
    have hbound_fm : ∀ x ∈ A.flatMap (fun a => A.map (fun b => a + b)), x < 2 * n + 1 := by
      intro x hx
      rcases List.mem_flatMap.mp hx with ⟨a, ha, hmb⟩
      rcases List.mem_map.mp hmb with ⟨b, hb, _⟩
      have ha' := hA_le a ha; have hb' := hA_le b hb; omega
    have h2 := histogram_sumRangeQi (2 * n + 1) (A.flatMap (fun a => A.map (fun b => a + b))) hbound_fm (fun m => wr.pow m)
    have hF_eq : F * F = sumRangeQi (fun m => Qi.smul (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat) (wr.pow m)) (2 * n + 1) := by
      rw [h2, h1]
    rw [hF_eq]
    have hterm_eq : ∀ m, m < 2 * n + 1 →
        Qi.smul (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat) (wr.pow m)
        = ((if m ≤ n then Qi.smul 2 (wr.pow m) else Qi.zero) + Qi.smul (nu m : Rat) (wr.pow m))
          - (if m ≤ n then Qi.smul (twoA m : Rat) (wr.pow m) else Qi.zero) := by
      intro m hm; rw [hrep_id m (by omega)]
      by_cases hmn : m ≤ n
      · simp only [hmn, ↓reduceIte, Qi.sub_smul, Qi.add_smul]
      · simp only [hmn, ↓reduceIte, Qi.sub_smul, Qi.add_smul, Qi.zero_smul, Qi.zero_add]
    have hsum_eq : ∀ N : Nat, N ≤ 2 * n + 1 →
        sumRangeQi (fun m => Qi.smul (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat) (wr.pow m)) N
        = sumRangeQi (fun m => ((if m ≤ n then Qi.smul 2 (wr.pow m) else Qi.zero) + Qi.smul (nu m : Rat) (wr.pow m))
                               - (if m ≤ n then Qi.smul (twoA m : Rat) (wr.pow m) else Qi.zero)) N := by
      intro N hN; induction N with
      | zero => rfl
      | succ N' ihN => simp only [sumRangeQi, ihN (by omega), hterm_eq N' (by omega)]
    rw [hsum_eq (2 * n + 1) (Nat.le_refl _), sumRangeQi_sub, sumRangeQi_add]
    rw [sumRangeQi_split (fun m => Qi.smul 2 (wr.pow m)) n, sumRangeQi_smul_const, sumRangeQi_eq_geomSum]
  have hrho_nn : 0 ≤ rho := rhoN_nonneg (by omega)
  have hrho_le1 : rho ≤ 1 := rhoN_le_one (by omega)
  have hnu := sumRangeQi_normSq_le (f := fun m => Qi.smul (nu m : Rat) (wr.pow m)) (g := fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1) (by
    intro m _
    have hrm := ratPow_nonneg hrho_nn m
    refine ⟨Rat.mul_nonneg (natCast_nonneg _) hrm, ?_⟩
    unfold wr; rw [Qi.pow_smul, Qi.normSq_smul, Qi.normSq_smul_rat, Qi.normSq_pow_one hzr1 m]; grind)
  have hD_ns : Dn.normSq ≤ k * k := by
    have h := sumRangeQi_normSq_le (f := fun m => if m ≤ n then Qi.smul (twoA m : Rat) (wr.pow m) else Qi.zero)
                                   (g := fun m => (twoA m : Rat)) (2 * n + 1) (by
      intro m _; refine ⟨natCast_nonneg _, ?_⟩
      by_cases hmn : m ≤ n
      · simp only [hmn, ↓reduceIte]
        unfold wr; rw [Qi.pow_smul, Qi.normSq_smul, Qi.normSq_smul_rat, Qi.normSq_pow_one hzr1 m]
        have h1 := ratPow_le_one hrho_nn hrho_le1 m
        have hsq := rat_mul_le_mul h1 h1 (ratPow_nonneg hrho_nn m) (by grind)
        have := rat_mul_le_mul_of_nonneg_right hsq (rat_sq_nonneg (twoA m : Rat)); grind
      · simp only [hmn, ↓reduceIte]; unfold Qi.normSq Qi.zero; have := rat_sq_nonneg (twoA m : Rat); grind)
    rw [← sumRangeNat_cast] at h
    have hle : ((sumRangeNat twoA (2 * n + 1) : Nat) : Rat) ≤ k := natCast_le_natCast hsumTwoA
    exact Rat.le_trans h.1 (rat_mul_le_mul hle hle (natCast_nonneg _) (natCast_nonneg _))
  exact ⟨hFsq, hnu.1, hnu.2, hD_ns⟩

private theorem psd_chain_Sn_Ia {n r0 : Nat} (hn : 10000000 ≤ n) (hr1 : 1 ≤ r0) (hr2 : r0 ≤ R_max_nat)
    {ir1 ii1 : Int}
    (hI1 : (I_lam6 r0 - ⟨(ir1 : Rat) / (D_I_int : Rat), (ii1 : Rat) / (D_I_int : Rat)⟩).normSq
           ≤ ((1 : Rat) / (D_I_int : Rat)) * ((1 : Rat) / (D_I_int : Rat))) :
    (Qi.geomSum (Qi.smul (rhoN n) ((zetaN n).pow r0)) n
      - Qi.smul (n : Rat) ⟨(ir1 : Rat) / (D_I_int : Rat), (ii1 : Rat) / (D_I_int : Rat)⟩).normSq
    ≤ (((1 : Rat) / 1000000) * (n : Rat)) * (((1 : Rat) / 1000000) * (n : Rat)) := by
  let wr := Qi.smul (rhoN n) ((zetaN n).pow r0)
  let Sn := Qi.geomSum wr n
  let Ia : Qi := ⟨(ir1 : Rat) / (D_I_int : Rat), (ii1 : Rat) / (D_I_int : Rat)⟩
  have h1 := geomSum_laplace_approx hn (r := r0) hr1 hr2
  rw [Qi.sub_smul_split Sn (I_lam6 r0) Ia (n : Rat)]
  have h2 : (Qi.smul (n : Rat) (I_lam6 r0 - Ia)).normSq ≤ (((1 : Rat) / 100000000) * (n : Rat)) * (((1 : Rat) / 100000000) * (n : Rat)) := by
    rw [Qi.normSq_smul_rat]
    have hDI : (D_I_int : Rat) = 100000000 := rfl; rw [hDI] at hI1
    have hm := Rat.mul_le_mul_of_nonneg_left hI1 (rat_sq_nonneg (n : Rat))
    grind
  have hc := Qi.normSq_add_le
    (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (89 : Rat) / 100000000) (natCast_nonneg n))
    (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 100000000) (natCast_nonneg n)) h1 h2
  have hle : ((89 : Rat) / 100000000) * (n : Rat) + ((1 : Rat) / 100000000) * (n : Rat) ≤ ((1 : Rat) / 1000000) * (n : Rat) := by
    have := rat_mul_le_mul_of_nonneg_right (by grind : (89 : Rat) / 100000000 + (1 : Rat) / 100000000 ≤ (1 : Rat) / 1000000) (natCast_nonneg n)
    grind
  exact Rat.le_trans hc (rat_mul_le_mul hle hle
    (by have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (89 : Rat) / 100000000) (natCast_nonneg n)
        have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 100000000) (natCast_nonneg n); grind)
    (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 1000000) (natCast_nonneg n)))

private theorem psd_chain_cEff_dots {n : Nat} {k : Rat} (hk : 0 ≤ k)
    (ue1 ve1 ir1 ii1 : Int) (Sn Dn : Qi)
    (hSn_Ia : (Sn - Qi.smul (n : Rat) ⟨(ir1 : Rat) / (D_I_int : Rat), (ii1 : Rat) / (D_I_int : Rat)⟩).normSq
              ≤ (((1 : Rat) / 1000000) * (n : Rat)) * (((1 : Rat) / 1000000) * (n : Rat)))
    (hD_ns : Dn.normSq ≤ k * k) :
    let cEff : Qi := ⟨(ue1 : Rat) / (D_coeff_int : Rat), (ve1 : Rat) / (D_coeff_int : Rat)⟩
    (-2 * Qi.dot cEff Sn
       ≤ -2 * (n : Rat) * (((ue1 * ir1 + ve1 * ii1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
         + ((2 : Rat) / 1000000) * (n : Rat) * (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat)))
    ∧ (Qi.dot cEff Dn ≤ k * (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat))) := by
  intro cEff
  let Ia : Qi := ⟨(ir1 : Rat) / (D_I_int : Rat), (ii1 : Rat) / (D_I_int : Rat)⟩
  have hc_l1 : cEff.normSq ≤ (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat)) *
                             (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat)) := by
    unfold Qi.normSq cEff; simp only []
    have hi : ue1 * ue1 + ve1 * ve1 ≤ (Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs) * (Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs) := by
      have h1 := int_sq_eq_natAbs_sq ue1; have h2 := int_sq_eq_natAbs_sq ve1
      have h3 : (0 : Int) ≤ Int.ofNat ue1.natAbs * Int.ofNat ve1.natAbs :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      rw [h1, h2]; grind
    have hiR := Rat.intCast_le_intCast.mpr hi
    simp only [Rat.intCast_add, Rat.intCast_mul] at hiR
    have hinv_sq : 0 ≤ ((D_coeff_int : Rat)⁻¹) * ((D_coeff_int : Rat)⁻¹) := rat_sq_nonneg _
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    have hmul := rat_mul_le_mul_of_nonneg_right hiR hinv_sq; grind
  have huv_nn : 0 ≤ ((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat) :=
    rat_div_nonneg (intCast_nonneg (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))) (intCast_pos (by decide))
  refine ⟨?_, ?_⟩
  · have habs := Qi.abs_dot_le_of_normSq huv_nn (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 1000000) (natCast_nonneg n)) hc_l1 hSn_Ia
    have hdecomp : Qi.dot cEff (Sn - Qi.smul (n : Rat) Ia) = Qi.dot cEff Sn - (n : Rat) * Qi.dot cEff Ia := by
      unfold Qi.dot Qi.smul; rw [Qi.sub_re, Qi.sub_im]; simp only []; grind
    have hdotIa : Qi.dot cEff Ia = ((ue1 * ir1 + ve1 * ii1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)) := by
      unfold Qi.dot cEff Ia
      have h1 := Rat.mul_inv_cancel (D_coeff_int : Rat) (by have := intCast_pos (a := D_coeff_int) (by decide); grind)
      have h2 := Rat.mul_inv_cancel (D_I_int : Rat) (by have := intCast_pos (a := D_I_int) (by decide); grind)
      have h3 := Rat.mul_inv_cancel ((D_coeff_int : Rat) * (D_I_int : Rat)) (by have := intCast_pos (a := D_coeff_int) (by decide); have := intCast_pos (a := D_I_int) (by decide); grind)
      have hinv : ((D_coeff_int : Rat) * (D_I_int : Rat))⁻¹ = (D_coeff_int : Rat)⁻¹ * (D_I_int : Rat)⁻¹ := by grind
      simp only [Rat.intCast_add, Rat.intCast_mul, Rat.div_def]; rw [hinv]; grind
    have hlo := habs.1; rw [hdecomp, hdotIa] at hlo
    grind
  · have := Qi.dot_le_of_normSq huv_nn hk hc_l1 hD_ns; grind

theorem sumListQi_weighted_re_im (A : List Nat) (rho : Rat) (z : Qi) (r0 : Nat) (p q : Rat) :
    p * (sumListQi A (fun a => (Qi.smul rho (z.pow r0)).pow a)).re +
    q * (sumListQi A (fun a => (Qi.smul rho (z.pow r0)).pow a)).im
    = sumListRat A (fun a => ratPow rho a * (p * ((z.pow a).pow r0).re + q * ((z.pow a).pow r0).im)) := by
  have hre : (sumListQi A (fun a => (Qi.smul rho (z.pow r0)).pow a)).re
           = sumListRat A (fun a => ratPow rho a * ((z.pow a).pow r0).re) := by
    rw [sumListQi_re]
    have hf : (fun a => ((Qi.smul rho (z.pow r0)).pow a).re) = (fun a => ratPow rho a * ((z.pow a).pow r0).re) := by
      funext a; rw [Qi.pow_smul]; unfold Qi.smul; simp only []
      have hpc : (z.pow r0).pow a = (z.pow a).pow r0 := by rw [← Qi.pow_mul, ← Qi.pow_mul, Nat.mul_comm]
      rw [hpc]
    rw [hf]
  have him : (sumListQi A (fun a => (Qi.smul rho (z.pow r0)).pow a)).im
           = sumListRat A (fun a => ratPow rho a * ((z.pow a).pow r0).im) := by
    rw [sumListQi_im]
    have hf : (fun a => ((Qi.smul rho (z.pow r0)).pow a).im) = (fun a => ratPow rho a * ((z.pow a).pow r0).im) := by
      funext a; rw [Qi.pow_smul]; unfold Qi.smul; simp only []
      have hpc : (z.pow r0).pow a = (z.pow a).pow r0 := by rw [← Qi.pow_mul, ← Qi.pow_mul, Nat.mul_comm]
      rw [hpc]
    rw [hf]
  rw [hre, him, ← sumListRat_mul_left, ← sumListRat_mul_left, ← sumListRat_add]
  have hf2 : (fun a => p * (ratPow rho a * ((z.pow a).pow r0).re) + q * (ratPow rho a * ((z.pow a).pow r0).im))
           = (fun a => ratPow rho a * (p * ((z.pow a).pow r0).re + q * ((z.pow a).pow r0).im)) := by
    funext a; grind
  rw [hf2]

private theorem psd_chain_WG_splits {n : Nat} (A : List Nat) (nu : Nat → Nat) (rho : Rat) (z : Qi) (r0 : Nat)
    (p1 q1 ue1 ve1 : Int) (ps qs ues ves : List Int) :
    let wr := Qi.smul rho (z.pow r0)
    let F := sumListQi A (fun a => wr.pow a)
    let nuHat := sumRangeQi (fun m => Qi.smul (nu m : Rat) (wr.pow m)) (2 * n + 1)
    let cEff : Qi := ⟨(ue1 : Rat) / (D_coeff_int : Rat), (ve1 : Rat) / (D_coeff_int : Rat)⟩
    (sumListRat A (fun a => ratPow rho a * funcGGo r0 (z.pow a) (p1 :: ps) (q1 :: qs))
      = (((p1 : Rat) / (D_coeff_int : Rat)) * F.re + ((q1 : Rat) / (D_coeff_int : Rat)) * F.im)
        + sumListRat A (fun a => ratPow rho a * funcGGo (r0 + 1) (z.pow a) ps qs))
    ∧ (sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) (ue1 :: ues) (ve1 :: ves)) (2 * n + 1)
      = Qi.dot cEff nuHat
        + sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo (r0 + 1) (z.pow m) ues ves) (2 * n + 1)) := by
  intro wr F nuHat cEff
  refine ⟨?_, ?_⟩
  · have hW_term := sumListQi_weighted_re_im A rho z r0 ((p1 : Rat) / (D_coeff_int : Rat)) ((q1 : Rat) / (D_coeff_int : Rat))
    rw [hW_term, ← sumListRat_add]
    have hf : (fun a => ratPow rho a * funcGGo r0 (z.pow a) (p1 :: ps) (q1 :: qs))
            = (fun a => ratPow rho a * (((p1 : Rat) / (D_coeff_int : Rat)) * ((z.pow a).pow r0).re
                                      + ((q1 : Rat) / (D_coeff_int : Rat)) * ((z.pow a).pow r0).im)
                      + ratPow rho a * funcGGo (r0 + 1) (z.pow a) ps qs) := by
      funext a; simp only [funcGGo]; grind
    rw [hf]
  · have hnu_dot : Qi.dot cEff nuHat
                 = sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * (((ue1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).re +
                                                                         ((ve1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).im)) (2 * n + 1) := by
      unfold nuHat; rw [sumRangeQi_dot]
      have hterm : ∀ m, Qi.dot cEff (Qi.smul (nu m : Rat) (wr.pow m))
                      = (nu m : Rat) * ratPow rho m * (((ue1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).re +
                                                       ((ve1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).im) := by
        intro m; unfold wr; rw [Qi.pow_smul]
        have hpow_comm : (z.pow r0).pow m = (z.pow m).pow r0 := by rw [← Qi.pow_mul, ← Qi.pow_mul, Nat.mul_comm]
        rw [hpow_comm]; unfold Qi.dot Qi.smul cEff; simp only []; grind
      rw [show (fun m => Qi.dot cEff (Qi.smul (nu m : Rat) (wr.pow m)))
             = (fun m => (nu m : Rat) * ratPow rho m * (((ue1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).re +
                                                        ((ve1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).im)) from funext hterm]
    rw [hnu_dot, ← sumRangeRat_add]
    have hfun : (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) (ue1 :: ues) (ve1 :: ves))
              = (fun m => (nu m : Rat) * ratPow rho m * (((ue1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).re +
                                                         ((ve1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).im) +
                          (nu m : Rat) * ratPow rho m * funcGGo (r0 + 1) (z.pow m) ues ves) := by
      funext m; simp only [funcGGo]; grind
    rw [hfun]

theorem fourier_freq_chain_laplace {n : Nat} (hn : 10000000 ≤ n) (A : List Nat)
    (hA_le : ∀ a ∈ A, a ≤ n)
    (nu twoA : Nat → Nat)
    (hsumTwoA : sumRangeNat twoA (2 * n + 1) ≤ A.length)
    (hrep_id : ∀ m ≤ 2 * n,
      (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat)
      = (if m ≤ n then (2 : Rat) else 0) + (nu m : Rat) - (if m ≤ n then (twoA m : Rat) else 0)) :
    let z := zetaN n
    let rho := rhoN n
    let F := fun r => sumListQi A (fun a => (Qi.smul rho (z.pow r)).pow a)
    let k := (A.length : Rat)
    let sumNuRho := sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1)
    ∀ (r0 : Nat) (cs : List (Option ConeData)) (wps wms us vs as bs ues ves irs iis ubs : List Int),
      checkCertLeaf r0 cs wps wms us vs as bs ues ves = true →
      checkITable r0 irs iis ubs = true →
      irs.length = wps.length →
      conesHold F r0 cs →
      (∀ idx, idx < wps.length → 1 ≤ r0 + idx ∧ r0 + idx ≤ R_max_nat) →
      (sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) wps wms)))
      ≤ (2 * (sumWpFreeInt cs wps : Rat) / (D_coeff_int : Rat)) * (sumNuRho + k + ((2 : Rat) / 1000000) * (n : Rat))
      + 4 * (n : Rat) * ((sumWpIabsInt cs wps ubs : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
      - 2 * (n : Rat) * ((sumBI_lapInt ues ves irs iis : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
      + (((2 : Rat) / 1000000) * (n : Rat) + k) * ((sumUvAbsInt ues ves : Rat) / (D_coeff_int : Rat))
      - sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) ues ves) (2 * n + 1) := by
  intro z rho F k sumNuRho r0 cs
  induction cs generalizing r0 with
  | nil =>
    intro wps wms us vs as bs ues ves irs iis ubs hchk _ _ _ _
    cases wps with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases wms with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases us with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases vs with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases as with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases bs with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases ues with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases ves with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    rcases psd_chain_nil_aux (n := n) A nu rho z r0 with ⟨hL, _, hR⟩
    rw [hL, hR]
    simp [sumWpFreeInt, sumWpIabsInt, sumBI_lapInt, sumUvAbsInt, Rat.div_def]; grind
  | cons c1 cs ih =>
    intro wps wms us vs as bs ues ves irs iis ubs hchk hIt hlenIr hcones hbd
    cases wps with | nil => simp [checkCertLeaf] at hchk | cons wp1 wps =>
    cases wms with | nil => simp [checkCertLeaf] at hchk | cons wm1 wms =>
    cases us with | nil => simp [checkCertLeaf] at hchk | cons u1 us =>
    cases vs with | nil => simp [checkCertLeaf] at hchk | cons v1 vs =>
    cases as with | nil => simp [checkCertLeaf] at hchk | cons a1 as =>
    cases bs with | nil => simp [checkCertLeaf] at hchk | cons b1 bs =>
    cases ues with | nil => simp [checkCertLeaf] at hchk | cons ue1 ues =>
    cases ves with | nil => simp [checkCertLeaf] at hchk | cons ve1 ves =>
    cases irs with | nil => simp at hlenIr | cons ir1 irs =>
    cases iis with | nil => simp [checkITable] at hIt | cons ii1 iis =>
    cases ubs with | nil => simp [checkITable] at hIt | cons ub1 ubs =>
    have hlenIr_rest : irs.length = wps.length := by simp at hlenIr; exact hlenIr
    unfold checkCertLeaf at hchk
    simp only [Bool.and_eq_true] at hchk
    have hbase := hchk.1.1
    have hconeChk := hchk.1.2
    have hrestChk := hchk.2
    simp only [decide_eq_true_eq] at hbase
    have hwp_nn : (0 : Int) ≤ wp1 := hbase.1.1.1.1
    have hwm_nn : (0 : Int) ≤ wm1 := hbase.1.1.1.2
    have hcirc : u1 * u1 + v1 * v1 ≤ (2 * wm1) * (2 * wm1) := hbase.1.1.2
    have hue_eq : ue1 = u1 - a1 := hbase.1.2
    have hve_eq : ve1 = v1 - b1 := hbase.2
    unfold checkITable at hIt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hIt
    have hI_sound := I_table_elem_sound hIt.1.1.1 hIt.1.1.2 hIt.1.2
    have hIt_rest := hIt.2
    have hr0_bd := hbd 0 (by simp)
    have hbd_rest : ∀ idx, idx < wps.length → 1 ≤ r0 + 1 + idx ∧ r0 + 1 + idx ≤ R_max_nat :=
      fun idx hidx => by have := hbd (idx + 1) (by simp; omega); omega
    have hLHS_split := psd_chain_LHS_split (n := n) A r0 wp1 wm1 wps wms
    rcases psd_chain_Fsq_bounds hn A hA_le nu twoA hsumTwoA hrep_id r0 with ⟨hFsq, hnu_ns, hsumNuRho_nn, hD_ns⟩
    have hSn_Ia := psd_chain_Sn_Ia hn (by omega) (by omega) hI_sound.1
    let cQi : Qi := ⟨(u1 : Rat) / (D_coeff_int : Rat), (v1 : Rat) / (D_coeff_int : Rat)⟩
    have hwm_bound : -(((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq) ≤ -Qi.dot cQi (F r0 * F r0) := by
      have hDpos : (0 : Rat) < (D_coeff_int : Rat) := intCast_pos (by decide)
      have hc_ns : cQi.normSq ≤ (((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat)) * (((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat)) := by
        unfold Qi.normSq cQi; simp only []
        have hcircR := Rat.intCast_le_intCast.mpr hcirc
        simp only [Rat.intCast_add, Rat.intCast_mul] at hcircR
        have hinv_sq : 0 ≤ ((D_coeff_int : Rat)⁻¹) * ((D_coeff_int : Rat)⁻¹) := rat_sq_nonneg _
        rw [Rat.div_def, Rat.div_def, Rat.div_def]
        have hmul := rat_mul_le_mul_of_nonneg_right hcircR hinv_sq; grind
      have hwm_r_nn : 0 ≤ ((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat) :=
        rat_div_nonneg (intCast_nonneg (by omega)) hDpos
      have hdot := Qi.dot_le_of_normSq hwm_r_nn (Qi.normSq_nonneg (F r0)) hc_ns (by rw [Qi.normSq_mul]; exact rat_le_refl _)
      grind
    rcases psd_chain_WG_splits (n := n) A nu rho z r0 0 0 ue1 ve1 [] [] ues ves with ⟨_, hG_split⟩
    let cEff : Qi := ⟨(ue1 : Rat) / (D_coeff_int : Rat), (ve1 : Rat) / (D_coeff_int : Rat)⟩
    have hdot_expand : -Qi.dot cEff (F r0 * F r0)
        = -2 * Qi.dot cEff (Qi.geomSum (Qi.smul rho (z.pow r0)) n)
          - Qi.dot cEff (sumRangeQi (fun m => Qi.smul (nu m : Rat) ((Qi.smul rho (z.pow r0)).pow m)) (2 * n + 1))
          + Qi.dot cEff (sumRangeQi (fun m => if m ≤ n then Qi.smul (twoA m : Rat) ((Qi.smul rho (z.pow r0)).pow m) else Qi.zero) (2 * n + 1)) := by
      rw [hFsq]; unfold Qi.dot Qi.smul
      rw [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im]; simp only []; grind
    rcases psd_chain_cEff_dots (n := n) (natCast_nonneg A.length) ue1 ve1 ir1 ii1
      (Qi.geomSum (Qi.smul rho (z.pow r0)) n)
      (sumRangeQi (fun m => if m ≤ n then Qi.smul (twoA m : Rat) ((Qi.smul rho (z.pow r0)).pow m) else Qi.zero) (2 * n + 1))
      hSn_Ia hD_ns with ⟨hSn_dot, hDn_dot⟩
    have hdiff_split : ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq
                     = ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq
                     - ((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq := by
      have heq : (2 * (wp1 - wm1) : Int) = 2 * wp1 - 2 * wm1 := by omega
      rw [heq, Rat.intCast_sub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    have hbi_eq : ((sumBI_lapInt (ue1 :: ues) (ve1 :: ves) (ir1 :: irs) (ii1 :: iis) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                = (((ue1 * ir1 + ve1 * ii1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                + ((sumBI_lapInt ues ves irs iis : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
      simp only [sumBI_lapInt, Rat.intCast_add, Rat.div_def]; grind
    have huv_eq : ((sumUvAbsInt (ue1 :: ues) (ve1 :: ves) : Rat) / (D_coeff_int : Rat))
                = (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat))
                + ((sumUvAbsInt ues ves : Rat) / (D_coeff_int : Rat)) := by
      simp only [sumUvAbsInt, Rat.intCast_add, Rat.div_def]; grind
    cases c1 with
    | none =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hconeChk
      have ha0 : a1 = 0 := hconeChk.1
      have hb0 : b1 = 0 := hconeChk.2
      have hcEff_eq : cEff = cQi := by
        apply Qi.ext <;> (unfold cEff cQi; simp only [hue_eq, hve_eq, ha0, hb0]; simp)
      have hih := ih (r0 + 1) wps wms us vs as bs ues ves irs iis ubs hrestChk hIt_rest hlenIr_rest hcones hbd_rest
      have hwp_bound := chain_wp_none_bound (n := n) hwp_nn (natCast_nonneg A.length) hsumNuRho_nn hFsq hSn_Ia hI_sound.2.1 hI_sound.2.2 hnu_ns hD_ns
      rw [← hcEff_eq] at hwm_bound
      have h2wp : (2 * (sumWpFreeInt (none :: cs) (wp1 :: wps) : Rat) / (D_coeff_int : Rat))
                = ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) + (2 * (sumWpFreeInt cs wps : Rat) / (D_coeff_int : Rat)) := by
        simp only [sumWpFreeInt, Rat.intCast_add, Rat.intCast_mul, Rat.div_def]
        have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c]; grind
      have hswI_sp : ((sumWpIabsInt (none :: cs) (wp1 :: wps) (ub1 :: ubs) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                   = (((wp1 * ub1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                   + ((sumWpIabsInt cs wps ubs : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
        simp only [sumWpIabsInt, Rat.intCast_add, Rat.intCast_mul, Rat.div_def]; grind
      rw [h2wp, hswI_sp, hbi_eq, huv_eq]
      exact chain_step_none_alg hLHS_split hdiff_split hwp_bound hwm_bound hdot_expand hSn_dot hDn_dot hG_split hih
    | some cd =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hconeChk
      unfold conesHold at hcones
      have hih := ih (r0 + 1) wps wms us vs as bs ues ves irs iis ubs hrestChk hIt_rest hlenIr_rest hcones.2 hbd_rest
      let aQi : Qi := ⟨(a1 : Rat) / (D_coeff_int : Rat), (b1 : Rat) / (D_coeff_int : Rat)⟩
      have hwp_cone : ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq ≤ Qi.dot aQi (F r0 * F r0) :=
        cone_wp_bound hconeChk.1.1.1.1.1.1 hconeChk.1.1.1.1.1.2 hconeChk.1.1.1.1.2 hconeChk.1.1.1.2
          hconeChk.1.1.2 hwp_nn hconeChk.1.2 hconeChk.2 hcones.1
      have hdot_sub : Qi.dot aQi (F r0 * F r0) - Qi.dot cQi (F r0 * F r0) = -Qi.dot cEff (F r0 * F r0) := by
        unfold Qi.dot aQi cQi cEff; simp only []
        rw [hue_eq, hve_eq, Rat.intCast_sub, Rat.intCast_sub]
        simp only [Rat.div_def]; grind
      have hsw_eq : sumWpFreeInt (some cd :: cs) (wp1 :: wps) = sumWpFreeInt cs wps := rfl
      have hswI_eq : sumWpIabsInt (some cd :: cs) (wp1 :: wps) (ub1 :: ubs) = sumWpIabsInt cs wps ubs := rfl
      rw [hsw_eq, hswI_eq, hbi_eq, huv_eq]
      exact chain_step_some_alg hLHS_split hdiff_split hwp_cone hwm_bound hdot_sub hdot_expand hSn_dot hDn_dot hG_split hih

theorem chain_psd_step_none_alg {lhs diff rest wp wm s1 w1 L0 dotC dotSn dotNu dotDn gTot gRest sRest wRest
    wpC swR sumNuRho k eps2 n wpI swIR bi1 biR uv1 uvR : Rat}
    (hLHS : lhs = diff + rest)
    (hdiff : diff = wp - wm)
    (hwp : wp ≤ wpC * (sumNuRho + k + eps2 * n) + 4 * n * wpI)
    (hwm : -wm ≤ s1 * (L0 * L0) + L0 * w1 - dotC)
    (hdot : -dotC = dotSn - dotNu + dotDn)
    (hSn : dotSn ≤ -2 * n * bi1 + eps2 * n * uv1)
    (hDn : dotDn ≤ k * uv1)
    (hG : gTot = dotNu + gRest)
    (hih : rest ≤ sRest * (L0 * L0) + L0 * wRest + swR * (sumNuRho + k + eps2 * n) + 4 * n * swIR - 2 * n * biR + (eps2 * n + k) * uvR - gRest) :
    lhs ≤ (s1 + sRest) * (L0 * L0) + L0 * (w1 + wRest) + (wpC + swR) * (sumNuRho + k + eps2 * n) + 4 * n * (wpI + swIR) - 2 * n * (bi1 + biR) + (eps2 * n + k) * (uv1 + uvR) - gTot := by
  grind

theorem chain_psd_step_some_alg {lhs diff rest wp wm s1 w1 L0 dotA dotC dotE dotSn dotNu dotDn gTot gRest sRest wRest
    swR sumNuRho k eps2 n swIR bi1 biR uv1 uvR : Rat}
    (hLHS : lhs = diff + rest)
    (hdiff : diff = wp - wm)
    (hwp : wp ≤ dotA)
    (hwm : -wm ≤ s1 * (L0 * L0) + L0 * w1 - dotC)
    (hsub : dotA - dotC = dotE)
    (hdot : dotE = dotSn - dotNu + dotDn)
    (hSn : dotSn ≤ -2 * n * bi1 + eps2 * n * uv1)
    (hDn : dotDn ≤ k * uv1)
    (hG : gTot = dotNu + gRest)
    (hih : rest ≤ sRest * (L0 * L0) + L0 * wRest + swR * (sumNuRho + k + eps2 * n) + 4 * n * swIR - 2 * n * biR + (eps2 * n + k) * uvR - gRest) :
    lhs ≤ (s1 + sRest) * (L0 * L0) + L0 * (w1 + wRest) + swR * (sumNuRho + k + eps2 * n) + 4 * n * swIR - 2 * n * (bi1 + biR) + (eps2 * n + k) * (uv1 + uvR) - gTot := by
  grind

theorem fourier_freq_chain_laplace_psd {n : Nat} (hn : 10000000 ≤ n) (A : List Nat)
    (hA_le : ∀ a ∈ A, a ≤ n)
    (nu twoA : Nat → Nat)
    (hsumTwoA : sumRangeNat twoA (2 * n + 1) ≤ A.length)
    (hrep_id : ∀ m ≤ 2 * n,
      (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat)
      = (if m ≤ n then (2 : Rat) else 0) + (nu m : Rat) - (if m ≤ n then (twoA m : Rat) else 0)) :
    let z := zetaN n
    let rho := rhoN n
    let F := fun r => sumListQi A (fun a => (Qi.smul rho (z.pow r)).pow a)
    let L0 := sumListRat A (fun a => ratPow rho a)
    let k := (A.length : Rat)
    let sumNuRho := sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1)
    ∀ (r0 : Nat) (cs : List (Option ConeData))
      (wps wms us vs srs ps qs as bs ues ves : List Int)
      (blks : List (Int × List (Int × List Int)))
      (irs iis ubs : List Int),
      checkCertLeafPsd r0 cs wps wms us vs srs ps qs as bs ues ves blks = true →
      checkITable r0 irs iis ubs = true →
      irs.length = wps.length →
      conesHold F r0 cs →
      (∀ idx, idx < wps.length → 1 ≤ r0 + idx ∧ r0 + idx ≤ R_max_nat) →
      (sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) wps wms)))
      ≤ ((sumListInt srs : Rat) / (D_coeff_int : Rat)) * (L0 * L0)
      + L0 * sumListRat A (fun a => ratPow rho a * funcGGo r0 (z.pow a) ps qs)
      + (2 * (sumWpFreeInt cs wps : Rat) / (D_coeff_int : Rat)) * (sumNuRho + k + ((2 : Rat) / 1000000) * (n : Rat))
      + 4 * (n : Rat) * ((sumWpIabsInt cs wps ubs : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
      - 2 * (n : Rat) * ((sumBI_lapInt ues ves irs iis : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
      + (((2 : Rat) / 1000000) * (n : Rat) + k) * ((sumUvAbsInt ues ves : Rat) / (D_coeff_int : Rat))
      - sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) ues ves) (2 * n + 1) := by
  intro z rho F L0 k sumNuRho r0 cs
  induction cs generalizing r0 with
  | nil =>
    intro wps wms us vs srs ps qs as bs ues ves blks irs iis ubs hchk _ _ _ _
    cases wps with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases wms with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases us with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases vs with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases srs with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases ps with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases qs with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases as with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases bs with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases ues with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases ves with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases blks with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    rcases psd_chain_nil_aux (n := n) A nu rho z r0 with ⟨hL, hW0, hR⟩
    rw [hL, hW0, hR]
    simp [sumListInt, sumWpFreeInt, sumWpIabsInt, sumBI_lapInt, sumUvAbsInt, Rat.div_def]; grind
  | cons c1 cs ih =>
    intro wps wms us vs srs ps qs as bs ues ves blks irs iis ubs hchk hIt hlenIr hcones hbd
    cases wps with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons wp1 wps =>
    cases wms with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons wm1 wms =>
    cases us with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons u1 us =>
    cases vs with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons v1 vs =>
    cases srs with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons s1 srs =>
    cases ps with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons p1 ps =>
    cases qs with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons q1 qs =>
    cases as with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons a1 as =>
    cases bs with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons b1 bs =>
    cases ues with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons ue1 ues =>
    cases ves with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons ve1 ves =>
    cases blks with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons blk1 blks =>
    rcases blk1 with ⟨D_Q, factors⟩
    cases irs with | nil => simp at hlenIr | cons ir1 irs =>
    cases iis with | nil => simp only [checkITable] at hIt; cases hIt | cons ii1 iis =>
    cases ubs with | nil => simp only [checkITable] at hIt; cases hIt | cons ub1 ubs =>
    have hlenIr_rest : irs.length = wps.length := by simp at hlenIr; exact hlenIr
    unfold checkCertLeafPsd at hchk
    simp only [Bool.and_eq_true] at hchk
    have hbase := hchk.1.1.1
    have hpsdChk := hchk.1.1.2
    have hconeChk := hchk.1.2
    have hrestChk := hchk.2
    simp only [decide_eq_true_eq] at hbase
    have hwp_nn : (0 : Int) ≤ wp1 := hbase.1.1.1.1
    have hue_eq : ue1 = u1 - a1 := hbase.1.2
    have hve_eq : ve1 = v1 - b1 := hbase.2
    unfold checkITable at hIt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hIt
    have hI_sound := I_table_elem_sound hIt.1.1.1 hIt.1.1.2 hIt.1.2
    have hIt_rest := hIt.2
    have hr0_bd := hbd 0 (by simp)
    have hbd_rest : ∀ idx, idx < wps.length → 1 ≤ r0 + 1 + idx ∧ r0 + 1 + idx ≤ R_max_nat :=
      fun idx hidx => by have := hbd (idx + 1) (by simp; omega); omega
    have hLHS_split := psd_chain_LHS_split (n := n) A r0 wp1 wm1 wps wms
    rcases psd_chain_Fsq_bounds hn A hA_le nu twoA hsumTwoA hrep_id r0 with ⟨hFsq, hnu_ns, hsumNuRho_nn, hD_ns⟩
    have hSn_Ia := psd_chain_Sn_Ia hn (by omega) (by omega) hI_sound.1
    let cQi : Qi := ⟨(u1 : Rat) / (D_coeff_int : Rat), (v1 : Rat) / (D_coeff_int : Rat)⟩
    have hwm_bound : -(((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq)
                   ≤ ((s1 : Rat) / (D_coeff_int : Rat)) * (L0 * L0)
                     + L0 * (((p1 : Rat) / (D_coeff_int : Rat)) * (F r0).re + ((q1 : Rat) / (D_coeff_int : Rat)) * (F r0).im)
                     - Qi.dot cQi (F r0 * F r0) :=
      psd3_wm_bound_congruence hpsdChk L0 (F r0)
    rcases psd_chain_WG_splits (n := n) A nu rho z r0 p1 q1 ue1 ve1 ps qs ues ves with ⟨hW_split, hG_split⟩
    let cEff : Qi := ⟨(ue1 : Rat) / (D_coeff_int : Rat), (ve1 : Rat) / (D_coeff_int : Rat)⟩
    have hdot_expand : -Qi.dot cEff (F r0 * F r0)
        = -2 * Qi.dot cEff (Qi.geomSum (Qi.smul rho (z.pow r0)) n)
          - Qi.dot cEff (sumRangeQi (fun m => Qi.smul (nu m : Rat) ((Qi.smul rho (z.pow r0)).pow m)) (2 * n + 1))
          + Qi.dot cEff (sumRangeQi (fun m => if m ≤ n then Qi.smul (twoA m : Rat) ((Qi.smul rho (z.pow r0)).pow m) else Qi.zero) (2 * n + 1)) := by
      rw [hFsq]; unfold Qi.dot Qi.smul
      rw [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im]; simp only []; grind
    rcases psd_chain_cEff_dots (n := n) (natCast_nonneg A.length) ue1 ve1 ir1 ii1
      (Qi.geomSum (Qi.smul rho (z.pow r0)) n)
      (sumRangeQi (fun m => if m ≤ n then Qi.smul (twoA m : Rat) ((Qi.smul rho (z.pow r0)).pow m) else Qi.zero) (2 * n + 1))
      hSn_Ia hD_ns with ⟨hSn_dot, hDn_dot⟩
    have hdiff_split : ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq
                     = ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq
                     - ((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq := by
      have heq : (2 * (wp1 - wm1) : Int) = 2 * wp1 - 2 * wm1 := by omega
      rw [heq, Rat.intCast_sub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    have hsr_eq : ((sumListInt (s1 :: srs) : Rat) / (D_coeff_int : Rat))
                = ((s1 : Rat) / (D_coeff_int : Rat)) + ((sumListInt srs : Rat) / (D_coeff_int : Rat)) := by
      simp only [sumListInt, Rat.intCast_add, Rat.div_def]; grind
    have hbi_eq : ((sumBI_lapInt (ue1 :: ues) (ve1 :: ves) (ir1 :: irs) (ii1 :: iis) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                = (((ue1 * ir1 + ve1 * ii1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                + ((sumBI_lapInt ues ves irs iis : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
      simp only [sumBI_lapInt, Rat.intCast_add, Rat.div_def]; grind
    have huv_eq : ((sumUvAbsInt (ue1 :: ues) (ve1 :: ves) : Rat) / (D_coeff_int : Rat))
                = (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat))
                + ((sumUvAbsInt ues ves : Rat) / (D_coeff_int : Rat)) := by
      simp only [sumUvAbsInt, Rat.intCast_add, Rat.div_def]; grind
    cases c1 with
    | none =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hconeChk
      have ha0 : a1 = 0 := hconeChk.1
      have hb0 : b1 = 0 := hconeChk.2
      have hcEff_eq : cEff = cQi := by
        apply Qi.ext <;> (unfold cEff cQi; simp only [hue_eq, hve_eq, ha0, hb0]; simp)
      have hih := ih (r0 + 1) wps wms us vs srs ps qs as bs ues ves blks irs iis ubs hrestChk hIt_rest hlenIr_rest hcones hbd_rest
      have hwp_bound := chain_wp_none_bound (n := n) hwp_nn (natCast_nonneg A.length) hsumNuRho_nn hFsq hSn_Ia hI_sound.2.1 hI_sound.2.2 hnu_ns hD_ns
      rw [← hcEff_eq] at hwm_bound
      have h2wp : (2 * (sumWpFreeInt (none :: cs) (wp1 :: wps) : Rat) / (D_coeff_int : Rat))
                = ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) + (2 * (sumWpFreeInt cs wps : Rat) / (D_coeff_int : Rat)) := by
        simp only [sumWpFreeInt, Rat.intCast_add, Rat.intCast_mul, Rat.div_def]
        have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c]; grind
      have hswI_sp : ((sumWpIabsInt (none :: cs) (wp1 :: wps) (ub1 :: ubs) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                   = (((wp1 * ub1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                   + ((sumWpIabsInt cs wps ubs : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
        simp only [sumWpIabsInt, Rat.intCast_add, Rat.intCast_mul, Rat.div_def]; grind
      rw [hsr_eq, hW_split, h2wp, hswI_sp, hbi_eq, huv_eq]
      exact chain_psd_step_none_alg hLHS_split hdiff_split hwp_bound hwm_bound hdot_expand hSn_dot hDn_dot hG_split hih
    | some cd =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hconeChk
      unfold conesHold at hcones
      have hih := ih (r0 + 1) wps wms us vs srs ps qs as bs ues ves blks irs iis ubs hrestChk hIt_rest hlenIr_rest hcones.2 hbd_rest
      let aQi : Qi := ⟨(a1 : Rat) / (D_coeff_int : Rat), (b1 : Rat) / (D_coeff_int : Rat)⟩
      have hwp_cone : ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq ≤ Qi.dot aQi (F r0 * F r0) :=
        cone_wp_bound hconeChk.1.1.1.1.1.1 hconeChk.1.1.1.1.1.2 hconeChk.1.1.1.1.2 hconeChk.1.1.1.2
          hconeChk.1.1.2 hwp_nn hconeChk.1.2 hconeChk.2 hcones.1
      have hdot_sub : Qi.dot aQi (F r0 * F r0) - Qi.dot cQi (F r0 * F r0) = -Qi.dot cEff (F r0 * F r0) := by
        unfold Qi.dot aQi cQi cEff; simp only []
        rw [hue_eq, hve_eq, Rat.intCast_sub, Rat.intCast_sub]
        simp only [Rat.div_def]; grind
      have hsw_eq : sumWpFreeInt (some cd :: cs) (wp1 :: wps) = sumWpFreeInt cs wps := rfl
      have hswI_eq : sumWpIabsInt (some cd :: cs) (wp1 :: wps) (ub1 :: ubs) = sumWpIabsInt cs wps ubs := rfl
      rw [hsr_eq, hW_split, hsw_eq, hswI_eq, hbi_eq, huv_eq]
      exact chain_psd_step_some_alg hLHS_split hdiff_split hwp_cone hwm_bound hdot_sub hdot_expand hSn_dot hDn_dot hG_split hih

theorem plain_comb_alg {w0 L0sq Krest rhs0 rhsRest : Rat}
    (hK : 0 ≤ w0 * L0sq + Krest)
    (hch : Krest ≤ rhsRest)
    (hL : w0 * L0sq ≤ w0 * rhs0) :
    0 ≤ w0 * rhs0 + rhsRest := by grind

theorem psd_comb_alg {w0 Wmax ss L0sq Krest Wterm rhs0 rhsRest : Rat}
    (hK : 0 ≤ w0 * L0sq + Krest)
    (hch : Krest ≤ ss * L0sq + Wterm + rhsRest)
    (hW : Wterm ≤ Wmax * L0sq)
    (hL : (w0 + Wmax + ss) * L0sq ≤ (w0 + Wmax + ss) * rhs0) :
    0 ≤ (w0 + Wmax + ss) * rhs0 + rhsRest := by grind

theorem assemble_laplace_ineq {w0eff Mfin I0 sw swI su BI n k sumNu sumNuRho Grest : Rat}
    (hcomb : 0 ≤ w0eff * (2 * (I0 + (1 : Rat) / 5000000) * n + sumNuRho)
                 + (2 * sw) * (sumNuRho + k + ((2 : Rat) / 1000000) * n) + 4 * n * swI - 2 * n * BI
                 + (((2 : Rat) / 1000000) * n + k) * su - Grest)
    (hG_env : (w0eff + 2 * sw) * sumNuRho - Grest ≤ Mfin * sumNu)
    (hmul_nu : Mfin * sumNu ≤ Mfin * (k * k + k - 2 * n)) :
    (2 * (Mfin - w0eff * I0 - 2 * swI + BI) - ((2 : Rat) / 5000000) * w0eff - ((4 : Rat) / 1000000) * sw - ((2 : Rat) / 1000000) * su) * n
    ≤ Mfin * (k * k) + (Mfin + 2 * sw + su) * k := by
  grind

theorem scale_1e14_laplace_alg {mFin w0eff I0 sw swI su bi n k : Rat}
    (h : (2 * (mFin / 1000000 - (w0eff / 1000000) * (I0 / 100000000) - 2 * (swI / (1000000 * 100000000)) + bi / (1000000 * 100000000))
          - ((2 : Rat) / 5000000) * (w0eff / 1000000) - ((4 : Rat) / 1000000) * (sw / 1000000) - ((2 : Rat) / 1000000) * (su / 1000000)) * n
         ≤ (mFin / 1000000) * (k * k) + (mFin / 1000000 + 2 * (sw / 1000000) + su / 1000000) * k) :
    (2 * (100000000 * mFin - w0eff * I0 - 2 * swI + bi) - 40 * w0eff - 400 * sw - 200 * su) * n
    ≤ (100000000 * mFin) * (k * k) + (100000000 * (mFin + 2 * sw + su)) * k := by
  have hm := Rat.mul_le_mul_of_nonneg_left h (by grind : (0 : Rat) ≤ 100000000000000)
  have hc6 := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
  have hc8 := Rat.mul_inv_cancel (100000000 : Rat) (by grind)
  have hc14 := Rat.mul_inv_cancel ((1000000 : Rat) * (100000000 : Rat)) (by grind)
  have hinv14 : ((1000000 : Rat) * (100000000 : Rat))⁻¹ = (1000000 : Rat)⁻¹ * (100000000 : Rat)⁻¹ := by grind
  have hc5m := Rat.mul_inv_cancel (5000000 : Rat) (by grind)
  simp only [Rat.div_def] at hm
  rw [hinv14] at hm
  grind

theorem paired_finite_int_close {A14 B14 C14 : Int} {n k : Nat}
    (hk : 4472 ≤ k)
    (hBpos : (0 : Int) < B14)
    (hA : 1000000 * A14 ≤ 422777 * B14)
    (hP : (1000000 * A14 - 422777 * B14) * 4472 + 1000000 * C14 ≤ 9780000 * B14)
    (hineq : (B14 : Rat) * (n : Rat) ≤ (A14 : Rat) * ((k : Rat) * (k : Rat)) + (C14 : Rat) * (k : Rat)) :
    1000000 * n ≤ 422777 * (k * k) + 9780000 * k := by
  have hineqZ : B14 * (n : Int) ≤ A14 * ((k : Int) * (k : Int)) + C14 * (k : Int) := by
    have hR : ((B14 * (n : Int) : Int) : Rat) ≤ ((A14 * ((k : Int) * (k : Int)) + C14 * (k : Int) : Int) : Rat) := by
      have hnc : ((n : Int) : Rat) = (n : Rat) := rfl
      have hkc : ((k : Int) : Rat) = (k : Rat) := rfl
      simp only [Rat.intCast_add, Rat.intCast_mul, hnc, hkc]; exact hineq
    exact Rat.intCast_le_intCast.mp hR
  have hgap_nn : (0 : Int) ≤ 422777 * B14 - 1000000 * A14 := by omega
  have hkZ : (4472 : Int) ≤ (k : Int) := Int.ofNat_le.mpr hk
  have hmul1 : (422777 * B14 - 1000000 * A14) * 4472 ≤ (422777 * B14 - 1000000 * A14) * (k : Int) :=
    Int.mul_le_mul_of_nonneg_left hkZ hgap_nn
  have hC_le : 1000000 * C14 ≤ 9780000 * B14 + (422777 * B14 - 1000000 * A14) * (k : Int) := by omega
  have hmul2 : (1000000 * C14) * (k : Int) ≤ (9780000 * B14 + (422777 * B14 - 1000000 * A14) * (k : Int)) * (k : Int) :=
    Int.mul_le_mul_of_nonneg_right hC_le (Int.natCast_nonneg k)
  have hexp : (9780000 * B14 + (422777 * B14 - 1000000 * A14) * (k : Int)) * (k : Int)
            = B14 * (422777 * ((k : Int) * (k : Int)) + 9780000 * (k : Int)) - 1000000 * A14 * ((k : Int) * (k : Int)) := by grind
  rw [hexp] at hmul2
  have hscaled : B14 * (1000000 * (n : Int)) ≤ B14 * (422777 * ((k : Int) * (k : Int)) + 9780000 * (k : Int)) := by
    have h100 := Int.mul_le_mul_of_nonneg_left hineqZ (by decide : (0 : Int) ≤ 1000000)
    grind
  have hcancel : 1000000 * (n : Int) ≤ 422777 * ((k : Int) * (k : Int)) + 9780000 * (k : Int) := by
    by_cases hcontra : 1000000 * (n : Int) ≤ 422777 * ((k : Int) * (k : Int)) + 9780000 * (k : Int)
    · exact hcontra
    · exfalso
      have hgt : 422777 * ((k : Int) * (k : Int)) + 9780000 * (k : Int) < 1000000 * (n : Int) := by omega
      have hm := Int.mul_lt_mul_of_pos_left hgt hBpos
      omega
  omega

theorem leaf_proves_paired_bound {n : Nat} (hn : 10000000 ≤ n)
    (A' : List Nat) (hA'_le : ∀ a ∈ A', a ≤ n) (hk_min : 4472 ≤ A'.length)
    (nu twoA : Nat → Nat)
    (hsum_twoA : sumRangeNat twoA (2 * n + 1) ≤ A'.length)
    (hrep_id : ∀ m ≤ 2 * n,
      (((A'.flatMap (fun a => A'.map (fun b => a + b))).count m : Nat) : Rat)
      = (if m ≤ n then (2 : Rat) else 0) + (nu m : Rat) - (if m ≤ n then (twoA m : Rat) else 0))
    (hsumNu_rat : ((sumRangeNat nu (2 * n + 1) : Nat) : Rat)
                  ≤ (A'.length : Rat) * (A'.length : Rat) + (A'.length : Rat) - 2 * (n : Rat))
    (cert : LeafCert) (hchk : checkLeaf cert = true)
    (hcones : conesHold (fun r => sumListQi A' (fun a => (Qi.smul (rhoN n) ((zetaN n).pow r)).pow a)) 1 cert.cones) :
    1000000 * n ≤ 422777 * (A'.length * A'.length) + 9780000 * A'.length := by
  unfold checkLeaf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw0effpos, hMbpos⟩, hdMnn⟩, hlenWp⟩, _⟩, hlenUe⟩, hlenVe⟩, hpsdCertOk⟩, hchkK⟩, hchkG⟩, hratChk⟩
  let kNat := A'.length
  let rho := rhoN n
  let w0eff_int := w0effInt cert
  let sw_int := sumWpFreeInt cert.cones cert.wp_num
  have hrho_nn : 0 ≤ rho := rhoN_nonneg (by omega)
  have hrho_le1 : rho ≤ 1 := rhoN_le_one (by omega)
  have hK_nn : 0 ≤ sumListRat A' (fun a => sumListRat A' (fun b => ratPow rho (a + b) * kernelK cert ((zetaN n).pow (if a ≥ b then a - b else b - a)))) := by
    apply sumListRat_nonneg; intro a ha
    apply sumListRat_nonneg; intro b hb
    have ha' := hA'_le a ha; have hb' := hA'_le b hb
    have hdiff_le : (if a ≥ b then a - b else b - a) ≤ n := by split <;> omega
    have hq1 := zetaN_pow_hex1 hn hdiff_le
    exact Rat.mul_nonneg (ratPow_nonneg hrho_nn (a + b)) (kernelK_nonneg cert hchkK (Qi.normSq_pow_one (zetaN_normSq n) _) (by grind))
  have hK_expand : sumListRat A' (fun a => sumListRat A' (fun b => ratPow rho (a + b) * kernelK cert ((zetaN n).pow (if a ≥ b then a - b else b - a))))
                 = w0Cert cert * sumListRat A' (fun a => sumListRat A' (fun b => ratPow rho (a + b)))
                 + sumListRat A' (fun a => sumListRat A' (fun b => ratPow rho (a + b) * kernelKGo 1 ((zetaN n).pow (if a ≥ b then a - b else b - a)) cert.wp_num cert.wm_num)) := by
    have h1 : ∀ a, sumListRat A' (fun b => ratPow rho (a + b) * kernelK cert ((zetaN n).pow (if a ≥ b then a - b else b - a)))
                 = w0Cert cert * sumListRat A' (fun b => ratPow rho (a + b))
                 + sumListRat A' (fun b => ratPow rho (a + b) * kernelKGo 1 ((zetaN n).pow (if a ≥ b then a - b else b - a)) cert.wp_num cert.wm_num) := by
      intro a; unfold kernelK
      have hfun : (fun b => ratPow rho (a + b) * (w0Cert cert + kernelKGo 1 ((zetaN n).pow (if a ≥ b then a - b else b - a)) cert.wp_num cert.wm_num))
                = (fun b => w0Cert cert * ratPow rho (a + b) + ratPow rho (a + b) * kernelKGo 1 ((zetaN n).pow (if a ≥ b then a - b else b - a)) cert.wp_num cert.wm_num) := by
        funext b; grind
      rw [hfun, sumListRat_add, sumListRat_mul_left]
    rw [show (fun a => sumListRat A' (fun b => ratPow rho (a + b) * kernelK cert ((zetaN n).pow (if a ≥ b then a - b else b - a))))
           = (fun a => w0Cert cert * sumListRat A' (fun b => ratPow rho (a + b))
                     + sumListRat A' (fun b => ratPow rho (a + b) * kernelKGo 1 ((zetaN n).pow (if a ≥ b then a - b else b - a)) cert.wp_num cert.wm_num)) from funext h1]
    rw [sumListRat_add, sumListRat_mul_left]
  have hw0eff_posR : 0 < (w0eff_int : Rat) / (D_wm_int : Rat) := rat_div_pos (intCast_pos hw0effpos) (intCast_pos (a := D_wm_int) (by decide))
  have hL0 := L0_sq_laplace_bound hn A' hA'_le nu twoA hrep_id
  have hlenIr : I_re_list.length = cert.wp_num.length := by
    have hIlen : I_re_list.length = R_max_nat := by decide
    omega
  have hcomb_K :
      0 ≤ ((w0eff_int : Rat) / (D_wm_int : Rat)) * (2 * ((I0_ub_int : Rat) / (D_I_int : Rat) + (1 : Rat) / 5000000) * (n : Rat)
                                                    + sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1))
        + (2 * (sw_int : Rat) / (D_coeff_int : Rat)) * (sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1) + (kNat : Rat) + ((2 : Rat) / 1000000) * (n : Rat))
        + 4 * (n : Rat) * ((sumWpIabsInt cert.cones cert.wp_num I_abs_ub_list : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
        - 2 * (n : Rat) * ((sumBI_lapInt cert.u_eff_num cert.v_eff_num I_re_list I_im_list : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
        + (((2 : Rat) / 1000000) * (n : Rat) + (kNat : Rat)) * ((sumUvAbsInt cert.u_eff_num cert.v_eff_num : Rat) / (D_coeff_int : Rat))
        - sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcG cert ((zetaN n).pow m)) (2 * n + 1) := by
    cases hpsd : cert.psd with
    | none =>
      rw [hpsd] at hpsdCertOk
      have hw0eff_eq : (w0eff_int : Rat) / (D_wm_int : Rat) = w0Cert cert := by
        unfold w0eff_int w0effInt w0Cert; rw [hpsd]
      have hchain := fourier_freq_chain_laplace hn A' hA'_le nu twoA hsum_twoA hrep_id
                       1 cert.cones cert.wp_num cert.wm_num cert.ur_num cert.vr_num cert.ar_num cert.br_num cert.u_eff_num cert.v_eff_num
                       I_re_list I_im_list I_abs_ub_list hpsdCertOk cert_ITable hlenIr hcones (fun idx hidx => by omega)
      rw [hK_expand] at hK_nn
      have hm := Rat.mul_le_mul_of_nonneg_left hL0 (by grind : 0 ≤ (w0eff_int : Rat) / (D_wm_int : Rat))
      rw [hw0eff_eq] at hm ⊢
      have hfin := plain_comb_alg hK_nn hchain hm
      have hassoc : ∀ u c d e f g : Rat, u + (c + d - e + f - g) = u + c + d - e + f - g := fun _ _ _ _ _ _ => by grind
      rw [hassoc] at hfin; exact hfin
    | some pd =>
      rw [hpsd] at hpsdCertOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpsdCertOk
      rcases hpsdCertOk with ⟨⟨⟨⟨_, hlenP⟩, hlenQ⟩, hcertPsd⟩, hchkW⟩
      have hchain := fourier_freq_chain_laplace_psd hn A' hA'_le nu twoA hsum_twoA hrep_id
                       1 cert.cones cert.wp_num cert.wm_num cert.ur_num cert.vr_num pd.sr_num pd.pr_num pd.qr_num
                       cert.ar_num cert.br_num cert.u_eff_num cert.v_eff_num pd.blocks
                       I_re_list I_im_list I_abs_ub_list hcertPsd cert_ITable hlenIr hcones (fun idx hidx => by omega)
      let L0 := sumListRat A' (fun a => ratPow rho a)
      have hL0_nn : 0 ≤ L0 := sumListRat_nonneg (fun a _ => ratPow_nonneg hrho_nn a)
      have hW_ub : L0 * sumListRat A' (fun a => ratPow rho a * funcGGo 1 ((zetaN n).pow a) pd.pr_num pd.qr_num)
                 ≤ WmaxCert pd * (L0 * L0) := by
        have hsum_le : sumListRat A' (fun a => ratPow rho a * funcGGo 1 ((zetaN n).pow a) pd.pr_num pd.qr_num)
                     ≤ sumListRat A' (fun a => ratPow rho a * WmaxCert pd) := by
          apply sumListRat_le; intro a ha
          exact Rat.mul_le_mul_of_nonneg_left
            (funcW_upper pd (by omega) hchkW (Qi.normSq_pow_one (zetaN_normSq n) a) (zetaN_pow_hex1_weight hn (hA'_le a ha)))
            (ratPow_nonneg hrho_nn a)
        have hmul_r : sumListRat A' (fun a => ratPow rho a * WmaxCert pd) = WmaxCert pd * L0 := by
          rw [show (fun a => ratPow rho a * WmaxCert pd) = (fun a => WmaxCert pd * ratPow rho a) from funext (fun _ => by grind)]
          exact sumListRat_mul_left _ A' _
        rw [hmul_r] at hsum_le
        have hm := Rat.mul_le_mul_of_nonneg_left hsum_le hL0_nn
        grind
      have hw0eff_eq : (w0eff_int : Rat) / (D_wm_int : Rat)
                     = w0Cert cert + WmaxCert pd + ((sumListInt pd.sr_num : Rat) / (D_coeff_int : Rat)) := by
        unfold w0eff_int w0effInt w0Cert WmaxCert; rw [hpsd]
        have hDeq : (D_coeff_int : Rat) = (D_wm_int : Rat) := rfl
        rw [hDeq]; simp only [Rat.intCast_add, Rat.div_def]; grind
      have hL0sq : sumListRat A' (fun a => sumListRat A' (fun b => ratPow rho (a + b))) = L0 * L0 := L0_sq_eq A' rho
      rw [hK_expand, hL0sq] at hK_nn
      rw [hL0sq] at hL0
      have hm := Rat.mul_le_mul_of_nonneg_left hL0 (by grind : 0 ≤ (w0eff_int : Rat) / (D_wm_int : Rat))
      rw [hw0eff_eq] at hm ⊢
      have hch' : sumListRat A' (fun a => sumListRat A' (fun b => ratPow rho (a + b) * kernelKGo 1 ((zetaN n).pow (if a ≥ b then a - b else b - a)) cert.wp_num cert.wm_num))
                ≤ ((sumListInt pd.sr_num : Rat) / (D_coeff_int : Rat)) * (L0 * L0)
                  + L0 * sumListRat A' (fun a => ratPow rho a * funcGGo 1 ((zetaN n).pow a) pd.pr_num pd.qr_num)
                  + ((2 * (sw_int : Rat) / (D_coeff_int : Rat)) * (sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1) + (kNat : Rat) + ((2 : Rat) / 1000000) * (n : Rat))
                    + 4 * (n : Rat) * ((sumWpIabsInt cert.cones cert.wp_num I_abs_ub_list : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                    - 2 * (n : Rat) * ((sumBI_lapInt cert.u_eff_num cert.v_eff_num I_re_list I_im_list : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                    + (((2 : Rat) / 1000000) * (n : Rat) + (kNat : Rat)) * ((sumUvAbsInt cert.u_eff_num cert.v_eff_num : Rat) / (D_coeff_int : Rat))
                    - sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcG cert ((zetaN n).pow m)) (2 * n + 1)) := by
        have hassoc : ∀ a b c d e f g : Rat, a + b + c + d - e + f - g = a + b + (c + d - e + f - g) := fun _ _ _ _ _ _ _ => by grind
        rw [← hassoc]; exact hchain
      have hfin := psd_comb_alg hK_nn hch' hW_ub hm
      have hassoc2 : ∀ u c d e f g : Rat, u + (c + d - e + f - g) = u + c + d - e + f - g := fun _ _ _ _ _ _ => by grind
      rw [hassoc2] at hfin; exact hfin
  have hMfin_eq : MFinCert cert = MBaseCert cert + deltaMCert cert := by
    unfold MFinCert MBaseCert deltaMCert D_Mbase_int D_wm_int
    have hc5 := Rat.mul_inv_cancel (100000 : Rat) (by grind)
    have hc6 := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.div_def]
    have h10 : ((10 : Int) : Rat) = 10 := rfl; rw [h10]; grind
  have hG_env : ((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) * sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1)
              - sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcG cert ((zetaN n).pow m)) (2 * n + 1)
              ≤ MFinCert cert * ((sumRangeNat nu (2 * n + 1) : Nat) : Rat) := by
    have hpt : ∀ m < 2 * n + 1,
        (nu m : Rat) * ratPow rho m * (((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) - funcG cert ((zetaN n).pow m))
        ≤ (nu m : Rat) * MFinCert cert := by
      intro m hm
      have hGlo := funcG_laplace_lower cert w0eff_int sw_int (by omega) (by unfold R_max_nat at hlenUe; omega) hchkG
                     (Qi.normSq_pow_one (zetaN_normSq n) m) (zetaN_pow_arc6_weight hn (by omega))
      have hE1 := rho_mul_funcE_le_one hn (m := m) (by omega)
      have hrm_nn := ratPow_nonneg hrho_nn m
      have hrm_le1 := ratPow_le_one hrho_nn hrho_le1 m
      have hMb_nn : 0 ≤ MBaseCert cert := rat_div_nonneg (intCast_nonneg (by omega)) (intCast_pos (a := D_Mbase_int) (by decide))
      have hdM_nn : 0 ≤ deltaMCert cert := rat_div_nonneg (intCast_nonneg hdMnn) (intCast_pos (a := D_wm_int) (by decide))
      have h1 := Rat.mul_le_mul_of_nonneg_left hGlo hrm_nn
      have h2 : ratPow rho m * (MBaseCert cert * funcE ((zetaN n).pow m) + deltaMCert cert) ≤ MBaseCert cert + deltaMCert cert := by
        have hm1 := Rat.mul_le_mul_of_nonneg_left hE1 hMb_nn
        have hm2 := rat_mul_le_mul_of_nonneg_right hrm_le1 hdM_nn
        grind
      rw [← hMfin_eq] at h2
      have h3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 h2) (natCast_nonneg (nu m))
      grind
    have hsum := sumRangeRat_le (2 * n + 1) hpt
    have hL_eq : sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * (((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) - funcG cert ((zetaN n).pow m))) (2 * n + 1)
               = ((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) * sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1)
                 - sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcG cert ((zetaN n).pow m)) (2 * n + 1) := by
      have hf : (fun m => (nu m : Rat) * ratPow rho m * (((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) - funcG cert ((zetaN n).pow m)))
              = (fun m => ((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) * ((nu m : Rat) * ratPow rho m)
                        + (-1) * ((nu m : Rat) * ratPow rho m * funcG cert ((zetaN n).pow m))) := by
        funext m; grind
      rw [hf, sumRangeRat_add, sumRangeRat_mul_left, sumRangeRat_mul_left]; grind
    have hR_eq : sumRangeRat (fun m => (nu m : Rat) * MFinCert cert) (2 * n + 1)
               = MFinCert cert * ((sumRangeNat nu (2 * n + 1) : Nat) : Rat) := by
      rw [sumRangeNat_cast, show (fun m => (nu m : Rat) * MFinCert cert) = (fun m => MFinCert cert * (nu m : Rat)) from funext (fun _ => by grind), sumRangeRat_mul_left]
    rw [hL_eq] at hsum; rw [hR_eq] at hsum; exact hsum
  have hMfin_nn : 0 ≤ MFinCert cert := rat_div_nonneg (intCast_nonneg (by omega)) (intCast_pos (a := D_wm_int) (by decide))
  have hmul_nu := Rat.mul_le_mul_of_nonneg_left hsumNu_rat hMfin_nn
  have h2sw : 2 * (sw_int : Rat) / (D_coeff_int : Rat) = 2 * ((sw_int : Rat) / (D_coeff_int : Rat)) := by
    simp only [Rat.div_def]; grind
  rw [h2sw] at hcomb_K
  have hass := assemble_laplace_ineq hcomb_K hG_env hmul_nu
  unfold MFinCert D_wm_int D_coeff_int D_I_int at hass
  have h1e6 : ((1000000 : Int) : Rat) = 1000000 := rfl
  have h1e8 : ((100000000 : Int) : Rat) = 100000000 := rfl
  rw [h1e6, h1e8] at hass
  have hsc14 := scale_1e14_laplace_alg hass
  unfold checkRatioPairedInt at hratChk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hratChk
  rcases hratChk with ⟨⟨hBpos, hA14⟩, hP14⟩
  have hsc14' : (((2 * (100000000 * (10 * cert.M_base_num + cert.delta_M_num) - w0eff_int * I0_ub_int -
                   2 * sumWpIabsInt cert.cones cert.wp_num I_abs_ub_list +
                   sumBI_lapInt cert.u_eff_num cert.v_eff_num I_re_list I_im_list) -
                   40 * w0eff_int - 400 * sw_int - 200 * sumUvAbsInt cert.u_eff_num cert.v_eff_num : Int) : Rat)) * (n : Rat)
              ≤ (((100000000 * (10 * cert.M_base_num + cert.delta_M_num) : Int) : Rat)) * ((kNat : Rat) * (kNat : Rat))
                + (((100000000 * ((10 * cert.M_base_num + cert.delta_M_num) + 2 * sw_int + sumUvAbsInt cert.u_eff_num cert.v_eff_num) : Int) : Rat)) * (kNat : Rat) := by
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]
    have c2 : ((2 : Int) : Rat) = 2 := rfl
    have c40 : ((40 : Int) : Rat) = 40 := rfl
    have c200 : ((200 : Int) : Rat) = 200 := rfl
    have c400 : ((400 : Int) : Rat) = 400 := rfl
    have c100m : ((100000000 : Int) : Rat) = 100000000 := rfl
    rw [c2, c40, c200, c400, c100m]
    dsimp only [w0eff_int, sw_int, kNat] at hsc14 ⊢
    simp only [Rat.intCast_add, Rat.intCast_mul] at hsc14
    exact hsc14
  exact paired_finite_int_close hk_min hBpos hA14 hP14 hsc14'

/-- Existence of a certified leaf witnessing a phase-cone tuple `cs`. -/
def ValidLeafCones (cs : List (Option ConeData)) : Prop :=
  ∃ cert : LeafCert, cert.cones = cs ∧ checkLeaf cert = true

/-- Inductive Pythagorean phase-cone partition tree covering `(ℚ(i))^R`. -/
inductive ConeTree where
  | leaf (cones : List (Option ConeData))
  | split4 (idx : Nat) (c0 c1 c2 c3 : ConeTree)
  | split4Rot (idx : Nat) (c0 c1 c2 c3 : ConeTree)
  | bisect (idx : Nat) (mx my md : Int) (cL cR : ConeTree)

def getConeAt : List (Option ConeData) → Nat → Option (Option ConeData)
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: cs, i + 1 => getConeAt cs i

def setConeAt : List (Option ConeData) → Nat → Option ConeData → List (Option ConeData)
  | [], _, _ => []
  | _ :: cs, 0, v => v :: cs
  | c :: cs, i + 1, v => c :: setConeAt cs i v

def checkTreeShape : ConeTree → List (Option ConeData) → Bool
  | .leaf cones, cur => decide (cones = cur)
  | .split4 idx c0 c1 c2 c3, cur =>
    match getConeAt cur idx with
    | some none =>
      checkTreeShape c0 (setConeAt cur idx (some ⟨1, 0, 1, 0, 1, 1⟩)) &&
      checkTreeShape c1 (setConeAt cur idx (some ⟨0, 1, 1, -1, 0, 1⟩)) &&
      checkTreeShape c2 (setConeAt cur idx (some ⟨-1, 0, 1, 0, -1, 1⟩)) &&
      checkTreeShape c3 (setConeAt cur idx (some ⟨0, -1, 1, 1, 0, 1⟩))
    | _ => false
  | .split4Rot idx c0 c1 c2 c3, cur =>
    match getConeAt cur idx with
    | some none =>
      checkTreeShape c0 (setConeAt cur idx (some ⟨21, 20, 29, -20, 21, 29⟩)) &&
      checkTreeShape c1 (setConeAt cur idx (some ⟨-20, 21, 29, -21, -20, 29⟩)) &&
      checkTreeShape c2 (setConeAt cur idx (some ⟨-21, -20, 29, 20, -21, 29⟩)) &&
      checkTreeShape c3 (setConeAt cur idx (some ⟨20, -21, 29, 21, 20, 29⟩))
    | _ => false
  | .bisect idx mx my md cL cR, cur =>
    match getConeAt cur idx with
    | some (some cd) =>
      checkTreeShape cL (setConeAt cur idx (some ⟨cd.x1, cd.y1, cd.d1, mx, my, md⟩)) &&
      checkTreeShape cR (setConeAt cur idx (some ⟨mx, my, md, cd.x2, cd.y2, cd.d2⟩))
    | _ => false

def allLeavesValid : ConeTree → Prop
  | .leaf cones => ValidLeafCones cones
  | .split4 _ c0 c1 c2 c3 => allLeavesValid c0 ∧ allLeavesValid c1 ∧ allLeavesValid c2 ∧ allLeavesValid c3
  | .split4Rot _ c0 c1 c2 c3 => allLeavesValid c0 ∧ allLeavesValid c1 ∧ allLeavesValid c2 ∧ allLeavesValid c3
  | .bisect _ _ _ _ cL cR => allLeavesValid cL ∧ allLeavesValid cR

theorem conesHold_get_some (F : Nat → Qi) :
    ∀ (cur : List (Option ConeData)) (r0 idx : Nat) (cd : ConeData),
      conesHold F r0 cur →
      getConeAt cur idx = some (some cd) →
      inCone cd.x1 cd.y1 cd.x2 cd.y2 (F (r0 + idx) * F (r0 + idx))
  | [], _, _, _, _, hget => by simp [getConeAt] at hget
  | none :: _, _, 0, _, _, hget => by simp [getConeAt] at hget
  | some cd' :: _, r0, 0, cd, hch, hget => by
    simp [getConeAt] at hget; subst hget
    rw [Nat.add_zero]; exact hch.1
  | none :: cs, r0, idx + 1, cd, hch, hget => by
    have ih := conesHold_get_some F cs (r0 + 1) idx cd hch hget
    have heq : r0 + 1 + idx = r0 + (idx + 1) := by omega
    rw [heq] at ih; exact ih
  | some _ :: cs, r0, idx + 1, cd, hch, hget => by
    have ih := conesHold_get_some F cs (r0 + 1) idx cd hch.2 hget
    have heq : r0 + 1 + idx = r0 + (idx + 1) := by omega
    rw [heq] at ih; exact ih

theorem conesHold_set_some (F : Nat → Qi) :
    ∀ (cur : List (Option ConeData)) (r0 idx : Nat) (cd : ConeData),
      conesHold F r0 cur →
      inCone cd.x1 cd.y1 cd.x2 cd.y2 (F (r0 + idx) * F (r0 + idx)) →
      conesHold F r0 (setConeAt cur idx (some cd))
  | [], _, _, _, hch, _ => hch
  | none :: cs, r0, 0, cd, hch, hin => by
    rw [Nat.add_zero] at hin; exact ⟨hin, hch⟩
  | some _ :: cs, r0, 0, cd, hch, hin => by
    rw [Nat.add_zero] at hin; exact ⟨hin, hch.2⟩
  | none :: cs, r0, idx + 1, cd, hch, hin => by
    have heq : r0 + (idx + 1) = r0 + 1 + idx := by omega
    rw [heq] at hin
    exact conesHold_set_some F cs (r0 + 1) idx cd hch hin
  | some _ :: cs, r0, idx + 1, cd, hch, hin => by
    have heq : r0 + (idx + 1) = r0 + 1 + idx := by omega
    rw [heq] at hin
    exact ⟨hch.1, conesHold_set_some F cs (r0 + 1) idx cd hch.2 hin⟩

theorem conesHold_replicate_none (F : Nat → Qi) : ∀ (k r0 : Nat), conesHold F r0 (List.replicate k none)
  | 0, _ => trivial
  | k + 1, r0 => conesHold_replicate_none F k (r0 + 1)

theorem coneTree_covers_go (F : Nat → Qi) :
    ∀ (t : ConeTree) (cur : List (Option ConeData)),
      checkTreeShape t cur = true →
      allLeavesValid t →
      conesHold F 1 cur →
      ∃ cert : LeafCert, checkLeaf cert = true ∧ conesHold F 1 cert.cones
  | .leaf cones, cur, hsh, hval, hcur => by
    simp only [checkTreeShape, decide_eq_true_eq] at hsh
    subst hsh
    rcases hval with ⟨cert, hce, hchk⟩
    rw [← hce] at hcur
    exact ⟨cert, hchk, hcur⟩
  | .split4 idx c0 c1 c2 c3, cur, hsh, hval, hcur => by
    unfold checkTreeShape at hsh
    cases hget : getConeAt cur idx with
    | none => rw [hget] at hsh; cases hsh
    | some oc =>
      cases oc with
      | some _ => rw [hget] at hsh; cases hsh
      | none =>
        rw [hget] at hsh
        simp only [Bool.and_eq_true] at hsh
        rcases hsh with ⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩
        rcases hval with ⟨hv0, hv1, hv2, hv3⟩
        rcases split4_cases (F (1 + idx) * F (1 + idx)) with h0 | h1 | h2 | h3
        · exact coneTree_covers_go F c0 _ hs0 hv0 (conesHold_set_some F cur 1 idx _ hcur h0)
        · exact coneTree_covers_go F c1 _ hs1 hv1 (conesHold_set_some F cur 1 idx _ hcur h1)
        · exact coneTree_covers_go F c2 _ hs2 hv2 (conesHold_set_some F cur 1 idx _ hcur h2)
        · exact coneTree_covers_go F c3 _ hs3 hv3 (conesHold_set_some F cur 1 idx _ hcur h3)
  | .split4Rot idx c0 c1 c2 c3, cur, hsh, hval, hcur => by
    unfold checkTreeShape at hsh
    cases hget : getConeAt cur idx with
    | none => rw [hget] at hsh; cases hsh
    | some oc =>
      cases oc with
      | some _ => rw [hget] at hsh; cases hsh
      | none =>
        rw [hget] at hsh
        simp only [Bool.and_eq_true] at hsh
        rcases hsh with ⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩
        rcases hval with ⟨hv0, hv1, hv2, hv3⟩
        rcases split4_rot_cases (F (1 + idx) * F (1 + idx)) with h0 | h1 | h2 | h3
        · exact coneTree_covers_go F c0 _ hs0 hv0 (conesHold_set_some F cur 1 idx _ hcur h0)
        · exact coneTree_covers_go F c1 _ hs1 hv1 (conesHold_set_some F cur 1 idx _ hcur h1)
        · exact coneTree_covers_go F c2 _ hs2 hv2 (conesHold_set_some F cur 1 idx _ hcur h2)
        · exact coneTree_covers_go F c3 _ hs3 hv3 (conesHold_set_some F cur 1 idx _ hcur h3)
  | .bisect idx mx my md cL cR, cur, hsh, hval, hcur => by
    unfold checkTreeShape at hsh
    cases hget : getConeAt cur idx with
    | none => rw [hget] at hsh; cases hsh
    | some oc =>
      cases oc with
      | none => rw [hget] at hsh; cases hsh
      | some cd =>
        rw [hget] at hsh
        simp only [Bool.and_eq_true] at hsh
        have hin := conesHold_get_some F cur 1 idx cd hcur hget
        rcases bisect_cases mx my hin with hL | hR
        · exact coneTree_covers_go F cL _ hsh.1 hval.1 (conesHold_set_some F cur 1 idx _ hcur hL)
        · exact coneTree_covers_go F cR _ hsh.2 hval.2 (conesHold_set_some F cur 1 idx _ hcur hR)

theorem coneTree_covers (F : Nat → Qi) (t : ConeTree)
    (hsh : checkTreeShape t (List.replicate R_max_nat none) = true)
    (hval : allLeavesValid t) :
    ∃ cert : LeafCert, checkLeaf cert = true ∧ conesHold F 1 cert.cones :=
  coneTree_covers_go F t (List.replicate R_max_nat none) hsh hval (conesHold_replicate_none F R_max_nat 1)

theorem erdos791_laplace_sdp_list (t : ConeTree)
    (hsh : checkTreeShape t (List.replicate R_max_nat none) = true)
    (hval : allLeavesValid t)
    {n : Nat} (hn : 10000000 ≤ n) (A : List Nat) (hnd : A.Nodup)
    (hcov : ∀ m : Nat, m ≤ n → ∃ a ∈ A, ∃ b ∈ A, a + b = m) :
    1000000 * n ≤ 422777 * (A.length * A.length) + 9780000 * A.length := by
  let A' := A.filter (fun a => decide (a ≤ n))
  have hnd' : A'.Nodup := hnd.filter _
  have hlen_le : A'.length ≤ A.length := List.length_filter_le _ _
  have hA'_le : ∀ a ∈ A', a ≤ n := by
    intro a ha; exact decide_eq_true_eq.mp (List.mem_filter.mp ha).2
  have hcov' : ∀ m : Nat, m ≤ n → ∃ a ∈ A', ∃ b ∈ A', a + b = m := by
    intro m hm
    rcases hcov m hm with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true (by omega)⟩,
           b, List.mem_filter.mpr ⟨hb, decide_eq_true (by omega)⟩, hab⟩
  let kNat := A'.length
  let repCount := fun m => (A'.flatMap (fun a => A'.map (fun b => a + b))).count m
  let twoA := fun m => if decide (m ≤ n) && A'.any (fun a => decide (2 * a = m)) then 1 else 0
  let nu := fun m => if m ≤ n then repCount m + twoA m - 2 else repCount m
  have hsum_rep : sumRangeNat repCount (2 * n + 1) = kNat * kNat := by
    have hfm_bd : ∀ x ∈ A'.flatMap (fun a => A'.map (fun b => a + b)), x < 2 * n + 1 := by
      intro x hx
      rcases List.mem_flatMap.mp hx with ⟨a, ha, hmb⟩
      rcases List.mem_map.mp hmb with ⟨b, hb, _⟩
      have := hA'_le a ha; have := hA'_le b hb; omega
    have hhist := histogram_sumRangeNat (2 * n + 1) (A'.flatMap (fun a => A'.map (fun b => a + b))) hfm_bd
    have hlen_fm : (A'.flatMap (fun a => A'.map (fun b => a + b))).length = kNat * kNat := by
      have hgo : ∀ L : List Nat, (L.flatMap (fun a => A'.map (fun b => a + b))).length = L.length * A'.length := by
        intro L; induction L with
        | nil => simp
        | cons _ _ ih => simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
      exact hgo A'
    rw [hlen_fm] at hhist; exact hhist
  have hsum_twoA : sumRangeNat twoA (2 * n + 1) ≤ kNat := by
    have hmap_bd : ∀ x ∈ A'.map (fun a => 2 * a), x < 2 * n + 1 := by
      intro x hx; rcases List.mem_map.mp hx with ⟨a, ha, _⟩; have := hA'_le a ha; omega
    have hhist := histogram_sumRangeNat (2 * n + 1) (A'.map (fun a => 2 * a)) hmap_bd
    have hle_pt : ∀ m, twoA m ≤ (A'.map (fun a => 2 * a)).count m := by
      intro m; unfold twoA
      by_cases hc : (decide (m ≤ n) && A'.any (fun a => decide (2 * a = m))) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
        rcases hc.2 with ⟨a, ha, h2a⟩
        exact count_ge_one_of_mem (List.mem_map.mpr ⟨a, ha, h2a⟩)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; omega
    have hsum_le : ∀ N, sumRangeNat twoA N ≤ sumRangeNat (fun m => (A'.map (fun a => 2 * a)).count m) N := by
      intro N; induction N with
      | zero => simp [sumRangeNat]
      | succ N' _ => simp only [sumRangeNat]; have := hle_pt N'; omega
    have h1 := hsum_le (2 * n + 1); rw [hhist, List.length_map] at h1; exact h1
  have hge2 : ∀ m ≤ n, 2 ≤ repCount m + twoA m := by
    intro m hm; rcases hcov' m hm with ⟨a, ha, b, hb, hab⟩
    by_cases heq : a = b
    · subst heq
      have h1 : 1 ≤ repCount m := count_ge_one_of_mem (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨a, ha, hab⟩⟩)
      have h2 : twoA m = 1 := by
        unfold twoA
        have hcond : (decide (m ≤ n) && A'.any (fun x => decide (2 * x = m))) = true := by
          simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]; exact ⟨hm, ⟨a, ha, by omega⟩⟩
        simp [hcond]
      omega
    · have h2 : 2 ≤ repCount m := count_flatMap_add_ge_two hnd' ha hb heq hab; omega
  have hrep_id : ∀ m ≤ 2 * n,
      ((repCount m : Nat) : Rat)
      = (if m ≤ n then (2 : Rat) else 0) + (nu m : Rat) - (if m ≤ n then (twoA m : Rat) else 0) := by
    intro m _
    by_cases hmn : m ≤ n
    · simp only [hmn, ↓reduceIte, nu]
      have h2 := hge2 m hmn
      have hnat : repCount m + twoA m = 2 + (repCount m + twoA m - 2) := by omega
      have hrat : ((repCount m + twoA m : Nat) : Rat) = ((2 + (repCount m + twoA m - 2) : Nat) : Rat) := congrArg (fun x : Nat => (x : Rat)) hnat
      rw [natCast_add_rat, natCast_add_rat] at hrat
      have h2c : ((2 : Nat) : Rat) = (2 : Rat) := rfl; rw [h2c] at hrat; grind
    · simp only [hmn, ↓reduceIte, nu]; grind
  have hsumNu_nat : sumRangeNat nu (2 * n + 1) + 2 * (n + 1) = kNat * kNat + sumRangeNat twoA (2 * n + 1) := by
    have hpt : ∀ m, nu m + (if m ≤ n then 2 else 0) = repCount m + twoA m := by
      intro m
      by_cases hmn : m ≤ n
      · simp only [nu, hmn, ↓reduceIte]; have := hge2 m hmn; omega
      · have htwo0 : twoA m = 0 := by unfold twoA; simp [decide_eq_false hmn]
        simp only [nu, hmn, ↓reduceIte, htwo0]
    have hsum_add : ∀ (f g : Nat → Nat) (N : Nat),
        sumRangeNat (fun m => f m + g m) N = sumRangeNat f N + sumRangeNat g N := by
      intro f g N; induction N with
      | zero => rfl
      | succ _ ihN => simp only [sumRangeNat, ihN]; omega
    have h1 : sumRangeNat (fun m => nu m + if m ≤ n then 2 else 0) (2 * n + 1)
            = sumRangeNat (fun m => repCount m + twoA m) (2 * n + 1) := by
      rw [show (fun m => nu m + if m ≤ n then 2 else 0) = (fun m => repCount m + twoA m) from funext hpt]
    rw [hsum_add, hsum_add, hsum_rep] at h1
    have h2sum : sumRangeNat (fun m => if m ≤ n then 2 else 0) (2 * n + 1) = 2 * (n + 1) := by
      have hlo : ∀ j, j ≤ n + 1 → sumRangeNat (fun m => if m ≤ n then 2 else 0) j = 2 * j := by
        intro j hj; induction j with
        | zero => rfl
        | succ j' ihj =>
          simp only [sumRangeNat, ihj (by omega)]
          have hle : j' ≤ n := by omega
          simp [hle]; omega
      have hhi : ∀ c, sumRangeNat (fun m => if m ≤ n then 2 else 0) (n + 1 + c) = 2 * (n + 1) := by
        intro c; induction c with
        | zero => simpa using hlo (n + 1) (Nat.le_refl _)
        | succ c' ihc =>
          have hs : n + 1 + (c' + 1) = (n + 1 + c') + 1 := by omega
          rw [hs, sumRangeNat, ihc]
          have hgt : ¬(n + 1 + c' ≤ n) := by omega
          simp [hgt]
      have heq : 2 * n + 1 = n + 1 + n := by omega
      rw [heq]; exact hhi n
    rw [h2sum] at h1; exact h1
  have hk_min : 4472 ≤ kNat := by
    by_cases hle : 4472 ≤ kNat
    · exact hle
    · exfalso
      have hk4471 : kNat ≤ 4471 := by omega
      have hsq : kNat * kNat ≤ 4471 * 4471 := Nat.mul_le_mul hk4471 hk4471
      omega
  have hsumNu_rat : ((sumRangeNat nu (2 * n + 1) : Nat) : Rat)
                  ≤ (kNat : Rat) * (kNat : Rat) + (kNat : Rat) - 2 * (n : Rat) := by
    have hleN : sumRangeNat nu (2 * n + 1) + 2 * n ≤ kNat * kNat + kNat := by omega
    have hleR := natCast_le_natCast hleN
    rw [natCast_add_rat, natCast_add_rat, natCast_mul_rat, natCast_mul_rat] at hleR
    have h2c : ((2 : Nat) : Rat) = (2 : Rat) := rfl; rw [h2c] at hleR; grind
  let F := fun r => sumListQi A' (fun a => (Qi.smul (rhoN n) ((zetaN n).pow r)).pow a)
  rcases coneTree_covers F t hsh hval with ⟨cert, hchk, hcones⟩
  have hfin := leaf_proves_paired_bound hn A' hA'_le hk_min nu twoA hsum_twoA hrep_id hsumNu_rat cert hchk hcones
  have hmul_le : A'.length * A'.length ≤ A.length * A.length := Nat.mul_le_mul hlen_le hlen_le
  omega

end Erdos791.LaplaceSdp
