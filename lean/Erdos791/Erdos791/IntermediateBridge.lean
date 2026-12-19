import Erdos791.Basic
import Erdos791.IntervalMath

/-!
# Multi-Frequency Midpoint-Convexity Fourier Bridge for Intermediate Cardinalities

This module formalizes the unconditional all-`k` intermediate-regime upper bound for nonnegative
finite additive 2-bases `A ⊆ {0, ..., n}` (`isAdd2Basis A n`, `k = A.card`):
`5000 * (n + 1) < 2241 * A.card ^ 2 + 8500 * A.card`
(equivalently `n + 1 < 0.4482 * k^2 + 1.7 * k` for all `k ≥ 1`, strictly sharpening the
17-frequency `0.4484 * k^2 + 2 * k` derivation).

Mathematical architecture:
1. Universal Taylor remainder bounds for `Real.cos` and `Real.sin` established by Cauchy
   Mean-Value Theorem induction, yielding self-contained `10^{-15}`-precision enclosures of `Real.pi`
   and rational-`π` trigonometric values without external axioms or unverified code paths.
2. Adaptive dyadic chord-pruned interval verification at scale `S = 10^{15}` with norm-contracting
   2D disk-rotation stepping over the 20-frequency rational-`π` dual certificate, proving
   `F_0(u) > 0` on `[-1, 1]` and `G_s(y) < -(7396 / 10000) * (s - 2241 / 2500)` on `[0, 2]`
   for all `s ∈ [2241 / 2500, 1]`.
3. Closed-form geometric telescoping identity bounding the discrepancy between the `N = n + 1`
   target cell midpoints and the continuous Fourier moments `U_j` by `θ_j^2 / (24 * N^2)`.
4. Quarter-shifted empirical Fourier expectation and unordered-pair mixture decomposition yielding
   a contradiction for all `k ≥ 24`, combined with elementary pair-counting for `1 ≤ k ≤ 23`.
-/

namespace Erdos791

open scoped BigOperators

/-! ### Section 1: Exported Constants, Certificate Specification, and Kernel Primitives -/

/-- Denominator `5000` of the certified intermediate quadratic coefficient `2241 / 5000 = 0.4482`. -/
def DEN_mid : ℕ := 5000

/-- Numerator `2241` of the certified intermediate quadratic coefficient `2241 / 5000 = 0.4482`. -/
def NUM_mid : ℕ := 2241

/-- Scaled linear coefficient `8500` (`8500 / 5000 = 17 / 10 = 1.7`). -/
def D_mid : ℕ := 8500

section CertificateKernel

def S15 : Int := 1000000000000000
def S18 : Int := 1000000000000000000
def PI15 : Int := 3141592653589793
def M6 : Int := 1000000
def A0_INT : Int := 100925
def T_NUM : Int := 2241
def T_DEN : Int := 2500
def D_MESH : Nat := 2048
def W2_CAP : Int := 229
def W2_SCALE_DEN : Int := 705600 -- (7 * 120)^2

structure FreqSpec where
  p : Nat
  q : Nat
  a : Int
  phase : Option (Int × Int)

def bridgeFreqs : List FreqSpec := [
  ⟨17, 10, 572308, none⟩,
  ⟨39, 10, 178702, none⟩,
  ⟨71, 12, 86029, none⟩,
  ⟨95, 12, 39024, none⟩,
  ⟨10, 1, 12819, none⟩,
  ⟨9, 4, 4749, none⟩,
  ⟨487, 40, 2953, none⟩,
  ⟨91, 40, 2523, none⟩,
  ⟨29, 20, 548036, some (-286731, 467042)⟩,
  ⟨61, 20, 184604, some (27664, 182519)⟩,
  ⟨49, 10, 122721, some (43583, 114721)⟩,
  ⟨167, 24, 48436, some (12507, 46793)⟩,
  ⟨11, 20, 44672, some (24695, 37225)⟩,
  ⟨9, 1, 19866, some (3447, 19564)⟩,
  ⟨123, 40, 9329, some (1078, 9266)⟩,
  ⟨83, 12, 11988, some (3963, 11314)⟩,
  ⟨133, 12, 6101, some (-687, 6062)⟩,
  ⟨361, 40, 2594, some (319, 2574)⟩,
  ⟨59, 12, 576, some (191, 543)⟩,
  ⟨517, 40, 1045, some (-1, 1044)⟩
]

@[inline] def iBle : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.ble a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc a, Int.negSucc b => Nat.ble b a

@[inline] def iBlt (a b : Int) : Bool := iBle (Int.add a 1) b
@[inline] def iMin (a b : Int) : Int := if iBle a b then a else b
@[inline] def iMax (a b : Int) : Int := if iBle a b then b else a
@[inline] def fDiv (p d : Int) : Int := Int.ediv p d
@[inline] def cDiv (p d : Int) : Int := Int.ediv (Int.sub (Int.add p d) 1) d

def intPow (x : Int) (n : Nat) : Int :=
  let mag : Int := Int.ofNat (Nat.pow x.natAbs n)
  if iBlt x 0 && Nat.beq (Nat.mod n 2) 1 then Int.neg mag else mag

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.mul (Nat.succ n) (natFact n)

def listGetOpt {α : Type} : List α → Nat → Option α
  | a :: _, 0 => some a
  | _ :: as, n + 1 => listGetOpt as n
  | [], _ => none

def cosPolyTermScaled (scaleNat : Nat) (x : Int) : Nat → Int
  | 0 => Int.ofNat scaleNat
  | k + 1 =>
    let m := Nat.mul 2 (Nat.succ k)
    let num0 : Int := intPow x m
    let num : Int := if Nat.beq (Nat.mod (Nat.succ k) 2) 0 then num0 else Int.neg num0
    let den : Int := Int.mul (Int.ofNat (natFact m))
      (Int.ofNat (Nat.pow scaleNat (Nat.add (Nat.mul 2 k) 1)))
    fDiv num den

def sinPolyTermScaled (scaleNat : Nat) (x : Int) (k : Nat) : Int :=
  let m := Nat.add (Nat.mul 2 k) 1
  let num0 : Int := intPow x m
  let num : Int := if Nat.beq (Nat.mod k 2) 0 then num0 else Int.neg num0
  let den : Int := Int.mul (Int.ofNat (natFact m))
    (Int.ofNat (Nat.pow scaleNat (Nat.mul 2 k)))
  fDiv num den

def sumTerms (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => Int.add (sumTerms f n) (f n)

def trigIV15 (p q : Nat) : IV × IV :=
  let qI : Int := Int.ofNat q
  let pI : Int := Int.ofNat p
  let pRed : Int := Int.sub (Int.emod (Int.add pI qI) (Int.mul 2 qI)) qI
  let x : Int := fDiv (Int.mul PI15 pRed) qI
  let c0 : Int := sumTerms (cosPolyTermScaled 1000000000000000 x) 14
  let s0 : Int := sumTerms (sinPolyTermScaled 1000000000000000 x) 14
  ((Int.sub c0 4, Int.add c0 18), (Int.sub s0 4, Int.add s0 18))

def quotientIV15 (u : IV) (p q : Nat) : IV :=
  let qS : Int := Int.mul S15 (Int.ofNat q)
  let pI : Int := Int.ofNat p
  let d0 : Int := Int.mul PI15 pI
  let d1 : Int := Int.mul (Int.add PI15 1) pI
  let u1q := Int.mul u.1 qS
  let u2q := Int.mul u.2 qS
  let lo := iMin (iMin (fDiv u1q d0) (fDiv u1q d1)) (iMin (fDiv u2q d0) (fDiv u2q d1))
  let hi := iMax (iMax (cDiv u1q d0) (cDiv u1q d1)) (iMax (cDiv u2q d0) (cDiv u2q d1))
  (lo, hi)

def uniformIV15 (p q : Nat) : IV × IV :=
  let (c, s) := trigIV15 p q
  (quotientIV15 s p q, quotientIV15 (Int.sub S15 c.2, Int.sub S15 c.1) p q)

def mixIV15 (u v : IV) (aNum bDen : Int) : IV :=
  let bSubA := Int.sub bDen aNum
  (fDiv (Int.add (Int.mul u.1 aNum) (Int.mul v.1 bSubA)) bDen,
   cDiv (Int.add (Int.mul u.2 aNum) (Int.mul v.2 bSubA)) bDen)

def newtonSqrt (n : Int) : Nat → Int → Int
  | 0, g => Int.add g 2
  | k + 1, g =>
    let g' := if iBle g 0 then 1 else fDiv (Int.add g (fDiv n g)) 2
    newtonSqrt n k g'

def isqrtCert (x y : IV) : Option Int :=
  let ax : Int := Int.ofNat (Nat.max x.1.natAbs x.2.natAbs)
  let ay : Int := Int.ofNat (Nat.max y.1.natAbs y.2.natAbs)
  let s2 : Int := Int.add (Int.mul ax ax) (Int.mul ay ay)
  let g0 : Int := Int.add (Int.add (iMax ax ay) (fDiv (iMin ax ay) 2)) 1
  let r : Int := if iBle s2 0 then 0 else newtonSqrt s2 4 g0
  if iBle 0 r && iBle s2 (Int.mul r r) then some r else none

structure PrecompFreq where
  p : Nat
  q : Nat
  a : Int
  phase : Option (Int × Int)
  ur : IV
  ui : IV
  steps : List (Int × Int)

def mkStepsForPowers (p q : Nat) : List Nat → Option (List (Int × Int))
  | [] => some []
  | mult :: rest =>
    let (cStep, sStep) := trigIV15 (Nat.mul p mult) (Nat.mul q D_MESH)
    let cm : Int := Int.add cStep.1 11
    let sm : Int := Int.add sStep.1 11
    let wc' : Int := if iBle 15 cm then Int.sub cm 15 else if iBle cm (-15) then Int.add cm 15 else 0
    let ws' : Int := if iBle 15 sm then Int.sub sm 15 else if iBle sm (-15) then Int.add sm 15 else 0
    if iBle (Int.add (Int.mul wc' wc') (Int.mul ws' ws')) (Int.mul S15 S15) &&
       iBle (Int.sub cStep.2 wc') 26 && iBle (Int.sub wc' cStep.1) 26 &&
       iBle (Int.sub sStep.2 ws') 26 && iBle (Int.sub ws' sStep.1) 26 then
      match mkStepsForPowers p q rest with
      | none => none
      | some tail => some ((wc', ws') :: tail)
    else none

def dyadicPowers : List Nat := [2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1]

def mkPrecomp (f : FreqSpec) : Option PrecompFreq :=
  if Nat.ble 1 f.p && Nat.ble 1 f.q && iBlt 0 f.a then
    let okPhase : Bool := match f.phase with
      | none => true
      | some (r, v) => iBle (Int.add (Int.mul r r) (Int.mul v v)) (Int.mul f.a f.a)
    if okPhase then
      let (ur, ui) := uniformIV15 f.p f.q
      match mkStepsForPowers f.p f.q dyadicPowers with
      | none => none
      | some steps => some ⟨f.p, f.q, f.a, f.phase, ur, ui, steps⟩
    else none
  else none

def mkPrecompList : List FreqSpec → Option (List PrecompFreq)
  | [] => some []
  | f :: fs =>
    match mkPrecomp f, mkPrecompList fs with
    | some pf, some rest => some (pf :: rest)
    | _, _ => none

def evalFLowerStep (rad : Int) : List PrecompFreq → List (Int × Int) → Int → Int
  | f :: fs, (ci, _) :: sts, acc =>
    let term := match f.phase with
      | none => Int.mul f.a (Int.sub ci rad)
      | some _ => Int.neg (Int.mul f.a (Int.add ci rad))
    evalFLowerStep rad fs sts (Int.add acc term)
  | _, _, acc => acc

def evalGtUpperStep (rad : Int) : List PrecompFreq → List (Int × Int) → Int → Option Int
  | f :: fs, (ci, si) :: sts, acc =>
    let cIV : IV := (Int.sub ci rad, Int.add ci rad)
    let sIV : IV := (Int.sub si rad, Int.add si rad)
    let xIV : IV := mixIV15 f.ur cIV T_NUM T_DEN
    let yIV : IV := mixIV15 f.ui sIV T_NUM T_DEN
    match f.phase with
    | some (r, v) =>
      let term := Int.neg (Int.add (iMin (Int.mul r xIV.1) (Int.mul r xIV.2))
                                   (iMin (Int.mul v yIV.1) (Int.mul v yIV.2)))
      evalGtUpperStep rad fs sts (Int.add acc term)
    | none =>
      match isqrtCert xIV yIV with
      | none => none
      | some r => evalGtUpperStep rad fs sts (Int.add acc (Int.mul f.a r))
  | _, _, acc => some acc

def rotPairStrict (ci si wc ws : Int) (k : Int → Int → Option (List (Int × Int))) :
    Option (List (Int × Int)) :=
  match fDiv (Int.sub (Int.mul ci wc) (Int.mul si ws)) S15 with
  | Int.ofNat cn =>
    match fDiv (Int.add (Int.mul ci ws) (Int.mul si wc)) S15 with
    | Int.ofNat sn => k (Int.ofNat cn) (Int.ofNat sn)
    | Int.negSucc sn => k (Int.ofNat cn) (Int.negSucc sn)
  | Int.negSucc cn =>
    match fDiv (Int.add (Int.mul ci ws) (Int.mul si wc)) S15 with
    | Int.ofNat sn => k (Int.negSucc cn) (Int.ofNat sn)
    | Int.negSucc sn => k (Int.negSucc cn) (Int.negSucc sn)

def stepStatesAtLevel (lvl : Nat) : List PrecompFreq → List (Int × Int) → Option (List (Int × Int))
  | [], [] => some []
  | f :: fs, (ci, si) :: sts =>
    match listGetOpt f.steps lvl with
    | none => none
    | some (wc, ws) =>
      rotPairStrict ci si wc ws fun c' s' =>
        match stepStatesAtLevel lvl fs sts with
        | none => none
        | some rest => some ((c', s') :: rest)
  | _, _ => none

def checkFTree (pfs : List PrecompFreq) (chordF0 : Int) :
    Nat → Nat → List (Int × Int) → Int → Int → Int → Bool
  | 0, _, _, _, fLoL, fLoR => iBlt chordF0 fLoL && iBlt chordF0 fLoR
  | rem + 1, lvl, stsL, radL, fLoL, fLoR =>
    let cf : Int := Int.mul (Int.ofNat (Nat.pow 4 (Nat.succ rem))) chordF0
    if iBlt cf fLoL && iBlt cf fLoR then true
    else
      match stepStatesAtLevel lvl pfs stsL with
      | none => false
      | some stsM =>
        let radM : Int := Int.add radL 54
        let fLoM : Int := evalFLowerStep radM pfs stsM (Int.mul A0_INT S15)
        checkFTree pfs chordF0 rem (Nat.succ lvl) stsL radL fLoL fLoM &&
        checkFTree pfs chordF0 rem (Nat.succ lvl) stsM radM fLoM fLoR

def checkGTree (pfs : List PrecompFreq) (chordG0 : Int) :
    Nat → Nat → List (Int × Int) → Int → Int → Int → Bool
  | 0, _, _, _, gHiL, gHiR =>
    iBlt (Int.add gHiL chordG0) 0 && iBlt (Int.add gHiR chordG0) 0
  | rem + 1, lvl, stsL, radL, gHiL, gHiR =>
    let cg : Int := Int.mul (Int.ofNat (Nat.pow 4 (Nat.succ rem))) chordG0
    if iBlt (Int.add gHiL cg) 0 && iBlt (Int.add gHiR cg) 0 then true
    else
      match stepStatesAtLevel lvl pfs stsL with
      | none => false
      | some stsM =>
        let radM : Int := Int.add radL 54
        match evalGtUpperStep radM pfs stsM (Int.mul A0_INT S15) with
        | none => false
        | some gHiM =>
          checkGTree pfs chordG0 rem (Nat.succ lvl) stsL radL gHiL gHiM &&
          checkGTree pfs chordG0 rem (Nat.succ lvl) stsM radM gHiM gHiR

def evalG1Upper : List PrecompFreq → Int → Option Int
  | [], acc => some acc
  | f :: fs, acc =>
    match f.phase with
    | some (r, v) =>
      let term := Int.neg (Int.add (iMin (Int.mul r f.ur.1) (Int.mul r f.ur.2))
                                   (iMin (Int.mul v f.ui.1) (Int.mul v f.ui.2)))
      evalG1Upper fs (Int.add acc term)
    | none =>
      match isqrtCert f.ur f.ui with
      | none => none
      | some r => evalG1Upper fs (Int.add acc (Int.mul f.a r))

def initStates : List PrecompFreq → List (Int × Int)
  | [] => []
  | _ :: fs => (S15, 0) :: initStates fs

def dSq8Val : Int := Int.mul 8 (Int.mul (Int.ofNat D_MESH) (Int.ofNat D_MESH))
def chordF0Val : Int := cDiv (Int.mul W2_CAP (Int.mul M6 S15)) dSq8Val
def chordG0Val : Int :=
  cDiv (Int.mul (Int.sub T_DEN T_NUM) (Int.mul W2_CAP (Int.mul M6 S15))) (Int.mul T_DEN dSq8Val)

def checkBridgeF : Bool :=
  match mkPrecompList bridgeFreqs with
  | none => false
  | some pfs =>
    let sts0 : List (Int × Int) := initStates pfs
    match stepStatesAtLevel 0 pfs sts0 with
    | none => false
    | some sts1 =>
      let base := Int.mul A0_INT S15
      let fLo0 := evalFLowerStep 0 pfs sts0 base
      let fLo1 := evalFLowerStep 54 pfs sts1 base
      checkFTree pfs chordF0Val 11 1 sts0 0 fLo0 fLo1

def checkBridgeG : Bool :=
  match mkPrecompList bridgeFreqs with
  | none => false
  | some pfs =>
    let sts0 : List (Int × Int) := initStates pfs
    match stepStatesAtLevel 0 pfs sts0 with
    | none => false
    | some sts1 =>
      match stepStatesAtLevel 0 pfs sts1 with
      | none => false
      | some sts2 =>
        let base := Int.mul A0_INT S15
        match evalGtUpperStep 0 pfs sts0 base,
              evalGtUpperStep 54 pfs sts1 base,
              evalGtUpperStep 108 pfs sts2 base,
              evalG1Upper pfs base with
        | some gHi0, some gHi1, some gHi2, some g1Hi =>
          let okG1 : Bool :=
            iBlt (Int.mul g1Hi (Int.mul 10000 T_DEN))
                 (Int.neg (Int.mul 7396 (Int.mul (Int.sub T_DEN T_NUM) (Int.mul M6 S15))))
          okG1 &&
          checkGTree pfs chordG0Val 11 1 sts0 0 gHi0 gHi1 &&
          checkGTree pfs chordG0Val 11 1 sts1 54 gHi1 gHi2
        | _, _, _, _ => false

def checkPiEnclosure18 : Bool :=
  let sLo := sumTerms (sinPolyTermScaled 1000000000000000000 (Int.mul PI15 1000)) 16
  let sHi := sumTerms (sinPolyTermScaled 1000000000000000000 (Int.mul (Int.add PI15 1) 1000)) 16
  iBlt 1 sLo && iBlt (Int.add sHi 17) 0

def sumW2Scaled : List FreqSpec → Int
  | [] => 0
  | f :: fs =>
    let multQ : Nat := Nat.div 120 f.q
    let v : Int := Int.mul 22 (Int.mul (Int.ofNat f.p) (Int.ofNat multQ))
    let term : Int := Int.mul f.a (Int.mul v v)
    if Nat.beq (Nat.mul f.q multQ) 120 then Int.add term (sumW2Scaled fs)
    else Int.mul W2_CAP (Int.mul M6 W2_SCALE_DEN)

def checkCertAux : Bool :=
  checkPiEnclosure18 &&
  iBlt (sumW2Scaled bridgeFreqs) (Int.mul W2_CAP (Int.mul M6 W2_SCALE_DEN)) &&
  Nat.ble (Nat.mul (Nat.pow 16 28) 1000000000000000) (Nat.mul (Nat.pow 5 28) (natFact 28)) &&
  Nat.ble (Nat.mul (Nat.pow 16 29) 1000000000000000) (Nat.mul (Nat.pow 5 29) (natFact 29)) &&
  Nat.ble (Nat.mul (Nat.pow 16 33) 1000000000000000000) (Nat.mul (Nat.pow 5 33) (natFact 33))

theorem checkCertAux_true : checkCertAux = true := by decide
theorem checkBridgeF_true : checkBridgeF = true := by decide
theorem checkBridgeG_true : checkBridgeG = true := by decide

end CertificateKernel

/-! ### Section 2: Arithmetic Primitives and 2D Euclidean Norm Lemmas -/

section ArithmeticAndNormLemmas

@[simp] lemma int_add_eq (a b : Int) : Int.add a b = a + b := rfl
@[simp] lemma int_sub_eq (a b : Int) : Int.sub a b = a - b := rfl
@[simp] lemma int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl
@[simp] lemma int_neg_eq (a : Int) : Int.neg a = -a := rfl
@[simp] lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
@[simp] lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
@[simp] lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl

lemma iBle_iff (a b : Int) : iBle a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [iBle, Nat.ble_eq] <;> omega

lemma iBlt_iff (a b : Int) : iBlt a b = true ↔ a < b := by
  unfold iBlt
  rw [iBle_iff]
  change a + 1 ≤ b ↔ a < b
  omega

lemma iMin_eq (a b : Int) : iMin a b = min a b := by
  unfold iMin
  by_cases h : a ≤ b
  · have hb : iBle a b = true := (iBle_iff a b).mpr h
    simp [hb, min_eq_left h]
  · have hb : iBle a b = false := Bool.eq_false_iff.mpr fun ht => h ((iBle_iff a b).mp ht)
    simp [hb, min_eq_right (le_of_not_ge h)]

lemma iMax_eq (a b : Int) : iMax a b = max a b := by
  unfold iMax
  by_cases h : a ≤ b
  · have hb : iBle a b = true := (iBle_iff a b).mpr h
    simp [hb, max_eq_right h]
  · have hb : iBle a b = false := Bool.eq_false_iff.mpr fun ht => h ((iBle_iff a b).mp ht)
    simp [hb, max_eq_left (le_of_not_ge h)]

lemma fDiv_bounds {p d : Int} (hd : 0 < d) :
    (fDiv p d : ℝ) * (d : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((fDiv p d : ℝ) + 1) * (d : ℝ) := by
  have hlo : fDiv p d * d ≤ p := floorDiv_mul_le hd
  have hmod : p % d < d := Int.emod_lt_of_pos p hd
  have hdm : p.ediv d * d + p % d = p := by
    rw [mul_comm]; exact Int.mul_ediv_add_emod p d
  have hhi : p ≤ (fDiv p d + 1) * d := by unfold fDiv; linarith
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

lemma cDiv_ge {p d : Int} (hd : 0 < d) : (p : ℝ) ≤ (cDiv p d : ℝ) * (d : ℝ) := by
  have h : p ≤ ceilDiv p d * d := le_ceilDiv_mul hd
  exact_mod_cast h

lemma natFact_eq (n : Nat) : natFact n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natFact, Nat.mul_eq, Nat.factorial_succ, ih]

lemma intPow_cast (x : Int) (n : Nat) : (intPow x n : ℝ) = (x : ℝ) ^ n := by
  unfold intPow
  have hnatAbs : (x.natAbs : ℝ) = |(x : ℝ)| := by
    rcases Int.natAbs_eq x with h | h
    · have hR : (x : ℝ) = (x.natAbs : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) h
        simpa using this
      rw [hR, abs_of_nonneg (Nat.cast_nonneg _)]
    · have hR : (x : ℝ) = -(x.natAbs : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) h
        simpa using this
      rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  have hmag : ((Int.ofNat (Nat.pow x.natAbs n) : Int) : ℝ) = |(x : ℝ)| ^ n := by
    change ((x.natAbs ^ n : Nat) : ℝ) = |(x : ℝ)| ^ n
    push_cast
    rw [hnatAbs]
  by_cases hx : x < 0
  · have hblt : iBlt x 0 = true := (iBlt_iff x 0).mpr hx
    have hxR : (x : ℝ) < 0 := by exact_mod_cast hx
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hbeq : Nat.beq (Nat.mod n 2) 1 = false := by
        change ((n % 2) == 1) = false; simp [h0]
      simp only [hblt, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [hmag, abs_of_neg hxR]
      rcases Nat.even_iff.mpr h0 with ⟨m, rfl⟩
      exact Even.neg_pow ⟨m, rfl⟩ (x : ℝ)
    · have hbeq : Nat.beq (Nat.mod n 2) 1 = true := by
        change ((n % 2) == 1) = true; simp [h1]
      simp only [hblt, hbeq, Bool.and_true, ↓reduceIte, int_neg_eq, Int.cast_neg]
      rw [hmag, abs_of_neg hxR]
      rcases Nat.odd_iff.mpr h1 with ⟨m, rfl⟩
      rw [Odd.neg_pow ⟨m, rfl⟩ (x : ℝ), neg_neg]
  · have hblt : iBlt x 0 = false := Bool.eq_false_iff.mpr fun ht => hx ((iBlt_iff x 0).mp ht)
    have hxR : 0 ≤ (x : ℝ) := by exact_mod_cast le_of_not_gt hx
    simp only [hblt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hmag, abs_of_nonneg hxR]

lemma rotPairStrict_eq (ci si wc ws : Int) (k : Int → Int → Option (List (Int × Int))) :
    rotPairStrict ci si wc ws k =
      k (fDiv (ci * wc - si * ws) S15) (fDiv (ci * ws + si * wc) S15) := by
  unfold rotPairStrict
  change (match fDiv (ci * wc - si * ws) S15 with
    | Int.ofNat cn =>
      match fDiv (ci * ws + si * wc) S15 with
      | Int.ofNat sn => k (Int.ofNat cn) (Int.ofNat sn)
      | Int.negSucc sn => k (Int.ofNat cn) (Int.negSucc sn)
    | Int.negSucc cn =>
      match fDiv (ci * ws + si * wc) S15 with
      | Int.ofNat sn => k (Int.negSucc cn) (Int.ofNat sn)
      | Int.negSucc sn => k (Int.negSucc cn) (Int.negSucc sn)) = _
  cases fDiv (ci * wc - si * ws) S15 <;> cases fDiv (ci * ws + si * wc) S15 <;> rfl

/-- Euclidean norm on `ℝ²` encoded directly over `ℝ` to avoid `ℂ` coercion overhead. -/
noncomputable def vecNorm (x y : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2)

lemma vecNorm_nonneg (x y : ℝ) : 0 ≤ vecNorm x y := Real.sqrt_nonneg _

lemma vecNorm_sq (x y : ℝ) : (vecNorm x y) ^ 2 = x ^ 2 + y ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma vecNorm_zero : vecNorm 0 0 = 0 := by simp [vecNorm]

lemma vecNorm_neg (x y : ℝ) : vecNorm (-x) (-y) = vecNorm x y := by simp [vecNorm]

lemma abs_le_vecNorm_left (x y : ℝ) : |x| ≤ vecNorm x y := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])

lemma abs_le_vecNorm_right (x y : ℝ) : |y| ≤ vecNorm x y := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

lemma dot_le_mul_vecNorm (x1 y1 x2 y2 : ℝ) :
    x1 * x2 + y1 * y2 ≤ vecNorm x1 y1 * vecNorm x2 y2 := by
  have hcs : (x1 * x2 + y1 * y2) ^ 2 ≤ (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) := by
    nlinarith [sq_nonneg (x1 * y2 - y1 * x2)]
  have hprod : vecNorm x1 y1 * vecNorm x2 y2 =
      Real.sqrt ((x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2)) := by
    unfold vecNorm
    exact (Real.sqrt_mul (by positivity) _).symm
  rw [hprod]
  exact le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt hcs)

lemma abs_dot_le_mul_vecNorm (x1 y1 x2 y2 : ℝ) :
    |x1 * x2 + y1 * y2| ≤ vecNorm x1 y1 * vecNorm x2 y2 := by
  rw [abs_le]
  refine ⟨?_, dot_le_mul_vecNorm x1 y1 x2 y2⟩
  have h := dot_le_mul_vecNorm (-x1) (-y1) x2 y2
  rw [vecNorm_neg] at h
  linarith

lemma vecNorm_add_le (x1 y1 x2 y2 : ℝ) :
    vecNorm (x1 + x2) (y1 + y2) ≤ vecNorm x1 y1 + vecNorm x2 y2 := by
  rw [vecNorm, Real.sqrt_le_iff]
  refine ⟨add_nonneg (vecNorm_nonneg _ _) (vecNorm_nonneg _ _), ?_⟩
  have hdot := dot_le_mul_vecNorm x1 y1 x2 y2
  have h1 := vecNorm_sq x1 y1
  have h2 := vecNorm_sq x2 y2
  nlinarith

lemma vecNorm_sub_vecNorm_le (x1 y1 x2 y2 : ℝ) :
    |vecNorm x1 y1 - vecNorm x2 y2| ≤ vecNorm (x1 - x2) (y1 - y2) := by
  rw [abs_le]
  have h1 : vecNorm x1 y1 ≤ vecNorm (x1 - x2) (y1 - y2) + vecNorm x2 y2 := by
    have := vecNorm_add_le (x1 - x2) (y1 - y2) x2 y2
    simpa using this
  have h2 : vecNorm x2 y2 ≤ vecNorm (x1 - x2) (y1 - y2) + vecNorm x1 y1 := by
    have := vecNorm_add_le (x2 - x1) (y2 - y1) x1 y1
    have hneg : vecNorm (x2 - x1) (y2 - y1) = vecNorm (x1 - x2) (y1 - y2) := by
      rw [← vecNorm_neg (x2 - x1) (y2 - y1)]
      congr 1 <;> ring
    rw [hneg] at this
    simpa using this
  constructor <;> linarith

lemma vecNorm_smul {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    vecNorm (c * x) (c * y) = c * vecNorm x y := by
  unfold vecNorm
  have h : (c * x) ^ 2 + (c * y) ^ 2 = c ^ 2 * (x ^ 2 + y ^ 2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma vecNorm_sum_le {ι : Type*} (S : Finset ι) (fx fy : ι → ℝ) :
    vecNorm (∑ i ∈ S, fx i) (∑ i ∈ S, fy i) ≤ ∑ i ∈ S, vecNorm (fx i) (fy i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [vecNorm_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (vecNorm_add_le _ _ _ _).trans (add_le_add le_rfl ih)

lemma vecNorm_complex_mul (x1 y1 x2 y2 : ℝ) :
    vecNorm (x1 * x2 - y1 * y2) (x1 * y2 + y1 * x2) = vecNorm x1 y1 * vecNorm x2 y2 := by
  unfold vecNorm
  have h : (x1 * x2 - y1 * y2) ^ 2 + (x1 * y2 + y1 * x2) ^ 2 =
      (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) := by ring
  rw [h, Real.sqrt_mul (by positivity)]

lemma vecNorm_complex_sq (x y : ℝ) :
    vecNorm (x ^ 2 - y ^ 2) (2 * x * y) = x ^ 2 + y ^ 2 := by
  unfold vecNorm
  have h : (x ^ 2 - y ^ 2) ^ 2 + (2 * x * y) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by positivity)]

lemma vecNorm_cos_sin (θ : ℝ) : vecNorm (Real.cos θ) (Real.sin θ) = 1 := by
  unfold vecNorm
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

end ArithmeticAndNormLemmas

/-! ### Section 3: Universal Taylor Bounds for `cos`, `sin`, and Self-Contained `π` Enclosure -/

section TaylorAndPi

private lemma abs_le_of_deriv_le_pow_pos {f f' : ℝ → ℝ} {C : ℝ} {n : ℕ}
    (hf0 : f 0 = 0)
    (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (hbnd : ∀ t, |f' t| ≤ C * |t| ^ n)
    {x : ℝ} (hx : 0 < x) :
    |f x| ≤ C * x ^ (n + 1) / (n + 1 : ℝ) := by
  let P : ℝ → ℝ := fun t => t ^ (n + 1)
  have hP_deriv : ∀ t, HasDerivAt P ((n + 1 : ℝ) * t ^ n) t := fun t => by
    simpa using (hasDerivAt_pow (n + 1) t)
  rcases exists_ratio_hasDerivAt_eq_ratio_slope f f' hx
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ => hderiv t)
    P (fun t => (n + 1 : ℝ) * t ^ n)
    (fun t _ => (hP_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => hP_deriv t) with ⟨c, hc, hratio⟩
  have hP0 : P 0 = 0 := zero_pow (Nat.succ_ne_zero n)
  simp only [P, hP0, hf0, sub_zero] at hratio
  have hc_pos : 0 < c := hc.1
  have hcn_pos : 0 < c ^ n := pow_pos hc_pos n
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have habs_eq : |f x| * ((n + 1 : ℝ) * c ^ n) = x ^ (n + 1) * |f' c| := by
    have h1 := congrArg abs hratio
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hx (n + 1)),
        abs_of_pos (mul_pos hn1_pos hcn_pos)] at h1
    exact h1.symm
  have hfc : |f' c| ≤ C * c ^ n := by
    simpa [abs_of_pos hc_pos] using hbnd c
  have hmul : |f x| * ((n + 1 : ℝ) * c ^ n) ≤ (C * x ^ (n + 1)) * c ^ n := by
    calc
      |f x| * ((n + 1 : ℝ) * c ^ n) = x ^ (n + 1) * |f' c| := habs_eq
      _ ≤ x ^ (n + 1) * (C * c ^ n) := mul_le_mul_of_nonneg_left hfc (by positivity)
      _ = (C * x ^ (n + 1)) * c ^ n := by ring
  have hcancel : |f x| * (n + 1 : ℝ) ≤ C * x ^ (n + 1) := by
    have : (|f x| * (n + 1 : ℝ)) * c ^ n ≤ (C * x ^ (n + 1)) * c ^ n := by linarith
    exact le_of_mul_le_mul_right this hcn_pos
  exact (le_div_iff₀ hn1_pos).mpr hcancel

lemma abs_le_of_deriv_le_pow {f f' : ℝ → ℝ} {C : ℝ} {n : ℕ}
    (hf0 : f 0 = 0)
    (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (hbnd : ∀ t, |f' t| ≤ C * |t| ^ n) (x : ℝ) :
    |f x| ≤ C * |x| ^ (n + 1) / (n + 1 : ℝ) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · let g : ℝ → ℝ := fun t => f (-t)
    have hg0 : g 0 = 0 := by simp [g, hf0]
    have hg_deriv : ∀ t, HasDerivAt g (-f' (-t)) t := fun t =>
      ((hderiv (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
    have hg_bnd : ∀ t, |-f' (-t)| ≤ C * |t| ^ n := fun t => by
      simpa [abs_neg] using hbnd (-t)
    have hpos : 0 < -x := neg_pos.mpr hx
    have h := abs_le_of_deriv_le_pow_pos hg0 hg_deriv hg_bnd hpos
    have hgx : g (-x) = f x := by simp [g]
    have habs : |x| = -x := abs_of_neg hx
    rw [hgx, ← habs] at h
    exact h
  · simp [hf0, zero_pow (Nat.succ_ne_zero n)]
  · simpa [abs_of_pos hx] using abs_le_of_deriv_le_pow_pos hf0 hderiv hbnd hx

noncomputable def cosPoly : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, x => cosPoly m x + (-1 : ℝ) ^ m * x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)

noncomputable def sinPoly : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, x => sinPoly m x + (-1 : ℝ) ^ m * x ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)

lemma sinPoly_zero (m : ℕ) : sinPoly m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp [sinPoly, ih, zero_pow (Nat.succ_ne_zero (2 * k))]

lemma cosPoly_succ_zero (m : ℕ) : cosPoly (m + 1) 0 = 1 := by
  induction m with
  | zero => simp [cosPoly]
  | succ k ih =>
    have hne : 2 * (k + 1) ≠ 0 := by omega
    change cosPoly (k + 1) 0 + (-1 : ℝ) ^ (k + 1) * (0 : ℝ) ^ (2 * (k + 1)) /
      (Nat.factorial (2 * (k + 1)) : ℝ) = 1
    rw [ih, zero_pow hne]
    ring

lemma hasDerivAt_sinPoly (m : ℕ) (x : ℝ) : HasDerivAt (sinPoly m) (cosPoly m x) x := by
  induction m with
  | zero => simpa [sinPoly, cosPoly] using hasDerivAt_const x (0 : ℝ)
  | succ k ih =>
    have hpow : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ))
        ((-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) x := by
      have hp0 : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
        simpa using hasDerivAt_pow (2 * k + 1) x
      have hp := (hp0.const_mul ((-1 : ℝ) ^ k)).div_const (Nat.factorial (2 * k + 1) : ℝ)
      refine hp.congr_deriv ?_
      have hfact : (Nat.factorial (2 * k + 1) : ℝ) =
          ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; rfl
      have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfne : (Nat.factorial (2 * k) : ℝ) ≠ 0 := by positivity
      rw [hfact]
      field_simp [hne, hfne]
    exact (ih.add hpow).congr_deriv rfl

lemma hasDerivAt_cosPoly_succ (m : ℕ) (x : ℝ) :
    HasDerivAt (cosPoly (m + 1)) (-sinPoly m x) x := by
  induction m with
  | zero =>
    have h1 : cosPoly 1 = fun _ => (1 : ℝ) := by
      funext t; simp [cosPoly]
    rw [h1]
    simpa [sinPoly] using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have hpow : HasDerivAt (fun t : ℝ =>
          (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ))
        (-((-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ))) x := by
      have hm : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have hp0 : HasDerivAt (fun t : ℝ => t ^ (2 * (k + 1)))
          (((2 * (k + 1) : ℕ) : ℝ) * x ^ (2 * k + 1)) x := by
        refine (hasDerivAt_pow (2 * (k + 1)) x).congr_deriv ?_
        rw [hsub]
      have hp := (hp0.const_mul ((-1 : ℝ) ^ (k + 1))).div_const (Nat.factorial (2 * (k + 1)) : ℝ)
      refine hp.congr_deriv ?_
      have hfact : (Nat.factorial (2 * (k + 1)) : ℝ) =
          ((2 * (k + 1) : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
        rw [hm, Nat.factorial_succ, ← hm]; push_cast; rfl
      have hne : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have hfne : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 := by positivity
      rw [hfact, pow_succ (-1 : ℝ) k]
      field_simp [hne, hfne]
    refine (ih.add hpow).congr_deriv ?_
    simp only [sinPoly]
    ring

theorem cos_sin_taylor_bounds (m : ℕ) :
    (∀ x : ℝ, |Real.cos x - cosPoly m x| ≤ |x| ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) ∧
    (∀ x : ℝ, |Real.sin x - sinPoly m x| ≤ |x| ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by
  induction m with
  | zero =>
    have hcos : ∀ x : ℝ, |Real.cos x - cosPoly 0 x| ≤ |x| ^ 0 / (Nat.factorial 0 : ℝ) := by
      intro x
      simpa [cosPoly] using Real.abs_cos_le_one x
    refine ⟨fun x => by simpa using hcos x, fun x => ?_⟩
    have hsin := abs_le_of_deriv_le_pow (C := 1) (n := 0)
      (f := fun t => Real.sin t - sinPoly 0 t)
      (f' := fun t => Real.cos t - cosPoly 0 t)
      (by simp [sinPoly])
      (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinPoly 0 t))
      (fun t => by simpa [cosPoly] using Real.abs_cos_le_one t) x
    simpa using hsin
  | succ k ih =>
    rcases ih with ⟨_, ih_sin⟩
    have hcos_next : ∀ x : ℝ,
        |Real.cos x - cosPoly (k + 1) x| ≤ |x| ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ) := by
      intro x
      have h := abs_le_of_deriv_le_pow (C := 1 / (Nat.factorial (2 * k + 1) : ℝ)) (n := 2 * k + 1)
        (f := fun t => Real.cos t - cosPoly (k + 1) t)
        (f' := fun t => -(Real.sin t - sinPoly k t))
        (by simp [cosPoly_succ_zero])
        (fun t => ((Real.hasDerivAt_cos t).sub (hasDerivAt_cosPoly_succ k t)).congr_deriv (by ring))
        (fun t => by rw [abs_neg, one_div_mul_eq_div]; exact ih_sin t) x
      have hm : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hfact : (Nat.factorial (2 * (k + 1)) : ℝ) =
          (((2 * k + 1 : ℕ) : ℝ) + 1) * (Nat.factorial (2 * k + 1) : ℝ) := by
        rw [hm, Nat.factorial_succ]; push_cast; ring
      have heq_rhs : 1 / (Nat.factorial (2 * k + 1) : ℝ) * |x| ^ (2 * k + 1 + 1) /
          (((2 * k + 1 : ℕ) : ℝ) + 1) =
          |x| ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ) := by
        have h1 : (((2 * k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 := by positivity
        rw [← hm, hfact]
        field_simp [h1, h2]
      exact h.trans_eq heq_rhs
    have hsin_next : ∀ x : ℝ,
        |Real.sin x - sinPoly (k + 1) x| ≤
          |x| ^ (2 * (k + 1) + 1) / (Nat.factorial (2 * (k + 1) + 1) : ℝ) := by
      intro x
      have h := abs_le_of_deriv_le_pow (C := 1 / (Nat.factorial (2 * (k + 1)) : ℝ)) (n := 2 * (k + 1))
        (f := fun t => Real.sin t - sinPoly (k + 1) t)
        (f' := fun t => Real.cos t - cosPoly (k + 1) t)
        (by simp [sinPoly_zero])
        (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinPoly (k + 1) t))
        (fun t => by rw [one_div_mul_eq_div]; exact hcos_next t) x
      have hfact : (Nat.factorial (2 * (k + 1) + 1) : ℝ) =
          (((2 * (k + 1) : ℕ) : ℝ) + 1) * (Nat.factorial (2 * (k + 1)) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have heq_rhs : 1 / (Nat.factorial (2 * (k + 1)) : ℝ) * |x| ^ (2 * (k + 1) + 1) /
          (((2 * (k + 1) : ℕ) : ℝ) + 1) =
          |x| ^ (2 * (k + 1) + 1) / (Nat.factorial (2 * (k + 1) + 1) : ℝ) := by
        have h1 : (((2 * (k + 1) : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (Nat.factorial (2 * (k + 1)) : ℝ) ≠ 0 := by positivity
        rw [hfact]
        field_simp [h1, h2]
      exact h.trans_eq heq_rhs
    exact ⟨hcos_next, hsin_next⟩

lemma abs_sin_sub_le_cube_div_six (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have h := (cos_sin_taylor_bounds 1).2 x
  have hsp : sinPoly 1 x = x := by simp [sinPoly]
  have hf : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  simpa [hsp, hf] using h

lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  rcases exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t) hlt
    Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos t) with ⟨c, _, hc⟩
  have hsub : Real.cos a - Real.cos b = (-Real.sin c) * (a - b) :=
    (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hc.symm
  rw [hsub, abs_mul, abs_neg]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one c)

lemma abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  rcases exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
    Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t) with ⟨c, _, hc⟩
  have hsub : Real.sin a - Real.sin b = Real.cos c * (a - b) :=
    (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hc.symm
  rw [hsub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one c)

private lemma cosPolyTermScaled_bounds {scaleNat : Nat} (hS : 0 < scaleNat) (x : Int) (k : Nat) :
    let t : ℝ := (x : ℝ) / (scaleNat : ℝ)
    let exact : ℝ := (-1 : ℝ) ^ k * t ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) * (scaleNat : ℝ)
    (cosPolyTermScaled scaleNat x k : ℝ) ≤ exact ∧
      exact ≤ (cosPolyTermScaled scaleNat x k : ℝ) + 1 := by
  intro t exact
  cases k with
  | zero =>
    simp [cosPolyTermScaled, exact]
  | succ k' =>
    dsimp only [cosPolyTermScaled]
    let m := 2 * (k' + 1)
    have hS_real : (0 : ℝ) < (scaleNat : ℝ) := by exact_mod_cast hS
    have hden_pos_int : (0 : Int) <
        Int.mul (Int.ofNat (natFact m))
          (Int.ofNat (Nat.pow scaleNat (Nat.add (Nat.mul 2 k') 1))) := by
      change (0 : Int) < (natFact m : Int) * ((scaleNat ^ (2 * k' + 1) : Nat) : Int)
      rw [natFact_eq]
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos m) (Nat.pow_pos hS)
    have hden_real : ((Int.mul (Int.ofNat (natFact m))
        (Int.ofNat (Nat.pow scaleNat (Nat.add (Nat.mul 2 k') 1))) : Int) : ℝ) =
        (Nat.factorial m : ℝ) * (scaleNat : ℝ) ^ (2 * k' + 1) := by
      change (((natFact m : Int) * ((scaleNat ^ (2 * k' + 1) : Nat) : Int) : Int) : ℝ) = _
      rw [natFact_eq]; push_cast; rfl
    have hden_pos_real : (0 : ℝ) < (Nat.factorial m : ℝ) * (scaleNat : ℝ) ^ (2 * k' + 1) := by
      positivity
    let numInt : Int :=
      if Nat.beq (Nat.mod (Nat.succ k') 2) 0 then intPow x (Nat.mul 2 (Nat.succ k'))
      else Int.neg (intPow x (Nat.mul 2 (Nat.succ k')))
    have hnum_real : (numInt : ℝ) = (-1 : ℝ) ^ (k' + 1) * (x : ℝ) ^ m := by
      dsimp only [numInt, m]
      simp only [nat_mul_eq]
      rcases Nat.mod_two_eq_zero_or_one (k' + 1) with h0 | h1
      · have hb : Nat.beq (Nat.mod (Nat.succ k') 2) 0 = true := by
          change (((k' + 1) % 2) == 0) = true; simp [h0]
        simp only [hb, ↓reduceIte, intPow_cast]
        rcases Nat.even_iff.mpr h0 with ⟨j, hj⟩
        rw [Nat.succ_eq_add_one, hj, Even.neg_one_pow ⟨j, rfl⟩, one_mul]
      · have hb : Nat.beq (Nat.mod (Nat.succ k') 2) 0 = false := by
          change (((k' + 1) % 2) == 0) = false; simp [h1]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, int_neg_eq, Int.cast_neg, intPow_cast]
        rcases Nat.odd_iff.mpr h1 with ⟨j, hj⟩
        rw [Nat.succ_eq_add_one, hj, Odd.neg_one_pow ⟨j, rfl⟩, neg_one_mul]
    have hexact_eq : exact = ((-1 : ℝ) ^ (k' + 1) * (x : ℝ) ^ m) /
        ((Nat.factorial m : ℝ) * (scaleNat : ℝ) ^ (2 * k' + 1)) := by
      dsimp only [exact, t, m]
      have hm_eq : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
      have hSne : (scaleNat : ℝ) ≠ 0 := hS_real.ne'
      have hfne : (Nat.factorial (2 * (k' + 1)) : ℝ) ≠ 0 := by positivity
      rw [div_pow]
      nth_rw 2 [hm_eq]
      rw [pow_succ (scaleNat : ℝ) (2 * k' + 1)]
      field_simp [hSne, hfne]
    rcases fDiv_bounds hden_pos_int (p := numInt) with ⟨hlo, hhi⟩
    rw [hden_real, hnum_real] at hlo hhi
    rw [hexact_eq]
    exact ⟨(le_div_iff₀ hden_pos_real).mpr hlo, (div_le_iff₀ hden_pos_real).mpr hhi⟩

private lemma sinPolyTermScaled_bounds {scaleNat : Nat} (hS : 0 < scaleNat) (x : Int) (k : Nat) :
    let t : ℝ := (x : ℝ) / (scaleNat : ℝ)
    let exact : ℝ := (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) * (scaleNat : ℝ)
    (sinPolyTermScaled scaleNat x k : ℝ) ≤ exact ∧
      exact ≤ (sinPolyTermScaled scaleNat x k : ℝ) + 1 := by
  intro t exact
  dsimp only [sinPolyTermScaled]
  let m := 2 * k + 1
  have hS_real : (0 : ℝ) < (scaleNat : ℝ) := by exact_mod_cast hS
  have hden_pos_int : (0 : Int) <
      Int.mul (Int.ofNat (natFact m)) (Int.ofNat (Nat.pow scaleNat (Nat.mul 2 k))) := by
    change (0 : Int) < (natFact m : Int) * ((scaleNat ^ (2 * k) : Nat) : Int)
    rw [natFact_eq]
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos m) (Nat.pow_pos hS)
  have hden_real : ((Int.mul (Int.ofNat (natFact m))
      (Int.ofNat (Nat.pow scaleNat (Nat.mul 2 k))) : Int) : ℝ) =
      (Nat.factorial m : ℝ) * (scaleNat : ℝ) ^ (2 * k) := by
    change (((natFact m : Int) * ((scaleNat ^ (2 * k) : Nat) : Int) : Int) : ℝ) = _
    rw [natFact_eq]; push_cast; rfl
  have hden_pos_real : (0 : ℝ) < (Nat.factorial m : ℝ) * (scaleNat : ℝ) ^ (2 * k) := by positivity
  let numInt : Int :=
    if Nat.beq (Nat.mod k 2) 0 then intPow x (Nat.add (Nat.mul 2 k) 1)
    else Int.neg (intPow x (Nat.add (Nat.mul 2 k) 1))
  have hnum_real : (numInt : ℝ) = (-1 : ℝ) ^ k * (x : ℝ) ^ m := by
    dsimp only [numInt, m]
    simp only [nat_add_eq, nat_mul_eq]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hb : Nat.beq (Nat.mod k 2) 0 = true := by
        change ((k % 2) == 0) = true; simp [h0]
      simp only [hb, ↓reduceIte, intPow_cast]
      rcases Nat.even_iff.mpr h0 with ⟨j, rfl⟩
      rw [Even.neg_one_pow ⟨j, rfl⟩, one_mul]
    · have hb : Nat.beq (Nat.mod k 2) 0 = false := by
        change ((k % 2) == 0) = false; simp [h1]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, int_neg_eq, Int.cast_neg, intPow_cast]
      rcases Nat.odd_iff.mpr h1 with ⟨j, rfl⟩
      rw [Odd.neg_one_pow ⟨j, rfl⟩, neg_one_mul]
  have hexact_eq : exact = ((-1 : ℝ) ^ k * (x : ℝ) ^ m) /
      ((Nat.factorial m : ℝ) * (scaleNat : ℝ) ^ (2 * k)) := by
    dsimp only [exact, t, m]
    have hSne : (scaleNat : ℝ) ≠ 0 := hS_real.ne'
    have hfne : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 := by positivity
    rw [div_pow, pow_succ (scaleNat : ℝ) (2 * k)]
    field_simp [hSne, hfne]
  rcases fDiv_bounds hden_pos_int (p := numInt) with ⟨hlo, hhi⟩
  rw [hden_real, hnum_real] at hlo hhi
  rw [hexact_eq]
  exact ⟨(le_div_iff₀ hden_pos_real).mpr hlo, (div_le_iff₀ hden_pos_real).mpr hhi⟩

lemma sumTerms_cosPoly_bounds {scaleNat : Nat} (hS : 0 < scaleNat) (x : Int) (m : Nat) :
    (sumTerms (cosPolyTermScaled scaleNat x) m : ℝ) ≤
      cosPoly m ((x : ℝ) / (scaleNat : ℝ)) * (scaleNat : ℝ) ∧
    cosPoly m ((x : ℝ) / (scaleNat : ℝ)) * (scaleNat : ℝ) ≤
      (sumTerms (cosPolyTermScaled scaleNat x) m : ℝ) + (m : ℝ) := by
  induction m with
  | zero => simp [sumTerms, cosPoly]
  | succ k ih =>
    rcases cosPolyTermScaled_bounds hS x k with ⟨tlo, thi⟩
    simp only [sumTerms, int_add_eq, cosPoly, add_mul]
    push_cast
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

lemma sumTerms_sinPoly_bounds {scaleNat : Nat} (hS : 0 < scaleNat) (x : Int) (m : Nat) :
    (sumTerms (sinPolyTermScaled scaleNat x) m : ℝ) ≤
      sinPoly m ((x : ℝ) / (scaleNat : ℝ)) * (scaleNat : ℝ) ∧
    sinPoly m ((x : ℝ) / (scaleNat : ℝ)) * (scaleNat : ℝ) ≤
      (sumTerms (sinPolyTermScaled scaleNat x) m : ℝ) + (m : ℝ) := by
  induction m with
  | zero => simp [sumTerms, sinPoly]
  | succ k ih =>
    rcases sinPolyTermScaled_bounds hS x k with ⟨tlo, thi⟩
    simp only [sumTerms, int_add_eq, sinPoly, add_mul]
    push_cast
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- Self-contained proof of `PI15 < π * 10^15 < PI15 + 1` using `sin` sign changes at `S = 10^18`. -/
theorem pi_S15_bounds :
    (PI15 : ℝ) < Real.pi * (S15 : ℝ) ∧ Real.pi * (S15 : ℝ) < (PI15 : ℝ) + 1 := by
  have haux := checkCertAux_true
  unfold checkCertAux checkPiEnclosure18 at haux
  simp only [Bool.and_eq_true, iBlt_iff, Nat.ble_eq] at haux
  rcases haux with ⟨⟨⟨⟨⟨hsLo, hsHi⟩, _⟩, _⟩, _⟩, hrem33⟩
  have hS18_pos : 0 < (1000000000000000000 : Nat) := by decide
  have h33 : (16 / 5 : ℝ) ^ 33 / (Nat.factorial 33 : ℝ) * (S18 : ℝ) ≤ 1 := by
    have hnat : ((16 ^ 33 * 1000000000000000000 : Nat) : ℝ) ≤
        ((5 ^ 33 * natFact 33 : Nat) : ℝ) := by exact_mod_cast hrem33
    rw [natFact_eq] at hnat
    push_cast at hnat
    have hS18_eq : (S18 : ℝ) = (1000000000000000000 : ℝ) := by norm_num [S18]
    rw [hS18_eq, div_pow]
    have hden : (0 : ℝ) < (5 : ℝ) ^ 33 * (Nat.factorial 33 : ℝ) := by positivity
    rw [div_div, div_mul_eq_mul_div, div_le_one hden]
    linarith
  let x1 : Int := Int.mul (Int.add PI15 1) 1000
  let t1 : ℝ := (x1 : ℝ) / (S18 : ℝ)
  have ht1_eq : t1 = ((PI15 : ℝ) + 1) / (S15 : ℝ) := by
    dsimp [t1, x1]; norm_num [PI15, S15, S18]
  have ht1_le : |t1| ≤ 16 / 5 := by rw [ht1_eq]; norm_num [PI15, S15]
  have hsin_t1 : Real.sin t1 < 0 := by
    have hsum := (sumTerms_sinPoly_bounds hS18_pos x1 16).2
    have hS18_cast : ((1000000000000000000 : Nat) : ℝ) = (S18 : ℝ) := by norm_num [S18]
    rw [hS18_cast] at hsum
    have htay := mul_le_mul_of_nonneg_right ((cos_sin_taylor_bounds 16).2 t1)
      (by norm_num [S18] : (0 : ℝ) ≤ (S18 : ℝ))
    have hpow : |t1| ^ 33 / (Nat.factorial 33 : ℝ) * (S18 : ℝ) ≤ 1 := by
      have hp : |t1| ^ 33 ≤ (16 / 5 : ℝ) ^ 33 := pow_le_pow_left₀ (abs_nonneg _) ht1_le 33
      calc
        |t1| ^ 33 / (Nat.factorial 33 : ℝ) * (S18 : ℝ)
            ≤ (16 / 5 : ℝ) ^ 33 / (Nat.factorial 33 : ℝ) * (S18 : ℝ) := by gcongr
        _ ≤ 1 := h33
    have hhi_real : (sumTerms (sinPolyTermScaled 1000000000000000000 x1) 16 : ℝ) + 17 < 0 := by
      exact_mod_cast hsHi
    have habs := le_abs_self (Real.sin t1 - sinPoly 16 t1)
    have hS18p : (0 : ℝ) < (S18 : ℝ) := by norm_num [S18]
    have hprod_neg : Real.sin t1 * (S18 : ℝ) < 0 := by nlinarith
    by_contra hnn
    have := mul_nonneg (not_lt.mp hnn) hS18p.le
    linarith
  have hpi_lt : Real.pi < t1 := by
    by_contra hge
    have hle : t1 ≤ Real.pi := le_of_not_gt hge
    have hnn : 0 ≤ Real.sin t1 :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by rw [ht1_eq]; norm_num [PI15, S15]) hle
    linarith
  let x0 : Int := Int.mul PI15 1000
  let t0 : ℝ := (x0 : ℝ) / (S18 : ℝ)
  have ht0_eq : t0 = (PI15 : ℝ) / (S15 : ℝ) := by
    dsimp [t0, x0]; norm_num [PI15, S15, S18]
  have ht0_le : |t0| ≤ 16 / 5 := by rw [ht0_eq]; norm_num [PI15, S15]
  have hsin_t0 : 0 < Real.sin t0 := by
    have hsum := (sumTerms_sinPoly_bounds hS18_pos x0 16).1
    have hS18_cast : ((1000000000000000000 : Nat) : ℝ) = (S18 : ℝ) := by norm_num [S18]
    rw [hS18_cast] at hsum
    have htay := mul_le_mul_of_nonneg_right ((cos_sin_taylor_bounds 16).2 t0)
      (by norm_num [S18] : (0 : ℝ) ≤ (S18 : ℝ))
    have hpow : |t0| ^ 33 / (Nat.factorial 33 : ℝ) * (S18 : ℝ) ≤ 1 := by
      have hp : |t0| ^ 33 ≤ (16 / 5 : ℝ) ^ 33 := pow_le_pow_left₀ (abs_nonneg _) ht0_le 33
      calc
        |t0| ^ 33 / (Nat.factorial 33 : ℝ) * (S18 : ℝ)
            ≤ (16 / 5 : ℝ) ^ 33 / (Nat.factorial 33 : ℝ) * (S18 : ℝ) := by gcongr
        _ ≤ 1 := h33
    have hlo_real : (1 : ℝ) < (sumTerms (sinPolyTermScaled 1000000000000000000 x0) 16 : ℝ) := by
      exact_mod_cast hsLo
    have habs := neg_le_abs (Real.sin t0 - sinPoly 16 t0)
    have hS18p : (0 : ℝ) < (S18 : ℝ) := by norm_num [S18]
    have hprod_pos : 0 < Real.sin t0 * (S18 : ℝ) := by nlinarith
    by_contra hnp
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hnp) hS18p.le
    linarith
  have ht0_lt_pi : t0 < Real.pi := by
    by_contra hle
    have hge : Real.pi ≤ t0 := le_of_not_gt hle
    have ht0_lt_2pi : t0 ≤ 2 * Real.pi := by
      have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have : t0 < 4 := by rw [ht0_eq]; norm_num [PI15, S15]
      linarith
    have hnn : 0 ≤ Real.sin (t0 - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hnn
    linarith
  have hS15_pos : (0 : ℝ) < (S15 : ℝ) := by norm_num [S15]
  rw [ht1_eq, lt_div_iff₀ hS15_pos] at hpi_lt
  rw [ht0_eq, div_lt_iff₀ hS15_pos] at ht0_lt_pi
  exact ⟨ht0_lt_pi, hpi_lt⟩

lemma pi_lt_22_div_7 : Real.pi < 22 / 7 := by
  have h := pi_S15_bounds.2
  have hnum : ((PI15 : ℝ) + 1) / (S15 : ℝ) < 22 / 7 := by norm_num [PI15, S15]
  have hS15_pos : (0 : ℝ) < (S15 : ℝ) := by norm_num [S15]
  have : Real.pi < ((PI15 : ℝ) + 1) / (S15 : ℝ) := (lt_div_iff₀ hS15_pos).mpr h
  exact this.trans hnum

end TaylorAndPi

/-! ### Section 4: Interval Soundness of `trigIV15`, `uniformIV15`, and Adaptive Dyadic Trees -/

section IntervalAndTreeSoundness

def IV15Mem (v : IV) (x : ℝ) : Prop :=
  (v.1 : ℝ) ≤ x * (S15 : ℝ) ∧ x * (S15 : ℝ) ≤ (v.2 : ℝ)

lemma S15_pos_real : (0 : ℝ) < (S15 : ℝ) := by norm_num [S15]
lemma S15_pos_int : (0 : Int) < S15 := by norm_num [S15]

theorem trigIV15_mem (p q : Nat) (hq : 0 < q) :
    IV15Mem (trigIV15 p q).1 (Real.cos (Real.pi * (p : ℝ) / (q : ℝ))) ∧
    IV15Mem (trigIV15 p q).2 (Real.sin (Real.pi * (p : ℝ) / (q : ℝ))) := by
  have haux := checkCertAux_true
  unfold checkCertAux at haux
  simp only [Bool.and_eq_true, Nat.ble_eq] at haux
  rcases haux with ⟨⟨⟨_, hrem28⟩, hrem29⟩, _⟩
  let qI : Int := (q : Int)
  let pI : Int := (p : Int)
  let twoQ : Int := 2 * qI
  have hqI_pos : (0 : Int) < qI := by dsimp [qI]; exact_mod_cast hq
  have h2q_pos : (0 : Int) < twoQ := by dsimp [twoQ]; omega
  let rMod : Int := (pI + qI) % twoQ
  let kDiv : Int := (pI + qI).ediv twoQ
  let pRed : Int := rMod - qI
  have hmod_nn : 0 ≤ rMod := Int.emod_nonneg _ h2q_pos.ne'
  have hmod_lt : rMod < twoQ := Int.emod_lt_of_pos _ h2q_pos
  have hpRed_lo : -qI ≤ pRed := by dsimp [pRed, twoQ] at *; omega
  have hpRed_hi : pRed ≤ qI := by dsimp [pRed, twoQ] at *; omega
  have hdiv_mod : twoQ * kDiv + rMod = pI + qI := Int.mul_ediv_add_emod (pI + qI) twoQ
  have hp_rel : (pI : ℝ) = (pRed : ℝ) + (kDiv : ℝ) * (2 * (qI : ℝ)) := by
    have h1 : pI = pRed + kDiv * (2 * qI) := by dsimp [pRed, twoQ] at *; linarith
    exact_mod_cast h1
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqI_cast : (qI : ℝ) = (q : ℝ) := by dsimp [qI]; norm_num
  have hpI_cast : (pI : ℝ) = (p : ℝ) := by dsimp [pI]; norm_num
  have hangle : Real.pi * (p : ℝ) / (q : ℝ) =
      Real.pi * (pRed : ℝ) / (q : ℝ) + (kDiv : ℝ) * (2 * Real.pi) := by
    rw [← hpI_cast, hp_rel, hqI_cast]
    have hne := hqR_pos.ne'
    field_simp [hne]
  have hcos_eq : Real.cos (Real.pi * (p : ℝ) / (q : ℝ)) =
      Real.cos (Real.pi * (pRed : ℝ) / (q : ℝ)) := by
    rw [hangle]; exact Real.cos_add_int_mul_two_pi _ kDiv
  have hsin_eq : Real.sin (Real.pi * (p : ℝ) / (q : ℝ)) =
      Real.sin (Real.pi * (pRed : ℝ) / (q : ℝ)) := by
    rw [hangle]; exact Real.sin_add_int_mul_two_pi _ kDiv
  let x : Int := fDiv (PI15 * pRed) qI
  let t : ℝ := (x : ℝ) / (S15 : ℝ)
  let θRed : ℝ := Real.pi * (pRed : ℝ) / (q : ℝ)
  have hratio_abs : |(pRed : ℝ) / (q : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hqR_pos, div_le_one hqR_pos]
    rw [abs_le]
    exact ⟨by rw [← hqI_cast]; exact_mod_cast hpRed_lo,
           by rw [← hqI_cast]; exact_mod_cast hpRed_hi⟩
  rcases fDiv_bounds hqI_pos (p := PI15 * pRed) with ⟨hfx_lo, hfx_hi⟩
  rw [hqI_cast] at hfx_lo hfx_hi
  have hfx_lo' : (x : ℝ) ≤ (PI15 : ℝ) * ((pRed : ℝ) / (q : ℝ)) := by
    rw [mul_div_assoc']; exact (le_div_iff₀ hqR_pos).mpr (by simpa using hfx_lo)
  have hfx_hi' : (PI15 : ℝ) * ((pRed : ℝ) / (q : ℝ)) ≤ (x : ℝ) + 1 := by
    rw [mul_div_assoc']; exact (div_le_iff₀ hqR_pos).mpr (by simpa using hfx_hi)
  have hpi_diff : |Real.pi * (S15 : ℝ) - (PI15 : ℝ)| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith [pi_S15_bounds.1], by linarith [pi_S15_bounds.2]⟩
  have harg_err : |(x : ℝ) - θRed * (S15 : ℝ)| ≤ 2 := by
    have hθS : θRed * (S15 : ℝ) = (Real.pi * (S15 : ℝ)) * ((pRed : ℝ) / (q : ℝ)) := by
      dsimp [θRed]; ring
    have h1 : |(x : ℝ) - (PI15 : ℝ) * ((pRed : ℝ) / (q : ℝ))| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |(PI15 : ℝ) * ((pRed : ℝ) / (q : ℝ)) - θRed * (S15 : ℝ)| ≤ 1 := by
      rw [hθS]
      have : (PI15 : ℝ) * ((pRed : ℝ) / (q : ℝ)) - Real.pi * (S15 : ℝ) * ((pRed : ℝ) / (q : ℝ)) =
          -((Real.pi * (S15 : ℝ) - (PI15 : ℝ)) * ((pRed : ℝ) / (q : ℝ))) := by ring
      rw [this, abs_neg, abs_mul]
      nlinarith [abs_nonneg ((pRed : ℝ) / (q : ℝ))]
    calc
      |(x : ℝ) - θRed * (S15 : ℝ)|
          ≤ |(x : ℝ) - (PI15 : ℝ) * ((pRed : ℝ) / (q : ℝ))| +
            |(PI15 : ℝ) * ((pRed : ℝ) / (q : ℝ)) - θRed * (S15 : ℝ)| := abs_sub_le _ _ _
      _ ≤ 2 := by linarith
  have ht_err : |t - θRed| * (S15 : ℝ) ≤ 2 := by
    have : (t - θRed) * (S15 : ℝ) = (x : ℝ) - θRed * (S15 : ℝ) := by
      dsimp [t]; have := S15_pos_real.ne'; field_simp
    rw [← abs_of_pos S15_pos_real, ← abs_mul, this]
    exact harg_err
  have ht_bound : |t| ≤ 16 / 5 := by
    have hPI_pos : (0 : ℝ) < (PI15 : ℝ) := by norm_num [PI15]
    have hx_abs : |(x : ℝ)| ≤ (PI15 : ℝ) + 1 := by
      have hp_abs : |(PI15 : ℝ) * ((pRed : ℝ) / (q : ℝ))| ≤ (PI15 : ℝ) := by
        rw [abs_mul, abs_of_pos hPI_pos]
        exact mul_le_of_le_one_right hPI_pos.le hratio_abs
      rw [abs_le] at hp_abs ⊢
      constructor <;> linarith
    dsimp [t]
    rw [abs_div, abs_of_pos S15_pos_real, div_le_iff₀ S15_pos_real]
    have : (PI15 : ℝ) + 1 ≤ 16 / 5 * (S15 : ℝ) := by norm_num [PI15, S15]
    linarith
  have h28 : |t| ^ 28 / (Nat.factorial 28 : ℝ) * (S15 : ℝ) ≤ 1 := by
    have hp : |t| ^ 28 ≤ (16 / 5 : ℝ) ^ 28 := pow_le_pow_left₀ (abs_nonneg _) ht_bound 28
    have hnat : ((16 ^ 28 * 1000000000000000 : Nat) : ℝ) ≤ ((5 ^ 28 * natFact 28 : Nat) : ℝ) := by
      exact_mod_cast hrem28
    rw [natFact_eq] at hnat
    push_cast at hnat
    have hS15_eq : (S15 : ℝ) = (1000000000000000 : ℝ) := by norm_num [S15]
    have hden : (0 : ℝ) < (5 : ℝ) ^ 28 * (Nat.factorial 28 : ℝ) := by positivity
    calc
      |t| ^ 28 / (Nat.factorial 28 : ℝ) * (S15 : ℝ)
          ≤ (16 / 5 : ℝ) ^ 28 / (Nat.factorial 28 : ℝ) * (S15 : ℝ) := by gcongr
      _ ≤ 1 := by
          rw [hS15_eq, div_pow, div_div, div_mul_eq_mul_div, div_le_one hden]
          linarith
  have h29 : |t| ^ 29 / (Nat.factorial 29 : ℝ) * (S15 : ℝ) ≤ 1 := by
    have hp : |t| ^ 29 ≤ (16 / 5 : ℝ) ^ 29 := pow_le_pow_left₀ (abs_nonneg _) ht_bound 29
    have hnat : ((16 ^ 29 * 1000000000000000 : Nat) : ℝ) ≤ ((5 ^ 29 * natFact 29 : Nat) : ℝ) := by
      exact_mod_cast hrem29
    rw [natFact_eq] at hnat
    push_cast at hnat
    have hS15_eq : (S15 : ℝ) = (1000000000000000 : ℝ) := by norm_num [S15]
    have hden : (0 : ℝ) < (5 : ℝ) ^ 29 * (Nat.factorial 29 : ℝ) := by positivity
    calc
      |t| ^ 29 / (Nat.factorial 29 : ℝ) * (S15 : ℝ)
          ≤ (16 / 5 : ℝ) ^ 29 / (Nat.factorial 29 : ℝ) * (S15 : ℝ) := by gcongr
      _ ≤ 1 := by
          rw [hS15_eq, div_pow, div_div, div_mul_eq_mul_div, div_le_one hden]
          linarith
  have hS15_nat : 0 < (1000000000000000 : Nat) := by decide
  have hS15_cast : ((1000000000000000 : Nat) : ℝ) = (S15 : ℝ) := by norm_num [S15]
  rcases sumTerms_cosPoly_bounds hS15_nat x 14 with ⟨hc_sum_lo, hc_sum_hi⟩
  rcases sumTerms_sinPoly_bounds hS15_nat x 14 with ⟨hs_sum_lo, hs_sum_hi⟩
  rw [hS15_cast] at hc_sum_lo hc_sum_hi hs_sum_lo hs_sum_hi
  have hcos_tay : |Real.cos t - cosPoly 14 t| * (S15 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((cos_sin_taylor_bounds 14).1 t) S15_pos_real.le).trans h28
  have hsin_tay : |Real.sin t - sinPoly 14 t| * (S15 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((cos_sin_taylor_bounds 14).2 t) S15_pos_real.le).trans h29
  have hcos_lip : |Real.cos t - Real.cos θRed| * (S15 : ℝ) ≤ 2 :=
    (mul_le_mul_of_nonneg_right (abs_cos_sub_cos_le t θRed) S15_pos_real.le).trans ht_err
  have hsin_lip : |Real.sin t - Real.sin θRed| * (S15 : ℝ) ≤ 2 :=
    (mul_le_mul_of_nonneg_right (abs_sin_sub_sin_le t θRed) S15_pos_real.le).trans ht_err
  have hcos_tay1 := mul_le_mul_of_nonneg_right (le_abs_self (Real.cos t - cosPoly 14 t)) S15_pos_real.le
  have hcos_tay2 := mul_le_mul_of_nonneg_right (neg_le_abs (Real.cos t - cosPoly 14 t)) S15_pos_real.le
  have hsin_tay1 := mul_le_mul_of_nonneg_right (le_abs_self (Real.sin t - sinPoly 14 t)) S15_pos_real.le
  have hsin_tay2 := mul_le_mul_of_nonneg_right (neg_le_abs (Real.sin t - sinPoly 14 t)) S15_pos_real.le
  have hcos_lip1 := mul_le_mul_of_nonneg_right (le_abs_self (Real.cos t - Real.cos θRed)) S15_pos_real.le
  have hcos_lip2 := mul_le_mul_of_nonneg_right (neg_le_abs (Real.cos t - Real.cos θRed)) S15_pos_real.le
  have hsin_lip1 := mul_le_mul_of_nonneg_right (le_abs_self (Real.sin t - Real.sin θRed)) S15_pos_real.le
  have hsin_lip2 := mul_le_mul_of_nonneg_right (neg_le_abs (Real.sin t - Real.sin θRed)) S15_pos_real.le
  rw [hcos_eq, hsin_eq]
  have htrig_def : trigIV15 p q =
      ((sumTerms (cosPolyTermScaled 1000000000000000 x) 14 - 4,
        sumTerms (cosPolyTermScaled 1000000000000000 x) 14 + 18),
       (sumTerms (sinPolyTermScaled 1000000000000000 x) 14 - 4,
        sumTerms (sinPolyTermScaled 1000000000000000 x) 14 + 18)) := rfl
  rw [htrig_def]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith

lemma quotientIV15_mem {u : IV} {y : ℝ} (hu : IV15Mem u y)
    {p q : Nat} (hp : 0 < p) (hq : 0 < q) :
    IV15Mem (quotientIV15 u p q) (y / (Real.pi * (p : ℝ) / (q : ℝ))) := by
  unfold quotientIV15 IV15Mem
  simp only [iMin_eq, iMax_eq, int_mul_eq, int_add_eq, Int.ofNat_eq_natCast]
  let qS : Int := S15 * (q : Int)
  let pI : Int := (p : Int)
  let d0 : Int := PI15 * pI
  let d1 : Int := (PI15 + 1) * pI
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqS_pos : (0 : ℝ) < (qS : ℝ) := by
    dsimp [qS]; push_cast; exact mul_pos S15_pos_real hqR
  have hd0_pos_int : (0 : Int) < d0 := by
    dsimp [d0, pI]; have : (0 : Int) < PI15 := by norm_num [PI15]
    exact mul_pos this (by exact_mod_cast hp)
  have hd1_pos_int : (0 : Int) < d1 := by
    dsimp [d1, pI]; have : (0 : Int) < PI15 + 1 := by norm_num [PI15]
    exact mul_pos this (by exact_mod_cast hp)
  let D : ℝ := Real.pi * (S15 : ℝ) * (p : ℝ)
  have hD_lo : (d0 : ℝ) < D := by
    dsimp [d0, pI, D]; push_cast; exact mul_lt_mul_of_pos_right pi_S15_bounds.1 hpR
  have hD_hi : D < (d1 : ℝ) := by
    dsimp [d1, pI, D]; push_cast; exact mul_lt_mul_of_pos_right pi_S15_bounds.2 hpR
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd0_pos_int
  have hd1_pos : (0 : ℝ) < (d1 : ℝ) := by exact_mod_cast hd1_pos_int
  have hD_pos : 0 < D := hd0_pos.trans hD_lo
  have hrew : y / (Real.pi * (p : ℝ) / (q : ℝ)) * (S15 : ℝ) = (y * (S15 : ℝ) * (qS : ℝ)) / D := by
    dsimp [qS, D]; push_cast
    have h1 := hpR.ne'; have h2 := hqR.ne'; have h3 := Real.pi_ne_zero; have h4 := S15_pos_real.ne'
    field_simp [h1, h2, h3, h4]
  rw [hrew]
  let Yq : ℝ := y * (S15 : ℝ) * (qS : ℝ)
  have hu1_le : ((u.1 * qS : Int) : ℝ) ≤ Yq := by
    dsimp [Yq]; push_cast; exact mul_le_mul_of_nonneg_right hu.1 hqS_pos.le
  have hu2_ge : Yq ≤ ((u.2 * qS : Int) : ℝ) := by
    dsimp [Yq]; push_cast; exact mul_le_mul_of_nonneg_right hu.2 hqS_pos.le
  have hf10 : (fDiv (u.1 * qS) d0 : ℝ) ≤ ((u.1 * qS : Int) : ℝ) / (d0 : ℝ) :=
    (le_div_iff₀ hd0_pos).mpr (fDiv_bounds hd0_pos_int).1
  have hf11 : (fDiv (u.1 * qS) d1 : ℝ) ≤ ((u.1 * qS : Int) : ℝ) / (d1 : ℝ) :=
    (le_div_iff₀ hd1_pos).mpr (fDiv_bounds hd1_pos_int).1
  have hc20 : ((u.2 * qS : Int) : ℝ) / (d0 : ℝ) ≤ (cDiv (u.2 * qS) d0 : ℝ) :=
    (div_le_iff₀ hd0_pos).mpr (cDiv_ge hd0_pos_int)
  have hc21 : ((u.2 * qS : Int) : ℝ) / (d1 : ℝ) ≤ (cDiv (u.2 * qS) d1 : ℝ) :=
    (div_le_iff₀ hd1_pos).mpr (cDiv_ge hd1_pos_int)
  have hlo_min10 : ((min (min (fDiv (u.1 * qS) d0) (fDiv (u.1 * qS) d1))
      (min (fDiv (u.2 * qS) d0) (fDiv (u.2 * qS) d1)) : Int) : ℝ) ≤ (fDiv (u.1 * qS) d0 : ℝ) :=
    Int.cast_le.mpr (le_trans (min_le_left _ _) (min_le_left _ _))
  have hlo_min11 : ((min (min (fDiv (u.1 * qS) d0) (fDiv (u.1 * qS) d1))
      (min (fDiv (u.2 * qS) d0) (fDiv (u.2 * qS) d1)) : Int) : ℝ) ≤ (fDiv (u.1 * qS) d1 : ℝ) :=
    Int.cast_le.mpr (le_trans (min_le_left _ _) (min_le_right _ _))
  have hhi_max20 : (cDiv (u.2 * qS) d0 : ℝ) ≤
      ((max (max (cDiv (u.1 * qS) d0) (cDiv (u.1 * qS) d1))
           (max (cDiv (u.2 * qS) d0) (cDiv (u.2 * qS) d1)) : Int) : ℝ) :=
    Int.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
  have hhi_max21 : (cDiv (u.2 * qS) d1 : ℝ) ≤
      ((max (max (cDiv (u.1 * qS) d0) (cDiv (u.1 * qS) d1))
           (max (cDiv (u.2 * qS) d0) (cDiv (u.2 * qS) d1)) : Int) : ℝ) :=
    Int.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨?_, ?_⟩
  · by_cases h1 : 0 ≤ ((u.1 * qS : Int) : ℝ)
    · have hdiv1 : ((u.1 * qS : Int) : ℝ) / (d1 : ℝ) ≤ ((u.1 * qS : Int) : ℝ) / D :=
        div_le_div_of_nonneg_left h1 hD_pos hD_hi.le
      have hdiv2 : ((u.1 * qS : Int) : ℝ) / D ≤ Yq / D :=
        div_le_div_of_nonneg_right hu1_le hD_pos.le
      exact hlo_min11.trans (hf11.trans (hdiv1.trans hdiv2))
    · have h1' : ((u.1 * qS : Int) : ℝ) ≤ 0 := le_of_not_ge h1
      have hdiv1 : ((u.1 * qS : Int) : ℝ) / (d0 : ℝ) ≤ ((u.1 * qS : Int) : ℝ) / D := by
        rw [div_le_div_iff₀ hd0_pos hD_pos]; nlinarith
      have hdiv2 : ((u.1 * qS : Int) : ℝ) / D ≤ Yq / D :=
        div_le_div_of_nonneg_right hu1_le hD_pos.le
      exact hlo_min10.trans (hf10.trans (hdiv1.trans hdiv2))
  · by_cases h2 : 0 ≤ ((u.2 * qS : Int) : ℝ)
    · have hdiv1 : Yq / D ≤ ((u.2 * qS : Int) : ℝ) / D :=
        div_le_div_of_nonneg_right hu2_ge hD_pos.le
      have hdiv2 : ((u.2 * qS : Int) : ℝ) / D ≤ ((u.2 * qS : Int) : ℝ) / (d0 : ℝ) :=
        div_le_div_of_nonneg_left h2 hd0_pos hD_lo.le
      exact (hdiv1.trans (hdiv2.trans hc20)).trans hhi_max20
    · have h2' : ((u.2 * qS : Int) : ℝ) ≤ 0 := le_of_not_ge h2
      have hdiv1 : Yq / D ≤ ((u.2 * qS : Int) : ℝ) / D :=
        div_le_div_of_nonneg_right hu2_ge hD_pos.le
      have hdiv2 : ((u.2 * qS : Int) : ℝ) / D ≤ ((u.2 * qS : Int) : ℝ) / (d1 : ℝ) := by
        rw [div_le_div_iff₀ hD_pos hd1_pos]; nlinarith
      exact (hdiv1.trans (hdiv2.trans hc21)).trans hhi_max21

noncomputable def freqTheta (p q : Nat) : ℝ := Real.pi * (p : ℝ) / (q : ℝ)
noncomputable def uniformRe (p q : Nat) : ℝ := Real.sin (freqTheta p q) / freqTheta p q
noncomputable def uniformIm (p q : Nat) : ℝ := (1 - Real.cos (freqTheta p q)) / freqTheta p q

lemma uniformIV15_mem {p q : Nat} (hp : 0 < p) (hq : 0 < q) :
    IV15Mem (uniformIV15 p q).1 (uniformRe p q) ∧
    IV15Mem (uniformIV15 p q).2 (uniformIm p q) := by
  unfold uniformIV15 uniformRe uniformIm freqTheta
  rcases trigIV15_mem p q hq with ⟨hc, hs⟩
  refine ⟨quotientIV15_mem hs hp hq, ?_⟩
  have h1mc : IV15Mem (Int.sub S15 (trigIV15 p q).1.2, Int.sub S15 (trigIV15 p q).1.1)
      (1 - Real.cos (Real.pi * (p : ℝ) / (q : ℝ))) := by
    unfold IV15Mem at hc ⊢
    change ((S15 - (trigIV15 p q).1.2 : Int) : ℝ) ≤ _ ∧
           _ ≤ ((S15 - (trigIV15 p q).1.1 : Int) : ℝ)
    push_cast
    constructor <;> linarith
  exact quotientIV15_mem h1mc hp hq

lemma mixIV15_mem {u v : IV} {x y : ℝ} (hu : IV15Mem u x) (hv : IV15Mem v y)
    {aNum bDen : Int} (ha : 0 ≤ aNum) (hab : aNum ≤ bDen) (hb : 0 < bDen) :
    IV15Mem (mixIV15 u v aNum bDen)
      (((aNum : ℝ) / (bDen : ℝ)) * x + (1 - (aNum : ℝ) / (bDen : ℝ)) * y) := by
  unfold mixIV15 IV15Mem
  simp only [int_sub_eq, int_add_eq, int_mul_eq]
  have hbR : (0 : ℝ) < (bDen : ℝ) := by exact_mod_cast hb
  have haR : (0 : ℝ) ≤ (aNum : ℝ) := by exact_mod_cast ha
  have hbaR : (0 : ℝ) ≤ (bDen : ℝ) - (aNum : ℝ) := sub_nonneg.mpr (by exact_mod_cast hab)
  have hfl := (fDiv_bounds hb (p := u.1 * aNum + v.1 * (bDen - aNum))).1
  have hcl := cDiv_ge hb (p := u.2 * aNum + v.2 * (bDen - aNum))
  have hrew : (((aNum : ℝ) / (bDen : ℝ)) * x + (1 - (aNum : ℝ) / (bDen : ℝ)) * y) *
      (S15 : ℝ) * (bDen : ℝ) =
      (x * (S15 : ℝ)) * (aNum : ℝ) + (y * (S15 : ℝ)) * ((bDen : ℝ) - (aNum : ℝ)) := by
    have := hbR.ne'; field_simp
  push_cast at hfl hcl
  refine ⟨?_, ?_⟩ <;> nlinarith [hu.1, hu.2, hv.1, hv.2]

lemma isqrtCert_sound {xIV yIV : IV} {r : Int} {x y : ℝ}
    (hx : IV15Mem xIV x) (hy : IV15Mem yIV y)
    (hcert : isqrtCert xIV yIV = some r) :
    vecNorm x y * (S15 : ℝ) ≤ (r : ℝ) := by
  unfold isqrtCert at hcert
  let ax : Int := Int.ofNat (Nat.max xIV.1.natAbs xIV.2.natAbs)
  let ay : Int := Int.ofNat (Nat.max yIV.1.natAbs yIV.2.natAbs)
  let s2 : Int := Int.add (Int.mul ax ax) (Int.mul ay ay)
  let g0 : Int := Int.add (Int.add (iMax ax ay) (fDiv (iMin ax ay) 2)) 1
  let rCand : Int := if iBle s2 0 then 0 else newtonSqrt s2 4 g0
  change (if (iBle 0 rCand && iBle s2 (Int.mul rCand rCand)) = true then some rCand else none) =
    some r at hcert
  by_cases hcond : (iBle 0 rCand && iBle s2 (Int.mul rCand rCand)) = true
  · simp only [hcond, ↓reduceIte] at hcert
    injection hcert with hr_eq
    subst hr_eq
    simp only [Bool.and_eq_true, iBle_iff] at hcond
    rcases hcond with ⟨hr_nn, hs2_le⟩
    have hax_abs : |x * (S15 : ℝ)| ≤ (ax : ℝ) := by
      rw [abs_le]
      have h1 : -(ax : Int) ≤ xIV.1 := by
        have : xIV.1.natAbs ≤ Nat.max xIV.1.natAbs xIV.2.natAbs := Nat.le_max_left _ _
        dsimp [ax]; omega
      have h2 : xIV.2 ≤ (ax : Int) := by
        have : xIV.2.natAbs ≤ Nat.max xIV.1.natAbs xIV.2.natAbs := Nat.le_max_right _ _
        dsimp [ax]; omega
      exact ⟨le_trans (by exact_mod_cast h1) hx.1, le_trans hx.2 (by exact_mod_cast h2)⟩
    have hay_abs : |y * (S15 : ℝ)| ≤ (ay : ℝ) := by
      rw [abs_le]
      have h1 : -(ay : Int) ≤ yIV.1 := by
        have : yIV.1.natAbs ≤ Nat.max yIV.1.natAbs yIV.2.natAbs := Nat.le_max_left _ _
        dsimp [ay]; omega
      have h2 : yIV.2 ≤ (ay : Int) := by
        have : yIV.2.natAbs ≤ Nat.max yIV.1.natAbs yIV.2.natAbs := Nat.le_max_right _ _
        dsimp [ay]; omega
      exact ⟨le_trans (by exact_mod_cast h1) hy.1, le_trans hy.2 (by exact_mod_cast h2)⟩
    have hsq_x : (x * (S15 : ℝ)) ^ 2 ≤ (ax : ℝ) ^ 2 := by
      rw [← sq_abs (x * (S15 : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) hax_abs 2
    have hsq_y : (y * (S15 : ℝ)) ^ 2 ≤ (ay : ℝ) ^ 2 := by
      rw [← sq_abs (y * (S15 : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) hay_abs 2
    have hs2_real : (ax : ℝ) ^ 2 + (ay : ℝ) ^ 2 ≤ (rCand : ℝ) ^ 2 := by
      have h1 : (s2 : ℝ) ≤ ((Int.mul rCand rCand : Int) : ℝ) := by exact_mod_cast hs2_le
      dsimp [s2] at h1
      simp only [Int.cast_add, Int.cast_mul] at h1
      nlinarith
    have hrR_nn : (0 : ℝ) ≤ (rCand : ℝ) := by exact_mod_cast hr_nn
    rw [mul_comm (vecNorm x y), ← vecNorm_smul S15_pos_real.le, vecNorm, Real.sqrt_le_iff]
    refine ⟨hrR_nn, ?_⟩
    nlinarith
  · simp only [hcond] at hcert; contradiction

/-! #### Continuous Functions `F0`, `Phi`, and `Gs` -/

noncomputable def F0Term (f : FreqSpec) (u : ℝ) : ℝ :=
  let c := Real.cos (freqTheta f.p f.q * u)
  match f.phase with
  | none => ((f.a : ℝ) / (M6 : ℝ)) * c
  | some _ => -(((f.a : ℝ) / (M6 : ℝ)) * c)

noncomputable def F0List : List FreqSpec → ℝ → ℝ
  | [], _ => (A0_INT : ℝ) / (M6 : ℝ)
  | f :: fs, u => F0Term f u + F0List fs u

noncomputable def F0 (u : ℝ) : ℝ := F0List bridgeFreqs u

noncomputable def PhiTerm (f : FreqSpec) (z : ℝ × ℝ) : ℝ :=
  match f.phase with
  | none => ((f.a : ℝ) / (M6 : ℝ)) * vecNorm z.1 z.2
  | some (r, v) => -(((r : ℝ) * z.1 + (v : ℝ) * z.2) / (M6 : ℝ))

noncomputable def PhiList : List FreqSpec → List (ℝ × ℝ) → ℝ
  | f :: fs, z :: zs => PhiTerm f z + PhiList fs zs
  | _, _ => 0

noncomputable def Phi (zs : List (ℝ × ℝ)) : ℝ := PhiList bridgeFreqs zs

noncomputable def mixVec (s : ℝ) (f : FreqSpec) (y : ℝ) : ℝ × ℝ :=
  (s * uniformRe f.p f.q + (1 - s) * Real.cos (freqTheta f.p f.q * y),
   s * uniformIm f.p f.q + (1 - s) * Real.sin (freqTheta f.p f.q * y))

noncomputable def Gs (s y : ℝ) : ℝ :=
  (A0_INT : ℝ) / (M6 : ℝ) + Phi (bridgeFreqs.map (fun f => mixVec s f y))

noncomputable def G1Val : ℝ :=
  (A0_INT : ℝ) / (M6 : ℝ) + Phi (bridgeFreqs.map (fun f => (uniformRe f.p f.q, uniformIm f.p f.q)))

noncomputable def tVal : ℝ := (T_NUM : ℝ) / (T_DEN : ℝ)
noncomputable def alphaVal : ℝ := 7396 / 10000

lemma Gs_one_eq (y : ℝ) : Gs 1 y = G1Val := by
  unfold Gs G1Val
  congr 2
  apply List.map_congr_left
  intro f _
  simp [mixVec]

lemma F0_neg (u : ℝ) : F0 (-u) = F0 u := by
  unfold F0
  suffices ∀ fs : List FreqSpec, F0List fs (-u) = F0List fs u from this bridgeFreqs
  intro fs
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [F0List, F0Term, mul_neg, Real.cos_neg, ih]

/-! #### 1D Second-Order Taylor & 2D Complex Chord Interpolation Bound -/

private lemma taylor1_rem_at {g g' g'' : ℝ → ℝ} {B : ℝ}
    (hd1 : ∀ t, HasDerivAt g (g' t) t)
    (hd2 : ∀ t, HasDerivAt g' (g'' t) t)
    (hb : ∀ t, |g'' t| ≤ B) (x y : ℝ) :
    |g y - (g x + g' x * (y - x))| ≤ B * (y - x) ^ 2 / 2 := by
  rcases eq_or_ne y x with rfl | hyx
  · simp
  let H : ℝ → ℝ := fun t => g y - (g t + g' t * (y - t))
  let P : ℝ → ℝ := fun t => (y - t) ^ 2
  have hH_deriv : ∀ t, HasDerivAt H (-(g'' t * (y - t))) t := fun t => by
    have hyt : HasDerivAt (fun s => y - s) (-1) t := (hasDerivAt_id t).const_sub y
    exact ((hasDerivAt_const t (g y)).sub ((hd1 t).add ((hd2 t).mul hyt))).congr_deriv (by ring)
  have hP_deriv : ∀ t, HasDerivAt P (-2 * (y - t)) t := fun t =>
    (((hasDerivAt_id t).const_sub y).fun_pow 2).congr_deriv (by simp only [id_eq]; ring)
  have hHy : H y = 0 := by simp [H]
  have hPy : P y = 0 := by simp [P]
  have hex : ∃ c, H x = g'' c / 2 * (y - x) ^ 2 := by
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · rcases exists_ratio_hasDerivAt_eq_ratio_slope H _ hlt
        (fun t _ => (hH_deriv t).continuousAt.continuousWithinAt) (fun t _ => hH_deriv t)
        P _ (fun t _ => (hP_deriv t).continuousAt.continuousWithinAt) (fun t _ => hP_deriv t)
        with ⟨c, hc, hrat⟩
      have hne : y - c ≠ 0 := sub_ne_zero.mpr hc.1.ne
      have heq : (y - x) ^ 2 * -(g'' c * (y - c)) = H x * (-2 * (y - c)) := by
        simpa [hPy, hHy, P] using hrat
      refine ⟨c, ?_⟩
      calc
        H x = (H x * (-2 * (y - c))) / (-2 * (y - c)) := by field_simp [hne]
        _ = ((y - x) ^ 2 * -(g'' c * (y - c))) / (-2 * (y - c)) := by rw [← heq]
        _ = g'' c / 2 * (y - x) ^ 2 := by field_simp [hne]
    · rcases exists_ratio_hasDerivAt_eq_ratio_slope H _ hgt
        (fun t _ => (hH_deriv t).continuousAt.continuousWithinAt) (fun t _ => hH_deriv t)
        P _ (fun t _ => (hP_deriv t).continuousAt.continuousWithinAt) (fun t _ => hP_deriv t)
        with ⟨c, hc, hrat⟩
      have hne : y - c ≠ 0 := sub_ne_zero.mpr hc.2.ne'
      have heq : -((y - x) ^ 2) * -(g'' c * (y - c)) = -(H x) * (-2 * (y - c)) := by
        simpa [hPy, hHy, P] using hrat
      refine ⟨c, ?_⟩
      calc
        H x = (-(H x) * (-2 * (y - c))) / (2 * (y - c)) := by field_simp [hne]
        _ = (-((y - x) ^ 2) * -(g'' c * (y - c))) / (2 * (y - c)) := by rw [← heq]
        _ = g'' c / 2 * (y - x) ^ 2 := by field_simp [hne]
  rcases hex with ⟨c, hc⟩
  change |H x| ≤ _
  rw [hc, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq]
  calc
    |g'' c| / 2 * (y - x) ^ 2 ≤ B / 2 * (y - x) ^ 2 := by gcongr; exact hb c
    _ = B * (y - x) ^ 2 / 2 := by ring

/-- Exact `θ^2 * (xR - xL)^2 / 8` 2D Euclidean chord interpolation bound by scalar projection. -/
theorem exp_chord_vecNorm_le (θ : ℝ) {xL xR lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let x := (1 - lam) * xL + lam * xR
    vecNorm (Real.cos (θ * x) - ((1 - lam) * Real.cos (θ * xL) + lam * Real.cos (θ * xR)))
            (Real.sin (θ * x) - ((1 - lam) * Real.sin (θ * xL) + lam * Real.sin (θ * xR))) ≤
      θ ^ 2 * (xR - xL) ^ 2 / 8 := by
  intro x
  let dx := Real.cos (θ * x) - ((1 - lam) * Real.cos (θ * xL) + lam * Real.cos (θ * xR))
  let dy := Real.sin (θ * x) - ((1 - lam) * Real.sin (θ * xL) + lam * Real.sin (θ * xR))
  let R := vecNorm dx dy
  by_cases hR : R = 0
  · change R ≤ _
    rw [hR]; positivity
  have hR_pos : 0 < R := lt_of_le_of_ne (vecNorm_nonneg dx dy) (Ne.symm hR)
  let ux := dx / R
  let uy := dy / R
  have hunit : vecNorm ux uy = 1 := by
    unfold vecNorm
    dsimp [ux, uy]
    have hsq : (dx / R) ^ 2 + (dy / R) ^ 2 = (dx ^ 2 + dy ^ 2) / R ^ 2 := by ring
    rw [hsq, ← vecNorm_sq dx dy]
    change Real.sqrt (R ^ 2 / R ^ 2) = 1
    rw [div_self (pow_ne_zero 2 hR), Real.sqrt_one]
  let g : ℝ → ℝ := fun t => ux * Real.cos (θ * t) + uy * Real.sin (θ * t)
  let g' : ℝ → ℝ := fun t => θ * (-ux * Real.sin (θ * t) + uy * Real.cos (θ * t))
  let g'' : ℝ → ℝ := fun t => -(θ ^ 2 * (ux * Real.cos (θ * t) + uy * Real.sin (θ * t)))
  have hd1 : ∀ t, HasDerivAt g (g' t) t := fun t => by
    have hθ : HasDerivAt (fun s => θ * s) θ t := by simpa using (hasDerivAt_id t).const_mul θ
    exact (((hθ.cos.const_mul ux).add (hθ.sin.const_mul uy))).congr_deriv (by dsimp [g']; ring)
  have hd2 : ∀ t, HasDerivAt g' (g'' t) t := fun t => by
    have hθ : HasDerivAt (fun s => θ * s) θ t := by simpa using (hasDerivAt_id t).const_mul θ
    exact ((((hθ.sin.const_mul (-ux)).add (hθ.cos.const_mul uy)).const_mul θ)).congr_deriv
      (by dsimp [g'']; ring)
  have hbnd : ∀ t, |g'' t| ≤ θ ^ 2 := fun t => by
    dsimp [g'']
    rw [abs_neg, abs_mul, abs_sq]
    have hcs := abs_dot_le_mul_vecNorm ux uy (Real.cos (θ * t)) (Real.sin (θ * t))
    rw [hunit, vecNorm_cos_sin, mul_one] at hcs
    exact mul_le_of_le_one_right (sq_nonneg θ) hcs
  have hL := taylor1_rem_at hd1 hd2 hbnd x xL
  have hR_rem := taylor1_rem_at hd1 hd2 hbnd x xR
  have hcomb : R = -((1 - lam) * (g xL - (g x + g' x * (xL - x))) +
                     lam * (g xR - (g x + g' x * (xR - x)))) := by
    have hR2 : ux * dx + uy * dy = R := by
      dsimp [ux, uy]
      have : dx / R * dx + dy / R * dy = (dx ^ 2 + dy ^ 2) / R := by ring
      rw [this, ← vecNorm_sq dx dy]
      change R ^ 2 / R = R
      have := hR_pos.ne'; field_simp
    have hlin : -((1 - lam) * (g xL - (g x + g' x * (xL - x))) +
                  lam * (g xR - (g x + g' x * (xR - x)))) = ux * dx + uy * dy := by
      dsimp [g, dx, dy, x]; ring
    rw [hlin, hR2]
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr h1
  have hR_le : R ≤ (1 - lam) * (θ ^ 2 * (xL - x) ^ 2 / 2) + lam * (θ ^ 2 * (xR - x) ^ 2 / 2) := by
    have ha1 := le_abs_self (-(g xL - (g x + g' x * (xL - x))))
    have ha2 := le_abs_self (-(g xR - (g x + g' x * (xR - x))))
    rw [abs_neg] at ha1 ha2
    have hm1 := mul_le_mul_of_nonneg_left (ha1.trans hL) h1lam
    have hm2 := mul_le_mul_of_nonneg_left (ha2.trans hR_rem) h0
    linarith
  have hquad : (1 - lam) * (θ ^ 2 * (xL - x) ^ 2 / 2) + lam * (θ ^ 2 * (xR - x) ^ 2 / 2) =
      θ ^ 2 * (xR - xL) ^ 2 * (lam * (1 - lam)) / 2 := by
    dsimp [x]; ring
  have hlam_q : lam * (1 - lam) ≤ 1 / 4 := by nlinarith [sq_nonneg (lam - 1 / 2)]
  calc
    R ≤ θ ^ 2 * (xR - xL) ^ 2 * (lam * (1 - lam)) / 2 := by rw [← hquad]; exact hR_le
    _ ≤ θ ^ 2 * (xR - xL) ^ 2 * (1 / 4) / 2 := by
        have hnn : 0 ≤ θ ^ 2 * (xR - xL) ^ 2 := by positivity
        nlinarith
    _ = θ ^ 2 * (xR - xL) ^ 2 / 8 := by ring

/-! #### Precomputation invariants and `W2 < W2_CAP` -/

def PhaseInDisk (f : FreqSpec) : Prop :=
  match f.phase with
  | none => True
  | some (r, v) => r * r + v * v ≤ f.a * f.a

instance (f : FreqSpec) : Decidable (PhaseInDisk f) := by
  unfold PhaseInDisk
  cases f.phase with
  | none => exact isTrue trivial
  | some rv => exact inferInstance

structure ValidPrecomp (f : FreqSpec) (pf : PrecompFreq) : Prop where
  hp : 0 < f.p
  hq : 0 < f.q
  ha : 0 < f.a
  hp_eq : pf.p = f.p
  hq_eq : pf.q = f.q
  ha_eq : pf.a = f.a
  hphase_eq : pf.phase = f.phase
  hphase_disk : PhaseInDisk f
  hur : IV15Mem pf.ur (uniformRe f.p f.q)
  hui : IV15Mem pf.ui (uniformIm f.p f.q)
  hsteps : ∀ lvl < 12, ∃ wc ws,
    listGetOpt pf.steps lvl = some (wc, ws) ∧
    wc * wc + ws * ws ≤ S15 * S15 ∧
    |(wc : ℝ) - Real.cos (freqTheta f.p f.q * ((2 ^ (11 - lvl) : Nat) : ℝ) / (D_MESH : ℝ)) * (S15 : ℝ)| ≤ 26 ∧
    |(ws : ℝ) - Real.sin (freqTheta f.p f.q * ((2 ^ (11 - lvl) : Nat) : ℝ) / (D_MESH : ℝ)) * (S15 : ℝ)| ≤ 26

private lemma mkStepsForPowers_sound {p q : Nat} (hq : 0 < q) :
    ∀ (ps : List Nat) (steps : List (Int × Int)),
    mkStepsForPowers p q ps = some steps →
    ∀ idx < ps.length, ∃ mult wc ws,
      listGetOpt ps idx = some mult ∧
      listGetOpt steps idx = some (wc, ws) ∧
      wc * wc + ws * ws ≤ S15 * S15 ∧
      |(wc : ℝ) - Real.cos (freqTheta p q * (mult : ℝ) / (D_MESH : ℝ)) * (S15 : ℝ)| ≤ 26 ∧
      |(ws : ℝ) - Real.sin (freqTheta p q * (mult : ℝ) / (D_MESH : ℝ)) * (S15 : ℝ)| ≤ 26 := by
  intro ps
  induction ps with
  | nil => intro _ _ _ hlt; simp at hlt
  | cons mult rest ih =>
    intro steps hmk
    unfold mkStepsForPowers at hmk
    let cStep := (trigIV15 (Nat.mul p mult) (Nat.mul q D_MESH)).1
    let sStep := (trigIV15 (Nat.mul p mult) (Nat.mul q D_MESH)).2
    let cm : Int := Int.add cStep.1 11
    let sm : Int := Int.add sStep.1 11
    let wc' : Int := if iBle 15 cm then Int.sub cm 15 else if iBle cm (-15) then Int.add cm 15 else 0
    let ws' : Int := if iBle 15 sm then Int.sub sm 15 else if iBle sm (-15) then Int.add sm 15 else 0
    let stepOk : Bool :=
      iBle (Int.add (Int.mul wc' wc') (Int.mul ws' ws')) (Int.mul S15 S15) &&
      iBle (Int.sub cStep.2 wc') 26 && iBle (Int.sub wc' cStep.1) 26 &&
      iBle (Int.sub sStep.2 ws') 26 && iBle (Int.sub ws' sStep.1) 26
    change (if stepOk = true then
        match mkStepsForPowers p q rest with
        | none => none
        | some tail => some ((wc', ws') :: tail)
      else none) = some steps at hmk
    by_cases hcond : stepOk = true
    · simp only [hcond, ↓reduceIte] at hmk
      cases hrest : mkStepsForPowers p q rest with
      | none => rw [hrest] at hmk; contradiction
      | some tail =>
        rw [hrest] at hmk
        injection hmk with hst_eq
        subst hst_eq
        intro idx hidx
        cases idx with
        | zero =>
          dsimp only [stepOk] at hcond
          simp only [Bool.and_eq_true, iBle_iff, int_add_eq, int_sub_eq, int_mul_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨hnorm, hc1⟩, hc2⟩, hs1⟩, hs2⟩
          have hqD : 0 < Nat.mul q D_MESH := Nat.mul_pos hq (by decide : 0 < D_MESH)
          rcases trigIV15_mem (Nat.mul p mult) (Nat.mul q D_MESH) hqD with ⟨hcMem, hsMem⟩
          have hang : Real.pi * ((Nat.mul p mult : Nat) : ℝ) / ((Nat.mul q D_MESH : Nat) : ℝ) =
              freqTheta p q * (mult : ℝ) / (D_MESH : ℝ) := by
            unfold freqTheta; simp only [nat_mul_eq]; push_cast; ring
          rw [hang] at hcMem hsMem
          unfold IV15Mem at hcMem hsMem
          refine ⟨mult, wc', ws', rfl, rfl, hnorm, ?_, ?_⟩
          · rw [abs_le]
            have h1 : (cStep.2 : ℝ) - (wc' : ℝ) ≤ 26 := by exact_mod_cast hc1
            have h2 : (wc' : ℝ) - (cStep.1 : ℝ) ≤ 26 := by exact_mod_cast hc2
            dsimp only [cStep] at h1 h2
            constructor <;> linarith [hcMem.1, hcMem.2]
          · rw [abs_le]
            have h1 : (sStep.2 : ℝ) - (ws' : ℝ) ≤ 26 := by exact_mod_cast hs1
            have h2 : (ws' : ℝ) - (sStep.1 : ℝ) ≤ 26 := by exact_mod_cast hs2
            dsimp only [sStep] at h1 h2
            constructor <;> linarith [hsMem.1, hsMem.2]
        | succ idx' =>
          have hlt' : idx' < rest.length := Nat.lt_of_succ_lt_succ hidx
          rcases ih tail hrest idx' hlt' with ⟨m', wc, ws, hm', hst', hn, ha1, ha2⟩
          exact ⟨m', wc, ws, hm', hst', hn, ha1, ha2⟩
    · simp only [hcond] at hmk; contradiction

private lemma dyadicPowers_get (lvl : Nat) (hlvl : lvl < 12) :
    listGetOpt dyadicPowers lvl = some (2 ^ (11 - lvl)) := by
  revert hlvl
  rcases lvl with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | lvl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro h; omega

lemma mkPrecompList_sound :
    ∀ (fs : List FreqSpec) (pfs : List PrecompFreq),
    mkPrecompList fs = some pfs →
    List.Forall₂ ValidPrecomp fs pfs := by
  intro fs
  induction fs with
  | nil =>
    intro pfs h; injection h with h'; subst h'; exact List.Forall₂.nil
  | cons f rest ih =>
    intro pfs h
    unfold mkPrecompList at h
    cases h1 : mkPrecomp f with
    | none => rw [h1] at h; contradiction
    | some pf =>
      cases h2 : mkPrecompList rest with
      | none => rw [h1, h2] at h; contradiction
      | some tail =>
        rw [h1, h2] at h
        injection h with hpfs
        subst hpfs
        refine List.Forall₂.cons ?_ (ih tail h2)
        unfold mkPrecomp at h1
        by_cases hpqa : (Nat.ble 1 f.p && Nat.ble 1 f.q && iBlt 0 f.a) = true
        · simp only [hpqa, ↓reduceIte] at h1
          simp only [Bool.and_eq_true, Nat.ble_eq, iBlt_iff] at hpqa
          rcases hpqa with ⟨⟨hp, hq⟩, ha⟩
          let okPh : Bool := match f.phase with
            | none => true
            | some (r, v) => iBle (Int.add (Int.mul r r) (Int.mul v v)) (Int.mul f.a f.a)
          change (if okPh = true then _ else none) = some pf at h1
          by_cases hph : okPh = true
          · simp only [hph, ↓reduceIte] at h1
            cases hst : mkStepsForPowers f.p f.q dyadicPowers with
            | none => rw [hst] at h1; contradiction
            | some steps =>
              rw [hst] at h1
              dsimp only at h1
              injection h1 with hpf
              subst hpf
              rcases uniformIV15_mem hp hq with ⟨hur, hui⟩
              refine ⟨hp, hq, ha, rfl, rfl, rfl, rfl, ?_, hur, hui, ?_⟩
              · unfold PhaseInDisk
                dsimp only [okPh] at hph
                cases hfp : f.phase with
                | none => trivial
                | some rv =>
                  rcases rv with ⟨r, v⟩
                  rw [hfp] at hph
                  simpa [iBle_iff] using hph
              · intro lvl hlvl
                have hlen : lvl < dyadicPowers.length := by simpa [dyadicPowers] using hlvl
                rcases mkStepsForPowers_sound hq dyadicPowers steps hst lvl hlen with
                  ⟨mult, wc, ws, hmult, hstep, hn, ha1, ha2⟩
                rw [dyadicPowers_get lvl hlvl] at hmult
                injection hmult with hm_eq
                subst hm_eq
                exact ⟨wc, ws, hstep, hn, ha1, ha2⟩
          · simp only [hph] at h1; contradiction
        · simp only [hpqa] at h1; contradiction

lemma W2_lt_cap :
    (bridgeFreqs.foldr (fun f acc =>
      ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 + acc) 0) < (W2_CAP : ℝ) := by
  have haux := checkCertAux_true
  unfold checkCertAux at haux
  simp only [Bool.and_eq_true, iBlt_iff] at haux
  rcases haux with ⟨⟨⟨⟨_, hw2⟩, _⟩, _⟩, _⟩
  have hM6_pos : (0 : ℝ) < (M6 : ℝ) := by norm_num [M6]
  have hd_pos : (0 : ℝ) < (W2_SCALE_DEN : ℝ) := by norm_num [W2_SCALE_DEN]
  have hle : ∀ fs : List FreqSpec,
      (∀ f ∈ fs, 0 < f.a ∧ 0 < f.q ∧ Nat.beq (Nat.mul f.q (Nat.div 120 f.q)) 120 = true) →
      fs.foldr (fun f acc => ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 + acc) 0 ≤
        (sumW2Scaled fs : ℝ) / ((M6 : ℝ) * (W2_SCALE_DEN : ℝ)) := by
    intro fs
    induction fs with
    | nil => intro _; simp [sumW2Scaled]
    | cons f rest ih =>
      intro hall
      rcases hall f List.mem_cons_self with ⟨ha, hq, hdiv⟩
      have ih' := ih (fun g hg => hall g (List.mem_cons_of_mem f hg))
      unfold sumW2Scaled
      simp only [hdiv, ↓reduceIte, int_add_eq, int_mul_eq]
      push_cast
      rw [add_div]
      refine add_le_add ?_ ih'
      have hdiv_eq : f.q * (120 / f.q) = 120 := Nat.beq_eq.mp hdiv
      have hqR_pos : (0 : ℝ) < (f.q : ℝ) := by exact_mod_cast hq
      have h120 : ((Nat.div 120 f.q : Nat) : ℝ) = (120 : ℝ) / (f.q : ℝ) := by
        change ((120 / f.q : Nat) : ℝ) = (120 : ℝ) / (f.q : ℝ)
        rw [eq_div_iff hqR_pos.ne']
        have : ((f.q * (120 / f.q) : Nat) : ℝ) = (120 : ℝ) := by rw [hdiv_eq]; norm_num
        push_cast at this; linarith
      have hθ : (freqTheta f.p f.q) ^ 2 ≤ ((22 : ℝ) * (f.p : ℝ) / (7 * (f.q : ℝ))) ^ 2 := by
        unfold freqTheta
        have h1 : 0 ≤ Real.pi * (f.p : ℝ) / (f.q : ℝ) := by positivity
        have h2 : Real.pi * (f.p : ℝ) / (f.q : ℝ) ≤ (22 : ℝ) * (f.p : ℝ) / (7 * (f.q : ℝ)) := by
          have hp_nn : (0 : ℝ) ≤ (f.p : ℝ) := by positivity
          have hpi22 := pi_lt_22_div_7.le
          have hpq_nn : 0 ≤ (f.p : ℝ) * (f.q : ℝ) := mul_nonneg hp_nn hqR_pos.le
          rw [div_le_div_iff₀ hqR_pos (by positivity)]
          nlinarith
        exact pow_le_pow_left₀ h1 h2 2
      have ha_nn : (0 : ℝ) ≤ (f.a : ℝ) / (M6 : ℝ) := by
        have : (0 : ℝ) < (f.a : ℝ) := by exact_mod_cast ha
        positivity
      have hden_val : (W2_SCALE_DEN : ℝ) = (7 * 120 : ℝ) ^ 2 := by norm_num [W2_SCALE_DEN]
      calc
        ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2
            ≤ ((f.a : ℝ) / (M6 : ℝ)) * ((22 : ℝ) * (f.p : ℝ) / (7 * (f.q : ℝ))) ^ 2 :=
              mul_le_mul_of_nonneg_left hθ ha_nn
        _ = ((f.a : ℝ) * ((22 : ℝ) * ((Int.ofNat f.p : ℝ) * (Int.ofNat (Nat.div 120 f.q) : ℝ)) *
              ((22 : ℝ) * ((Int.ofNat f.p : ℝ) * (Int.ofNat (Nat.div 120 f.q) : ℝ))))) /
              ((M6 : ℝ) * (W2_SCALE_DEN : ℝ)) := by
              simp only [Int.ofNat_eq_natCast, Int.cast_natCast, h120, hden_val]
              have h1 := hqR_pos.ne'; have h2 := hM6_pos.ne'
              field_simp [h1, h2]
  have hall_bridge : ∀ f ∈ bridgeFreqs,
      0 < f.a ∧ 0 < f.q ∧ Nat.beq (Nat.mul f.q (Nat.div 120 f.q)) 120 = true := by decide
  have h1 := hle bridgeFreqs hall_bridge
  have h2 : (sumW2Scaled bridgeFreqs : ℝ) < (W2_CAP : ℝ) * ((M6 : ℝ) * (W2_SCALE_DEN : ℝ)) := by
    have hcast : (sumW2Scaled bridgeFreqs : ℝ) <
        ((Int.mul W2_CAP (Int.mul M6 W2_SCALE_DEN) : Int) : ℝ) := by exact_mod_cast hw2
    simp only [int_mul_eq] at hcast
    push_cast at hcast; linarith
  have hlt_div : (sumW2Scaled bridgeFreqs : ℝ) / ((M6 : ℝ) * (W2_SCALE_DEN : ℝ)) <
      (W2_CAP : ℝ) := (div_lt_iff₀ (mul_pos hM6_pos hd_pos)).mpr h2
  exact lt_of_le_of_lt h1 hlt_div

/-! #### State-Vector Disk Invariant & Rotation Step Soundness -/

def StateValid (rad : Int) (x : ℝ) (f : FreqSpec) (st : Int × Int) : Prop :=
  0 ≤ rad ∧
  vecNorm ((st.1 : ℝ) - Real.cos (freqTheta f.p f.q * x) * (S15 : ℝ))
          ((st.2 : ℝ) - Real.sin (freqTheta f.p f.q * x) * (S15 : ℝ)) ≤ (rad : ℝ)

lemma stateValid_mem {rad : Int} {x : ℝ} {f : FreqSpec} {st : Int × Int}
    (h : StateValid rad x f st) :
    IV15Mem (st.1 - rad, st.1 + rad) (Real.cos (freqTheta f.p f.q * x)) ∧
    IV15Mem (st.2 - rad, st.2 + rad) (Real.sin (freqTheta f.p f.q * x)) := by
  have hc := (abs_le_vecNorm_left _ _).trans h.2
  have hs := (abs_le_vecNorm_right _ _).trans h.2
  rw [abs_le] at hc hs
  unfold IV15Mem
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith

lemma initStates_valid (fs : List FreqSpec) (pfs : List PrecompFreq)
    (hv : List.Forall₂ ValidPrecomp fs pfs) :
    List.Forall₂ (StateValid 0 0) fs (initStates pfs) := by
  induction hv with
  | nil => exact List.Forall₂.nil
  | cons _ _ ih =>
    refine List.Forall₂.cons ⟨le_rfl, ?_⟩ ih
    simp [vecNorm_zero]

lemma stepStatesAtLevel_sound {lvl : Nat} (hlvl : lvl < 12)
    {rad : Int} {x : ℝ} {fs : List FreqSpec} {pfs : List PrecompFreq}
    {sts sts' : List (Int × Int)}
    (hvp : List.Forall₂ ValidPrecomp fs pfs)
    (hst : List.Forall₂ (StateValid rad x) fs sts)
    (hstep : stepStatesAtLevel lvl pfs sts = some sts') :
    List.Forall₂ (StateValid (rad + 54) (x + ((2 ^ (11 - lvl) : Nat) : ℝ) / (D_MESH : ℝ))) fs sts' := by
  induction hvp generalizing sts sts' with
  | nil =>
    cases hst
    unfold stepStatesAtLevel at hstep
    injection hstep with h'; subst h'
    exact List.Forall₂.nil
  | @cons f pf fs' pfs' hf _ ih =>
    cases hst with
    | @cons _ st _ sts_tail hst_f hst_tail =>
      rcases st with ⟨ci, si⟩
      have hstep' : (match listGetOpt pf.steps lvl with
          | none => none
          | some (wc, ws) =>
            rotPairStrict ci si wc ws fun c' s' =>
              match stepStatesAtLevel lvl pfs' sts_tail with
              | none => none
              | some rest => some ((c', s') :: rest)) = some sts' := hstep
      rcases hf.hsteps lvl hlvl with ⟨wc, ws, hget, hnorm_w, hwc_err, hws_err⟩
      rw [hget] at hstep'
      dsimp only at hstep'
      rw [rotPairStrict_eq] at hstep'
      cases htail_res : stepStatesAtLevel lvl pfs' sts_tail with
      | none => rw [htail_res] at hstep'; contradiction
      | some rest_sts =>
        rw [htail_res] at hstep'
        injection hstep' with hsts'_eq
        subst hsts'_eq
        refine List.Forall₂.cons ?_ (ih hst_tail htail_res)
        refine ⟨by linarith [hst_f.1], ?_⟩
        let dx : ℝ := ((2 ^ (11 - lvl) : Nat) : ℝ) / (D_MESH : ℝ)
        let β : ℝ := freqTheta f.p f.q * x
        let α : ℝ := freqTheta f.p f.q * dx
        have hang_add : freqTheta f.p f.q * (x + dx) = β + α := by dsimp [β, α]; ring
        have hα_eq : freqTheta f.p f.q * ((2 ^ (11 - lvl) : Nat) : ℝ) / (D_MESH : ℝ) = α := by
          dsimp [α, dx]; ring
        rw [hα_eq] at hwc_err hws_err
        rw [hang_add]
        let c' : Int := fDiv (ci * wc - si * ws) S15
        let s' : Int := fDiv (ci * ws + si * wc) S15
        let cr : ℝ := ((ci : ℝ) * (wc : ℝ) - (si : ℝ) * (ws : ℝ)) / (S15 : ℝ)
        let sr : ℝ := ((ci : ℝ) * (ws : ℝ) + (si : ℝ) * (wc : ℝ)) / (S15 : ℝ)
        have htr_c : |(c' : ℝ) - cr| ≤ 1 := by
          rcases fDiv_bounds S15_pos_int (p := ci * wc - si * ws) with ⟨hlo, hhi⟩
          have hc1 : (c' : ℝ) ≤ cr := (le_div_iff₀ S15_pos_real).mpr (by push_cast at hlo; linarith)
          have hc2 : cr ≤ (c' : ℝ) + 1 := (div_le_iff₀ S15_pos_real).mpr (by push_cast at hhi; linarith)
          rw [abs_le]; constructor <;> linarith
        have htr_s : |(s' : ℝ) - sr| ≤ 1 := by
          rcases fDiv_bounds S15_pos_int (p := ci * ws + si * wc) with ⟨hlo, hhi⟩
          have hs1 : (s' : ℝ) ≤ sr := (le_div_iff₀ S15_pos_real).mpr (by push_cast at hlo; linarith)
          have hs2 : sr ≤ (s' : ℝ) + 1 := (div_le_iff₀ S15_pos_real).mpr (by push_cast at hhi; linarith)
          rw [abs_le]; constructor <;> linarith
        have htrunc_norm : vecNorm ((c' : ℝ) - cr) ((s' : ℝ) - sr) ≤ 2 := by
          rw [vecNorm, Real.sqrt_le_iff]
          refine ⟨by norm_num, ?_⟩
          have h1 : ((c' : ℝ) - cr) ^ 2 ≤ 1 ^ 2 := by
            rw [← sq_abs ((c' : ℝ) - cr)]; exact pow_le_pow_left₀ (abs_nonneg _) htr_c 2
          have h2 : ((s' : ℝ) - sr) ^ 2 ≤ 1 ^ 2 := by
            rw [← sq_abs ((s' : ℝ) - sr)]; exact pow_le_pow_left₀ (abs_nonneg _) htr_s 2
          linarith
        let uc : ℝ := Real.cos β * (S15 : ℝ)
        let us : ℝ := Real.sin β * (S15 : ℝ)
        let vc : ℝ := Real.cos α * (S15 : ℝ)
        let vs : ℝ := Real.sin α * (S15 : ℝ)
        have hexact_c : Real.cos (β + α) * (S15 : ℝ) = (uc * vc - us * vs) / (S15 : ℝ) := by
          rw [Real.cos_add]; dsimp [uc, us, vc, vs]
          have := S15_pos_real.ne'; field_simp
        have hexact_s : Real.sin (β + α) * (S15 : ℝ) = (uc * vs + us * vc) / (S15 : ℝ) := by
          rw [Real.sin_add]; dsimp [uc, us, vc, vs]
          have := S15_pos_real.ne'; field_simp; ring
        let ec : ℝ := (ci : ℝ) - uc
        let es : ℝ := (si : ℝ) - us
        let dc : ℝ := (wc : ℝ) - vc
        let ds : ℝ := (ws : ℝ) - vs
        have hdecomp_c : cr - Real.cos (β + α) * (S15 : ℝ) =
            (1 / (S15 : ℝ)) * ((ec * (wc : ℝ) - es * (ws : ℝ)) + (uc * dc - us * ds)) := by
          rw [hexact_c]; dsimp [cr, ec, es, dc, ds]
          have := S15_pos_real.ne'; field_simp; ring
        have hdecomp_s : sr - Real.sin (β + α) * (S15 : ℝ) =
            (1 / (S15 : ℝ)) * ((ec * (ws : ℝ) + es * (wc : ℝ)) + (uc * ds + us * dc)) := by
          rw [hexact_s]; dsimp [sr, ec, es, dc, ds]
          have := S15_pos_real.ne'; field_simp; ring
        have hw_norm_le : vecNorm (wc : ℝ) (ws : ℝ) ≤ (S15 : ℝ) := by
          rw [vecNorm, Real.sqrt_le_iff]
          refine ⟨S15_pos_real.le, ?_⟩
          have : ((wc * wc + ws * ws : Int) : ℝ) ≤ ((S15 * S15 : Int) : ℝ) := by
            exact_mod_cast hnorm_w
          push_cast at this; nlinarith
        have hu_norm_eq : vecNorm uc us = (S15 : ℝ) := by
          dsimp [uc, us]
          rw [mul_comm (Real.cos β), mul_comm (Real.sin β), vecNorm_smul S15_pos_real.le,
              vecNorm_cos_sin, mul_one]
        have hd_norm_le : vecNorm dc ds ≤ 37 := by
          rw [vecNorm, Real.sqrt_le_iff]
          refine ⟨by norm_num, ?_⟩
          have h1 : dc ^ 2 ≤ 26 ^ 2 := by
            rw [← sq_abs dc]; exact pow_le_pow_left₀ (abs_nonneg _) hwc_err 2
          have h2 : ds ^ 2 ≤ 26 ^ 2 := by
            rw [← sq_abs ds]; exact pow_le_pow_left₀ (abs_nonneg _) hws_err 2
          nlinarith
        have hinvS_nn : 0 ≤ 1 / (S15 : ℝ) := div_nonneg zero_le_one S15_pos_real.le
        have hrot_norm : vecNorm (cr - Real.cos (β + α) * (S15 : ℝ))
            (sr - Real.sin (β + α) * (S15 : ℝ)) ≤ (rad : ℝ) + 37 := by
          rw [hdecomp_c, hdecomp_s, vecNorm_smul hinvS_nn]
          have htri := vecNorm_add_le (ec * (wc : ℝ) - es * (ws : ℝ)) (ec * (ws : ℝ) + es * (wc : ℝ))
            (uc * dc - us * ds) (uc * ds + us * dc)
          rw [vecNorm_complex_mul, vecNorm_complex_mul, hu_norm_eq] at htri
          have he_le : vecNorm ec es ≤ (rad : ℝ) := hst_f.2
          have hterm1 : vecNorm ec es * vecNorm (wc : ℝ) (ws : ℝ) ≤ (rad : ℝ) * (S15 : ℝ) :=
            mul_le_mul he_le hw_norm_le (vecNorm_nonneg _ _) (by exact_mod_cast hst_f.1)
          have hterm2 : (S15 : ℝ) * vecNorm dc ds ≤ (S15 : ℝ) * 37 :=
            mul_le_mul_of_nonneg_left hd_norm_le S15_pos_real.le
          have hsum_le : vecNorm ((ec * (wc : ℝ) - es * (ws : ℝ)) + (uc * dc - us * ds))
              ((ec * (ws : ℝ) + es * (wc : ℝ)) + (uc * ds + us * dc)) ≤
              ((rad : ℝ) + 37) * (S15 : ℝ) := by linarith
          calc
            (1 / (S15 : ℝ)) * vecNorm _ _ ≤ (1 / (S15 : ℝ)) * (((rad : ℝ) + 37) * (S15 : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_le hinvS_nn
            _ = (rad : ℝ) + 37 := by have := S15_pos_real.ne'; field_simp
        have htot := vecNorm_add_le ((c' : ℝ) - cr) ((s' : ℝ) - sr)
          (cr - Real.cos (β + α) * (S15 : ℝ)) (sr - Real.sin (β + α) * (S15 : ℝ))
        have hadd_c : ((c' : ℝ) - cr) + (cr - Real.cos (β + α) * (S15 : ℝ)) =
            (c' : ℝ) - Real.cos (β + α) * (S15 : ℝ) := by ring
        have hadd_s : ((s' : ℝ) - sr) + (sr - Real.sin (β + α) * (S15 : ℝ)) =
            (s' : ℝ) - Real.sin (β + α) * (S15 : ℝ) := by ring
        rw [hadd_c, hadd_s] at htot
        push_cast
        linarith

/-! #### Pointwise Evaluation Soundness for `evalFLowerStep`, `evalGtUpperStep`, `evalG1Upper` -/

lemma evalFLowerStep_sound {rad : Int} {x : ℝ}
    {fs : List FreqSpec} {pfs : List PrecompFreq} {sts : List (Int × Int)}
    (hvp : List.Forall₂ ValidPrecomp fs pfs)
    (hst : List.Forall₂ (StateValid rad x) fs sts) (acc : Int) :
    (evalFLowerStep rad pfs sts acc : ℝ) ≤
      (acc : ℝ) + (fs.foldr (fun f s => F0Term f x + s) 0) * (M6 : ℝ) * (S15 : ℝ) := by
  induction hvp generalizing sts acc with
  | nil =>
    cases hst
    simp [evalFLowerStep]
  | @cons f pf fs' pfs' hf _ ih =>
    cases hst with
    | @cons _ st _ sts_tail hst_f hst_tail =>
      rcases st with ⟨ci, si⟩
      have hcMem := (stateValid_mem hst_f).1
      unfold IV15Mem at hcMem
      unfold evalFLowerStep
      have ha_pos : (0 : ℝ) < (f.a : ℝ) := by exact_mod_cast hf.ha
      have hM6_ne : (M6 : ℝ) ≠ 0 := by norm_num [M6]
      let termInt : Int := match pf.phase with
        | none => Int.mul pf.a (Int.sub ci rad)
        | some _ => Int.neg (Int.mul pf.a (Int.add ci rad))
      have hterm : (termInt : ℝ) ≤ F0Term f x * (M6 : ℝ) * (S15 : ℝ) := by
        dsimp only [termInt]
        rw [hf.ha_eq, hf.hphase_eq]
        unfold F0Term
        cases f.phase with
        | none =>
          simp only [int_mul_eq, int_sub_eq]
          push_cast
          have h1 : (f.a : ℝ) / (M6 : ℝ) * Real.cos (freqTheta f.p f.q * x) * (M6 : ℝ) * (S15 : ℝ) =
              (f.a : ℝ) * (Real.cos (freqTheta f.p f.q * x) * (S15 : ℝ)) := by
            field_simp [hM6_ne]
          rw [h1]
          have hc1 : (ci : ℝ) - (rad : ℝ) ≤ Real.cos (freqTheta f.p f.q * x) * (S15 : ℝ) := by
            simpa using hcMem.1
          exact mul_le_mul_of_nonneg_left hc1 ha_pos.le
        | some _ =>
          simp only [int_neg_eq, int_mul_eq, int_add_eq]
          push_cast
          have h1 : -((f.a : ℝ) / (M6 : ℝ) * Real.cos (freqTheta f.p f.q * x)) * (M6 : ℝ) * (S15 : ℝ) =
              -((f.a : ℝ) * (Real.cos (freqTheta f.p f.q * x) * (S15 : ℝ))) := by
            field_simp [hM6_ne]
          rw [h1]
          have hc2 : Real.cos (freqTheta f.p f.q * x) * (S15 : ℝ) ≤ (ci : ℝ) + (rad : ℝ) := by
            simpa using hcMem.2
          linarith [mul_le_mul_of_nonneg_left hc2 ha_pos.le]
      have ih_step := ih hst_tail (Int.add acc termInt)
      have hcast : ((Int.add acc termInt : Int) : ℝ) = (acc : ℝ) + (termInt : ℝ) := by
        simp only [int_add_eq, Int.cast_add]
      rw [hcast] at ih_step
      simp only [List.foldr_cons, add_mul]
      dsimp only [termInt] at ih_step hterm
      linarith

private lemma min_mul_le_of_mem {iv : IV} {z : ℝ} (hm : IV15Mem iv z) (r : Int) :
    ((iMin (Int.mul r iv.1) (Int.mul r iv.2) : Int) : ℝ) ≤ (r : ℝ) * (z * (S15 : ℝ)) := by
  rw [iMin_eq]
  simp only [int_mul_eq]
  unfold IV15Mem at hm
  by_cases hr0 : 0 ≤ (r : ℝ)
  · have h1 : ((min (r * iv.1) (r * iv.2) : Int) : ℝ) ≤ ((r * iv.1 : Int) : ℝ) :=
      Int.cast_le.mpr (min_le_left (r * iv.1) (r * iv.2))
    rw [Int.cast_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hm.1 hr0)
  · have hr0' : (r : ℝ) ≤ 0 := le_of_not_ge hr0
    have h2 : ((min (r * iv.1) (r * iv.2) : Int) : ℝ) ≤ ((r * iv.2 : Int) : ℝ) :=
      Int.cast_le.mpr (min_le_right (r * iv.1) (r * iv.2))
    rw [Int.cast_mul] at h2
    exact h2.trans (mul_le_mul_of_nonpos_left hm.2 hr0')

lemma evalGtUpperStep_sound {rad : Int} {y : ℝ}
    {fs : List FreqSpec} {pfs : List PrecompFreq} {sts : List (Int × Int)} {res : Int}
    (hvp : List.Forall₂ ValidPrecomp fs pfs)
    (hst : List.Forall₂ (StateValid rad y) fs sts) (acc : Int)
    (heval : evalGtUpperStep rad pfs sts acc = some res) :
    (acc : ℝ) + PhiList fs (fs.map (fun f => mixVec tVal f y)) * (M6 : ℝ) * (S15 : ℝ) ≤
      (res : ℝ) := by
  induction hvp generalizing sts acc res with
  | nil =>
    cases hst
    unfold evalGtUpperStep at heval
    injection heval with h'; subst h'
    simp [PhiList]
  | @cons f pf fs' pfs' hf _ ih =>
    cases hst with
    | @cons _ st _ sts_tail hst_f hst_tail =>
      rcases st with ⟨ci, si⟩
      rcases stateValid_mem hst_f with ⟨hcMem, hsMem⟩
      have hxMem : IV15Mem (mixIV15 pf.ur (Int.sub ci rad, Int.add ci rad) T_NUM T_DEN)
          (mixVec tVal f y).1 :=
        mixIV15_mem hf.hur (by simpa [int_sub_eq, int_add_eq] using hcMem)
          (by norm_num [T_NUM]) (by norm_num [T_NUM, T_DEN]) (by norm_num [T_DEN])
      have hyMem : IV15Mem (mixIV15 pf.ui (Int.sub si rad, Int.add si rad) T_NUM T_DEN)
          (mixVec tVal f y).2 :=
        mixIV15_mem hf.hui (by simpa [int_sub_eq, int_add_eq] using hsMem)
          (by norm_num [T_NUM]) (by norm_num [T_NUM, T_DEN]) (by norm_num [T_DEN])
      have hM6_ne : (M6 : ℝ) ≠ 0 := by norm_num [M6]
      let xIV := mixIV15 pf.ur (Int.sub ci rad, Int.add ci rad) T_NUM T_DEN
      let yIV := mixIV15 pf.ui (Int.sub si rad, Int.add si rad) T_NUM T_DEN
      have heval' : (match pf.phase with
          | some (r, v) =>
            let term := Int.neg (Int.add (iMin (Int.mul r xIV.1) (Int.mul r xIV.2))
                                         (iMin (Int.mul v yIV.1) (Int.mul v yIV.2)))
            evalGtUpperStep rad pfs' sts_tail (Int.add acc term)
          | none =>
            match isqrtCert xIV yIV with
            | none => none
            | some r => evalGtUpperStep rad pfs' sts_tail (Int.add acc (Int.mul pf.a r))) =
          some res := heval
      cases hph : pf.phase with
      | some rv =>
        rcases rv with ⟨r, v⟩
        rw [hph] at heval'
        dsimp only at heval'
        have hfph : f.phase = some (r, v) := hf.hphase_eq.symm.trans hph
        let term : Int := Int.neg (Int.add (iMin (Int.mul r xIV.1) (Int.mul r xIV.2))
                                           (iMin (Int.mul v yIV.1) (Int.mul v yIV.2)))
        have hrx := min_mul_le_of_mem hxMem r
        have hvy := min_mul_le_of_mem hyMem v
        have hterm_ge : PhiTerm f (mixVec tVal f y) * (M6 : ℝ) * (S15 : ℝ) ≤ (term : ℝ) := by
          unfold PhiTerm; rw [hfph]
          have h1 : -(((r : ℝ) * (mixVec tVal f y).1 + (v : ℝ) * (mixVec tVal f y).2) / (M6 : ℝ)) *
              (M6 : ℝ) * (S15 : ℝ) =
              -((r : ℝ) * ((mixVec tVal f y).1 * (S15 : ℝ)) +
                (v : ℝ) * ((mixVec tVal f y).2 * (S15 : ℝ))) := by
            field_simp [hM6_ne]
          rw [h1]
          dsimp only [term]
          simp only [int_neg_eq, int_add_eq, Int.cast_neg, Int.cast_add]
          dsimp only [xIV, yIV] at hrx hvy ⊢
          linarith
        have ih_step := ih hst_tail (Int.add acc term) heval'
        have hcast : ((Int.add acc term : Int) : ℝ) = (acc : ℝ) + (term : ℝ) := by
          simp only [int_add_eq, Int.cast_add]
        rw [hcast] at ih_step
        simp only [List.map_cons, PhiList, add_mul]
        linarith
      | none =>
        rw [hph] at heval'
        dsimp only at heval'
        have hfph : f.phase = none := hf.hphase_eq.symm.trans hph
        cases hsq : isqrtCert xIV yIV with
        | none => rw [hsq] at heval'; contradiction
        | some r =>
          rw [hsq] at heval'
          have hr_ge := isqrtCert_sound hxMem hyMem hsq
          have ha_pos : (0 : ℝ) < (f.a : ℝ) := by exact_mod_cast hf.ha
          have hterm_ge : PhiTerm f (mixVec tVal f y) * (M6 : ℝ) * (S15 : ℝ) ≤
              ((Int.mul pf.a r : Int) : ℝ) := by
            unfold PhiTerm; rw [hfph, hf.ha_eq]
            simp only [int_mul_eq, Int.cast_mul]
            have h1 : (f.a : ℝ) / (M6 : ℝ) * vecNorm (mixVec tVal f y).1 (mixVec tVal f y).2 *
                (M6 : ℝ) * (S15 : ℝ) =
                (f.a : ℝ) * (vecNorm (mixVec tVal f y).1 (mixVec tVal f y).2 * (S15 : ℝ)) := by
              field_simp [hM6_ne]
            rw [h1]
            exact mul_le_mul_of_nonneg_left hr_ge ha_pos.le
          have ih_step := ih hst_tail (Int.add acc (Int.mul pf.a r)) heval'
          have hcast : ((Int.add acc (Int.mul pf.a r) : Int) : ℝ) =
              (acc : ℝ) + ((Int.mul pf.a r : Int) : ℝ) := by
            simp only [int_add_eq, Int.cast_add]
          rw [hcast] at ih_step
          simp only [List.map_cons, PhiList, add_mul]
          linarith

lemma evalG1Upper_sound {fs : List FreqSpec} {pfs : List PrecompFreq} {res : Int}
    (hvp : List.Forall₂ ValidPrecomp fs pfs) (acc : Int)
    (heval : evalG1Upper pfs acc = some res) :
    (acc : ℝ) + PhiList fs (fs.map (fun f => (uniformRe f.p f.q, uniformIm f.p f.q))) *
      (M6 : ℝ) * (S15 : ℝ) ≤ (res : ℝ) := by
  induction hvp generalizing acc res with
  | nil =>
    unfold evalG1Upper at heval
    injection heval with h'; subst h'
    simp [PhiList]
  | @cons f pf fs' pfs' hf _ ih =>
    have hM6_ne : (M6 : ℝ) ≠ 0 := by norm_num [M6]
    have heval' : (match pf.phase with
        | some (r, v) =>
          let term := Int.neg (Int.add (iMin (Int.mul r pf.ur.1) (Int.mul r pf.ur.2))
                                       (iMin (Int.mul v pf.ui.1) (Int.mul v pf.ui.2)))
          evalG1Upper pfs' (Int.add acc term)
        | none =>
          match isqrtCert pf.ur pf.ui with
          | none => none
          | some r => evalG1Upper pfs' (Int.add acc (Int.mul pf.a r))) = some res := heval
    cases hph : pf.phase with
    | some rv =>
      rcases rv with ⟨r, v⟩
      rw [hph] at heval'
      dsimp only at heval'
      have hfph : f.phase = some (r, v) := hf.hphase_eq.symm.trans hph
      let term : Int := Int.neg (Int.add (iMin (Int.mul r pf.ur.1) (Int.mul r pf.ur.2))
                                         (iMin (Int.mul v pf.ui.1) (Int.mul v pf.ui.2)))
      have hrx := min_mul_le_of_mem hf.hur r
      have hvy := min_mul_le_of_mem hf.hui v
      have hterm_ge : PhiTerm f (uniformRe f.p f.q, uniformIm f.p f.q) * (M6 : ℝ) * (S15 : ℝ) ≤
          (term : ℝ) := by
        unfold PhiTerm; rw [hfph]
        have h1 : -(((r : ℝ) * uniformRe f.p f.q + (v : ℝ) * uniformIm f.p f.q) / (M6 : ℝ)) *
            (M6 : ℝ) * (S15 : ℝ) =
            -((r : ℝ) * (uniformRe f.p f.q * (S15 : ℝ)) +
              (v : ℝ) * (uniformIm f.p f.q * (S15 : ℝ))) := by
          field_simp [hM6_ne]
        rw [h1]
        dsimp only [term]
        simp only [int_neg_eq, int_add_eq, Int.cast_neg, Int.cast_add]
        linarith
      have ih_step := ih (Int.add acc term) heval'
      have hcast : ((Int.add acc term : Int) : ℝ) = (acc : ℝ) + (term : ℝ) := by
        simp only [int_add_eq, Int.cast_add]
      rw [hcast] at ih_step
      simp only [List.map_cons, PhiList, add_mul]
      linarith
    | none =>
      rw [hph] at heval'
      dsimp only at heval'
      have hfph : f.phase = none := hf.hphase_eq.symm.trans hph
      cases hsq : isqrtCert pf.ur pf.ui with
      | none => rw [hsq] at heval'; contradiction
      | some r =>
        rw [hsq] at heval'
        have hr_ge := isqrtCert_sound hf.hur hf.hui hsq
        have ha_pos : (0 : ℝ) < (f.a : ℝ) := by exact_mod_cast hf.ha
        have hterm_ge : PhiTerm f (uniformRe f.p f.q, uniformIm f.p f.q) * (M6 : ℝ) * (S15 : ℝ) ≤
            ((Int.mul pf.a r : Int) : ℝ) := by
          unfold PhiTerm; rw [hfph, hf.ha_eq]
          simp only [int_mul_eq, Int.cast_mul]
          have h1 : (f.a : ℝ) / (M6 : ℝ) * vecNorm (uniformRe f.p f.q) (uniformIm f.p f.q) *
              (M6 : ℝ) * (S15 : ℝ) =
              (f.a : ℝ) * (vecNorm (uniformRe f.p f.q) (uniformIm f.p f.q) * (S15 : ℝ)) := by
            field_simp [hM6_ne]
          rw [h1]
          exact mul_le_mul_of_nonneg_left hr_ge ha_pos.le
        have ih_step := ih (Int.add acc (Int.mul pf.a r)) heval'
        have hcast : ((Int.add acc (Int.mul pf.a r) : Int) : ℝ) =
            (acc : ℝ) + ((Int.mul pf.a r : Int) : ℝ) := by
          simp only [int_add_eq, Int.cast_add]
        rw [hcast] at ih_step
        simp only [List.map_cons, PhiList, add_mul]
        linarith

/-! #### Convexity & Lipschitz Properties of `Phi` -/

lemma PhiList_convex_valid {fs : List FreqSpec} (hpos : ∀ f ∈ fs, 0 < f.a)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (zs ws : List (ℝ × ℝ)) (hlen : zs.length = ws.length) :
    PhiList fs (List.zipWith (fun z w => (c1 * z.1 + c2 * w.1, c1 * z.2 + c2 * w.2)) zs ws) ≤
      c1 * PhiList fs zs + c2 * PhiList fs ws := by
  induction fs generalizing zs ws with
  | nil => simp [PhiList]
  | cons f rest ih =>
    cases zs with
    | nil => cases ws <;> simp [PhiList] at hlen ⊢
    | cons z zs' =>
      cases ws with
      | nil => simp at hlen
      | cons w ws' =>
        simp only [List.zipWith_cons_cons, PhiList]
        have ih' := ih (fun g hg => hpos g (List.mem_cons_of_mem f hg)) zs' ws' (by simpa using hlen)
        have hf_conv : PhiTerm f (c1 * z.1 + c2 * w.1, c1 * z.2 + c2 * w.2) ≤
            c1 * PhiTerm f z + c2 * PhiTerm f w := by
          unfold PhiTerm
          cases f.phase with
          | some rv =>
            rcases rv with ⟨r, v⟩
            have : -(((r : ℝ) * (c1 * z.1 + c2 * w.1) + (v : ℝ) * (c1 * z.2 + c2 * w.2)) / (M6 : ℝ)) =
                c1 * -(((r : ℝ) * z.1 + (v : ℝ) * z.2) / (M6 : ℝ)) +
                c2 * -(((r : ℝ) * w.1 + (v : ℝ) * w.2) / (M6 : ℝ)) := by ring
            linarith
          | none =>
            have ha : 0 ≤ (f.a : ℝ) / (M6 : ℝ) :=
              div_nonneg (by exact_mod_cast (hpos f List.mem_cons_self).le) (by norm_num [M6])
            have htri := vecNorm_add_le (c1 * z.1) (c1 * z.2) (c2 * w.1) (c2 * w.2)
            rw [vecNorm_smul hc1, vecNorm_smul hc2] at htri
            nlinarith
        linarith

lemma PhiList_lipschitz {fs : List FreqSpec}
    (hdisk : ∀ f ∈ fs, 0 < f.a ∧ PhaseInDisk f) :
    ∀ (zs ws : List (ℝ × ℝ)),
    zs.length = fs.length → ws.length = fs.length →
    |PhiList fs zs - PhiList fs ws| ≤
      (List.zip fs (List.zip zs ws)).foldr
        (fun t acc => ((t.1.a : ℝ) / (M6 : ℝ)) * vecNorm (t.2.1.1 - t.2.2.1) (t.2.1.2 - t.2.2.2) + acc) 0 := by
  induction fs with
  | nil =>
    intro zs ws _ _
    simp [PhiList]
  | cons f rest ih =>
    intro zs ws hlenZ hlenW
    cases zs with
    | nil => simp at hlenZ
    | cons z zs' =>
      cases ws with
      | nil => simp at hlenW
      | cons w ws' =>
        rcases hdisk f List.mem_cons_self with ⟨ha_pos, hph_disk⟩
        have ih' := ih (fun g hg => hdisk g (List.mem_cons_of_mem f hg)) zs' ws'
          (by simpa using hlenZ) (by simpa using hlenW)
        simp only [PhiList, List.zip_cons_cons, List.foldr_cons]
        have hterm : |PhiTerm f z - PhiTerm f w| ≤
            ((f.a : ℝ) / (M6 : ℝ)) * vecNorm (z.1 - w.1) (z.2 - w.2) := by
          unfold PhiTerm
          have haR : (0 : ℝ) < (f.a : ℝ) := by exact_mod_cast ha_pos
          have hM6_pos : (0 : ℝ) < (M6 : ℝ) := by norm_num [M6]
          unfold PhaseInDisk at hph_disk
          cases hph : f.phase with
          | none =>
            have : (f.a : ℝ) / (M6 : ℝ) * vecNorm z.1 z.2 - (f.a : ℝ) / (M6 : ℝ) * vecNorm w.1 w.2 =
                ((f.a : ℝ) / (M6 : ℝ)) * (vecNorm z.1 z.2 - vecNorm w.1 w.2) := by ring
            rw [this, abs_mul, abs_of_pos (div_pos haR hM6_pos)]
            exact mul_le_mul_of_nonneg_left (vecNorm_sub_vecNorm_le _ _ _ _) (div_pos haR hM6_pos).le
          | some rv =>
            rcases rv with ⟨r, v⟩
            rw [hph] at hph_disk
            have hsub : -(((r : ℝ) * z.1 + (v : ℝ) * z.2) / (M6 : ℝ)) -
                -(((r : ℝ) * w.1 + (v : ℝ) * w.2) / (M6 : ℝ)) =
                -(((r : ℝ) * (z.1 - w.1) + (v : ℝ) * (z.2 - w.2)) / (M6 : ℝ)) := by ring
            rw [hsub, abs_neg, abs_div, abs_of_pos hM6_pos]
            have hcs := abs_dot_le_mul_vecNorm (r : ℝ) (v : ℝ) (z.1 - w.1) (z.2 - w.2)
            have hrv_le : vecNorm (r : ℝ) (v : ℝ) ≤ (f.a : ℝ) := by
              rw [vecNorm, Real.sqrt_le_iff]
              refine ⟨haR.le, ?_⟩
              have : ((r * r + v * v : Int) : ℝ) ≤ ((f.a * f.a : Int) : ℝ) := by
                exact_mod_cast hph_disk
              push_cast at this; nlinarith
            have hprod : |(r : ℝ) * (z.1 - w.1) + (v : ℝ) * (z.2 - w.2)| ≤
                (f.a : ℝ) * vecNorm (z.1 - w.1) (z.2 - w.2) :=
              hcs.trans (mul_le_mul_of_nonneg_right hrv_le (vecNorm_nonneg _ _))
            calc
              |(r : ℝ) * (z.1 - w.1) + (v : ℝ) * (z.2 - w.2)| / (M6 : ℝ)
                  ≤ ((f.a : ℝ) * vecNorm (z.1 - w.1) (z.2 - w.2)) / (M6 : ℝ) :=
                    div_le_div_of_nonneg_right hprod hM6_pos.le
              _ = ((f.a : ℝ) / (M6 : ℝ)) * vecNorm (z.1 - w.1) (z.2 - w.2) := by ring
        calc
          |(PhiTerm f z + PhiList rest zs') - (PhiTerm f w + PhiList rest ws')|
              = |(PhiTerm f z - PhiTerm f w) + (PhiList rest zs' - PhiList rest ws')| := by ring_nf
          _ ≤ |PhiTerm f z - PhiTerm f w| + |PhiList rest zs' - PhiList rest ws'| := abs_add_le _ _
          _ ≤ ((f.a : ℝ) / (M6 : ℝ)) * vecNorm (z.1 - w.1) (z.2 - w.2) + _ := add_le_add hterm ih'

lemma bridgeFreqs_valid_props :
    ∀ f ∈ bridgeFreqs, 0 < f.a ∧ PhaseInDisk f := by
  decide

/-! #### Tree Soundness for `checkFTree` and `checkGTree` -/

private lemma F0List_eq_foldr (u : ℝ) :
    F0 u = (A0_INT : ℝ) / (M6 : ℝ) + bridgeFreqs.foldr (fun f s => F0Term f u + s) 0 := by
  unfold F0
  suffices ∀ fs : List FreqSpec,
      F0List fs u = (A0_INT : ℝ) / (M6 : ℝ) + fs.foldr (fun f s => F0Term f u + s) 0 from
    this bridgeFreqs
  intro fs
  induction fs with
  | nil => simp [F0List]
  | cons f rest ih => simp only [F0List, List.foldr_cons, ih]; ring

private lemma F0_chord_lower {xL xR u : ℝ} (hu : u ∈ Set.Icc xL xR) (hLR : xL ≤ xR) :
    min (F0 xL) (F0 xR) - (W2_CAP : ℝ) * (xR - xL) ^ 2 / 8 ≤ F0 u := by
  rcases eq_or_lt_of_le hLR with rfl | hlt
  · have : u = xL := le_antisymm hu.2 hu.1
    subst this; simp
  let lam : ℝ := (u - xL) / (xR - xL)
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hu.1) (sub_pos.mpr hlt).le
  have hlam1 : lam ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hu.2])
  have hu_eq : (1 - lam) * xL + lam * xR = u := by
    dsimp [lam]; have := (sub_pos.mpr hlt).ne'; field_simp; ring
  have hlist : ∀ fs : List FreqSpec, (∀ f ∈ fs, 0 < f.a) →
      (1 - lam) * fs.foldr (fun f s => F0Term f xL + s) 0 +
      lam * fs.foldr (fun f s => F0Term f xR + s) 0 -
      (fs.foldr (fun f acc => ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 + acc) 0) *
        ((xR - xL) ^ 2 / 8) ≤
      fs.foldr (fun f s => F0Term f u + s) 0 := by
    intro fs
    induction fs with
    | nil => intro _; simp
    | cons f rest ih =>
      intro hpos
      have ih' := ih (fun g hg => hpos g (List.mem_cons_of_mem f hg))
      have ha : 0 ≤ (f.a : ℝ) / (M6 : ℝ) :=
        div_nonneg (by exact_mod_cast (hpos f List.mem_cons_self).le) (by norm_num [M6])
      have hch := exp_chord_vecNorm_le (freqTheta f.p f.q) hlam0 hlam1 (xL := xL) (xR := xR)
      dsimp only at hch
      rw [hu_eq] at hch
      have hc_err : |Real.cos (freqTheta f.p f.q * u) -
          ((1 - lam) * Real.cos (freqTheta f.p f.q * xL) +
           lam * Real.cos (freqTheta f.p f.q * xR))| ≤
          (freqTheta f.p f.q) ^ 2 * (xR - xL) ^ 2 / 8 :=
        (abs_le_vecNorm_left _ _).trans hch
      rw [abs_le] at hc_err
      have hterm : (1 - lam) * F0Term f xL + lam * F0Term f xR -
          ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 * ((xR - xL) ^ 2 / 8) ≤
          F0Term f u := by
        unfold F0Term
        cases f.phase <;> nlinarith [hc_err.1, hc_err.2]
      simp only [List.foldr_cons]
      linarith
  have h1 := hlist bridgeFreqs (fun f hf => (bridgeFreqs_valid_props f hf).1)
  have hw2 := W2_lt_cap.le
  have hconv : min (F0 xL) (F0 xR) ≤ (1 - lam) * F0 xL + lam * F0 xR := by
    have hL : min (F0 xL) (F0 xR) ≤ F0 xL := min_le_left _ _
    have hR : min (F0 xL) (F0 xR) ≤ F0 xR := min_le_right _ _
    have h1l : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
    nlinarith
  have hF_lin : (1 - lam) * F0 xL + lam * F0 xR =
      (A0_INT : ℝ) / (M6 : ℝ) +
      ((1 - lam) * bridgeFreqs.foldr (fun f s => F0Term f xL + s) 0 +
       lam * bridgeFreqs.foldr (fun f s => F0Term f xR + s) 0) := by
    rw [F0List_eq_foldr xL, F0List_eq_foldr xR]; ring
  rw [F0List_eq_foldr u]
  have hw2_mul : (bridgeFreqs.foldr (fun f acc => ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 + acc) 0) *
      ((xR - xL) ^ 2 / 8) ≤ (W2_CAP : ℝ) * (xR - xL) ^ 2 / 8 := by
    have hnn : 0 ≤ (xR - xL) ^ 2 / 8 := by positivity
    nlinarith
  linarith

private lemma Gt_chord_upper {xL xR y : ℝ} (hy : y ∈ Set.Icc xL xR) (hLR : xL ≤ xR) :
    Gs tVal y ≤ max (Gs tVal xL) (Gs tVal xR) + (1 - tVal) * (W2_CAP : ℝ) * (xR - xL) ^ 2 / 8 := by
  rcases eq_or_lt_of_le hLR with rfl | hlt
  · have : y = xL := le_antisymm hy.2 hy.1
    subst this; simp
  let lam : ℝ := (y - xL) / (xR - xL)
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hlt).le
  have hlam1 : lam ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hy.2])
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hy_eq : (1 - lam) * xL + lam * xR = y := by
    dsimp [lam]; have := (sub_pos.mpr hlt).ne'; field_simp; ring
  have h1mt : 0 ≤ 1 - tVal := by norm_num [tVal, T_NUM, T_DEN]
  let zsY := bridgeFreqs.map (fun f => mixVec tVal f y)
  let zsL := bridgeFreqs.map (fun f => mixVec tVal f xL)
  let zsR := bridgeFreqs.map (fun f => mixVec tVal f xR)
  let zsCh := List.zipWith (fun z w => ((1 - lam) * z.1 + lam * w.1, (1 - lam) * z.2 + lam * w.2)) zsL zsR
  have hlenCh : zsCh.length = bridgeFreqs.length := by simp [zsCh, zsL, zsR]
  have hconv := PhiList_convex_valid (fs := bridgeFreqs)
    (fun f hf => (bridgeFreqs_valid_props f hf).1) h1lam hlam0 zsL zsR (by simp [zsL, zsR])
  have hlip := PhiList_lipschitz bridgeFreqs_valid_props zsY zsCh (by simp [zsY]) hlenCh
  have hzip_bound : (List.zip bridgeFreqs (List.zip zsY zsCh)).foldr
      (fun t acc => ((t.1.a : ℝ) / (M6 : ℝ)) * vecNorm (t.2.1.1 - t.2.2.1) (t.2.1.2 - t.2.2.2) + acc) 0 ≤
      (1 - tVal) * (bridgeFreqs.foldr (fun f acc =>
        ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 + acc) 0) * ((xR - xL) ^ 2 / 8) := by
    suffices ∀ fs : List FreqSpec, (∀ f ∈ fs, 0 < f.a) →
        (List.zip fs (List.zip (fs.map (fun f => mixVec tVal f y))
          (List.zipWith (fun z w => ((1 - lam) * z.1 + lam * w.1, (1 - lam) * z.2 + lam * w.2))
            (fs.map (fun f => mixVec tVal f xL)) (fs.map (fun f => mixVec tVal f xR))))).foldr
          (fun t acc => ((t.1.a : ℝ) / (M6 : ℝ)) * vecNorm (t.2.1.1 - t.2.2.1) (t.2.1.2 - t.2.2.2) + acc) 0 ≤
        (1 - tVal) * (fs.foldr (fun f acc =>
          ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 + acc) 0) * ((xR - xL) ^ 2 / 8) from
      this bridgeFreqs (fun f hf => (bridgeFreqs_valid_props f hf).1)
    intro fs
    induction fs with
    | nil => intro _; simp
    | cons f rest ih =>
      intro hpos
      have ih' := ih (fun g hg => hpos g (List.mem_cons_of_mem f hg))
      simp only [List.map_cons, List.zipWith_cons_cons, List.zip_cons_cons, List.foldr_cons]
      have ha : 0 ≤ (f.a : ℝ) / (M6 : ℝ) :=
        div_nonneg (by exact_mod_cast (hpos f List.mem_cons_self).le) (by norm_num [M6])
      have hdiff1 : (mixVec tVal f y).1 - ((1 - lam) * (mixVec tVal f xL).1 + lam * (mixVec tVal f xR).1) =
          (1 - tVal) * (Real.cos (freqTheta f.p f.q * y) -
            ((1 - lam) * Real.cos (freqTheta f.p f.q * xL) + lam * Real.cos (freqTheta f.p f.q * xR))) := by
        unfold mixVec; ring
      have hdiff2 : (mixVec tVal f y).2 - ((1 - lam) * (mixVec tVal f xL).2 + lam * (mixVec tVal f xR).2) =
          (1 - tVal) * (Real.sin (freqTheta f.p f.q * y) -
            ((1 - lam) * Real.sin (freqTheta f.p f.q * xL) + lam * Real.sin (freqTheta f.p f.q * xR))) := by
        unfold mixVec; ring
      rw [hdiff1, hdiff2, vecNorm_smul h1mt]
      set vn := vecNorm
        (Real.cos (freqTheta f.p f.q * y) -
          ((1 - lam) * Real.cos (freqTheta f.p f.q * xL) + lam * Real.cos (freqTheta f.p f.q * xR)))
        (Real.sin (freqTheta f.p f.q * y) -
          ((1 - lam) * Real.sin (freqTheta f.p f.q * xL) + lam * Real.sin (freqTheta f.p f.q * xR)))
      have hch : vn ≤ (freqTheta f.p f.q) ^ 2 * (xR - xL) ^ 2 / 8 := by
        have h := exp_chord_vecNorm_le (freqTheta f.p f.q) hlam0 hlam1 (xL := xL) (xR := xR)
        dsimp only at h
        rw [hy_eq] at h
        exact h
      have hmul : ((f.a : ℝ) / (M6 : ℝ)) * ((1 - tVal) * vn) ≤
          (1 - tVal) * (((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2) * ((xR - xL) ^ 2 / 8) := by
        have h1 := mul_le_mul_of_nonneg_left hch (mul_nonneg ha h1mt)
        linarith
      linarith
  have hw2 := W2_lt_cap.le
  have hphi_le : Phi zsY ≤ (1 - lam) * Phi zsL + lam * Phi zsR +
      ((1 - tVal) * (W2_CAP : ℝ) * (xR - xL) ^ 2 / 8) := by
    have habs := le_abs_self (PhiList bridgeFreqs zsY - PhiList bridgeFreqs zsCh)
    have hnn : 0 ≤ (1 - tVal) * ((xR - xL) ^ 2 / 8) := by positivity
    unfold Phi
    nlinarith
  have hmax : (1 - lam) * Gs tVal xL + lam * Gs tVal xR ≤ max (Gs tVal xL) (Gs tVal xR) := by
    have hL : Gs tVal xL ≤ max (Gs tVal xL) (Gs tVal xR) := le_max_left _ _
    have hR : Gs tVal xR ≤ max (Gs tVal xL) (Gs tVal xR) := le_max_right _ _
    nlinarith
  have hGs_eq : Gs tVal y = (A0_INT : ℝ) / (M6 : ℝ) + Phi zsY := rfl
  have hGsL : Gs tVal xL = (A0_INT : ℝ) / (M6 : ℝ) + Phi zsL := rfl
  have hGsR : Gs tVal xR = (A0_INT : ℝ) / (M6 : ℝ) + Phi zsR := rfl
  have hcomb : (A0_INT : ℝ) / (M6 : ℝ) + ((1 - lam) * Phi zsL + lam * Phi zsR) =
      (1 - lam) * Gs tVal xL + lam * Gs tVal xR := by
    rw [hGsL, hGsR]; ring
  linarith

private lemma checkFTree_sound {pfs : List PrecompFreq}
    (hvp : List.Forall₂ ValidPrecomp bridgeFreqs pfs)
    (chordF0 : Int)
    (hchord0_ge : (W2_CAP : ℝ) * ((M6 : ℝ) * (S15 : ℝ)) ≤ (chordF0 : ℝ) * (dSq8Val : ℝ)) :
    ∀ (rem lvl : Nat), rem + lvl = 12 →
    ∀ (xL : ℝ) (stsL : List (Int × Int)) (radL fLoL fLoR : Int),
    List.Forall₂ (StateValid radL xL) bridgeFreqs stsL →
    (fLoL : ℝ) ≤ F0 xL * (M6 : ℝ) * (S15 : ℝ) →
    (fLoR : ℝ) ≤ F0 (xL + ((2 ^ rem : Nat) : ℝ) / (D_MESH : ℝ)) * (M6 : ℝ) * (S15 : ℝ) →
    checkFTree pfs chordF0 rem lvl stsL radL fLoL fLoR = true →
    ∀ u ∈ Set.Icc xL (xL + ((2 ^ rem : Nat) : ℝ) / (D_MESH : ℝ)), 0 < F0 u := by
  intro rem
  have hdSq8_pos : (0 : ℝ) < (dSq8Val : ℝ) := by norm_num [dSq8Val, D_MESH]
  have hMS_pos : (0 : ℝ) < (M6 : ℝ) * (S15 : ℝ) := by norm_num [M6, S15]
  have hleaf_chord : ∀ (r : Nat) (a : ℝ) (loL loR : Int),
      (loL : ℝ) ≤ F0 a * (M6 : ℝ) * (S15 : ℝ) →
      (loR : ℝ) ≤ F0 (a + ((2 ^ r : Nat) : ℝ) / (D_MESH : ℝ)) * (M6 : ℝ) * (S15 : ℝ) →
      (((4 ^ r : Nat) : Int) * chordF0 : Int) < loL →
      (((4 ^ r : Nat) : Int) * chordF0 : Int) < loR →
      ∀ u ∈ Set.Icc a (a + ((2 ^ r : Nat) : ℝ) / (D_MESH : ℝ)), 0 < F0 u := by
    intro r a loL loR hL hR hgtL hgtR u hu
    let b := a + ((2 ^ r : Nat) : ℝ) / (D_MESH : ℝ)
    have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
    have hch := F0_chord_lower hu hab
    have h4pow : ((4 ^ r : Nat) : ℝ) = ((2 : ℝ) ^ r) ^ 2 := by
      push_cast
      have h42 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h42, ← pow_mul, ← pow_mul, mul_comm]
    have hwidth : (b - a) ^ 2 / 8 = ((4 ^ r : Nat) : ℝ) / (dSq8Val : ℝ) := by
      dsimp [b]
      rw [h4pow]
      have hd_val : (dSq8Val : ℝ) = 8 * (D_MESH : ℝ) ^ 2 := by norm_num [dSq8Val, D_MESH]
      rw [hd_val]
      push_cast
      have hDne : (D_MESH : ℝ) ≠ 0 := by norm_num [D_MESH]
      field_simp [hDne]; ring
    have herr_MS : ((W2_CAP : ℝ) * (b - a) ^ 2 / 8) * ((M6 : ℝ) * (S15 : ℝ)) ≤
        ((4 ^ r : Nat) : ℝ) * (chordF0 : ℝ) := by
      rw [mul_div_assoc, hwidth]
      have h1 : (W2_CAP : ℝ) * (((4 ^ r : Nat) : ℝ) / (dSq8Val : ℝ)) * ((M6 : ℝ) * (S15 : ℝ)) =
          ((4 ^ r : Nat) : ℝ) * ((W2_CAP : ℝ) * ((M6 : ℝ) * (S15 : ℝ))) / (dSq8Val : ℝ) := by ring
      rw [h1, div_le_iff₀ hdSq8_pos]
      have h4_nn : (0 : ℝ) ≤ ((4 ^ r : Nat) : ℝ) := by positivity
      nlinarith
    have hL_real : ((4 ^ r : Nat) : ℝ) * (chordF0 : ℝ) < F0 a * ((M6 : ℝ) * (S15 : ℝ)) := by
      have hcast : ((((4 ^ r : Nat) : Int) * chordF0 : Int) : ℝ) < (loL : ℝ) := by
        exact_mod_cast hgtL
      rw [Int.cast_mul, Int.cast_natCast] at hcast
      linarith
    have hR_real : ((4 ^ r : Nat) : ℝ) * (chordF0 : ℝ) < F0 b * ((M6 : ℝ) * (S15 : ℝ)) := by
      have hcast : ((((4 ^ r : Nat) : Int) * chordF0 : Int) : ℝ) < (loR : ℝ) := by
        exact_mod_cast hgtR
      rw [Int.cast_mul, Int.cast_natCast] at hcast
      change _ ≤ F0 b * (M6 : ℝ) * (S15 : ℝ) at hR
      linarith
    have hmin_gt : ((4 ^ r : Nat) : ℝ) * (chordF0 : ℝ) <
        min (F0 a) (F0 b) * ((M6 : ℝ) * (S15 : ℝ)) := by
      rcases min_cases (F0 a) (F0 b) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; exact hL_real
      · rw [heq]; exact hR_real
    have hpos_MS : 0 < F0 u * ((M6 : ℝ) * (S15 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hch hMS_pos.le
      linarith
    by_contra hnp
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hnp) hMS_pos.le
    linarith
  induction rem with
  | zero =>
    intro lvl _ xL stsL radL fLoL fLoR _ hfL hfR hchk
    unfold checkFTree at hchk
    simp only [Bool.and_eq_true, iBlt_iff] at hchk
    exact hleaf_chord 0 xL fLoL fLoR hfL hfR (by simpa [Nat.pow] using hchk.1)
      (by simpa [Nat.pow] using hchk.2)
  | succ rem' ih =>
    intro lvl hlvl_sum xL stsL radL fLoL fLoR hstL hfL hfR hchk
    unfold checkFTree at hchk
    by_cases hprune : (iBlt (Int.mul (Int.ofNat (Nat.pow 4 (Nat.succ rem'))) chordF0) fLoL &&
                       iBlt (Int.mul (Int.ofNat (Nat.pow 4 (Nat.succ rem'))) chordF0) fLoR) = true
    · simp only [Bool.and_eq_true, iBlt_iff] at hprune
      exact hleaf_chord (rem' + 1) xL fLoL fLoR hfL hfR
        (by simpa [int_mul_eq] using hprune.1) (by simpa [int_mul_eq] using hprune.2)
    · simp only [hprune, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hstep : stepStatesAtLevel lvl pfs stsL with
      | none => rw [hstep] at hchk; contradiction
      | some stsM =>
        rw [hstep] at hchk
        dsimp only at hchk
        simp only [Bool.and_eq_true] at hchk
        have hlvl_lt : lvl < 12 := by omega
        have h11_sub : 11 - lvl = rem' := by omega
        have hstM := stepStatesAtLevel_sound hlvl_lt hvp hstL hstep
        rw [h11_sub] at hstM
        let xM := xL + ((2 ^ rem' : Nat) : ℝ) / (D_MESH : ℝ)
        have hstM' : List.Forall₂ (StateValid (Int.add radL 54) xM) bridgeFreqs stsM := hstM
        let fLoM := evalFLowerStep (Int.add radL 54) pfs stsM (Int.mul A0_INT S15)
        have hfM : (fLoM : ℝ) ≤ F0 xM * (M6 : ℝ) * (S15 : ℝ) := by
          have h1 := evalFLowerStep_sound hvp hstM' (Int.mul A0_INT S15)
          rw [F0List_eq_foldr xM]
          have hbase : ((Int.mul A0_INT S15 : Int) : ℝ) =
              ((A0_INT : ℝ) / (M6 : ℝ)) * (M6 : ℝ) * (S15 : ℝ) := by
            simp only [int_mul_eq, Int.cast_mul]
            have : (M6 : ℝ) ≠ 0 := by norm_num [M6]
            field_simp
          rw [hbase] at h1
          change (fLoM : ℝ) ≤ _ at h1; linarith
        have hxR_eq : xM + ((2 ^ rem' : Nat) : ℝ) / (D_MESH : ℝ) =
            xL + ((2 ^ (rem' + 1) : Nat) : ℝ) / (D_MESH : ℝ) := by
          dsimp [xM]; rw [Nat.pow_succ]; push_cast; ring
        have hleft := ih (lvl + 1) (by omega) xL stsL radL fLoL fLoM hstL hfL hfM hchk.1
        have hright := ih (lvl + 1) (by omega) xM stsM (Int.add radL 54) fLoM fLoR
          hstM' hfM (by rw [hxR_eq]; exact hfR) hchk.2
        intro u hu
        by_cases hum : u ≤ xM
        · exact hleft u ⟨hu.1, hum⟩
        · exact hright u ⟨le_of_not_ge hum, by rw [hxR_eq]; exact hu.2⟩

private lemma checkGTree_sound {pfs : List PrecompFreq}
    (hvp : List.Forall₂ ValidPrecomp bridgeFreqs pfs)
    (chordG0 : Int)
    (hchord0_ge : ((T_DEN : ℝ) - (T_NUM : ℝ)) * (W2_CAP : ℝ) * ((M6 : ℝ) * (S15 : ℝ)) ≤
      (chordG0 : ℝ) * ((T_DEN : ℝ) * (dSq8Val : ℝ))) :
    ∀ (rem lvl : Nat), rem + lvl = 12 →
    ∀ (xL : ℝ) (stsL : List (Int × Int)) (radL gHiL gHiR : Int),
    List.Forall₂ (StateValid radL xL) bridgeFreqs stsL →
    Gs tVal xL * (M6 : ℝ) * (S15 : ℝ) ≤ (gHiL : ℝ) →
    Gs tVal (xL + ((2 ^ rem : Nat) : ℝ) / (D_MESH : ℝ)) * (M6 : ℝ) * (S15 : ℝ) ≤ (gHiR : ℝ) →
    checkGTree pfs chordG0 rem lvl stsL radL gHiL gHiR = true →
    ∀ y ∈ Set.Icc xL (xL + ((2 ^ rem : Nat) : ℝ) / (D_MESH : ℝ)), Gs tVal y < 0 := by
  intro rem
  have hdR : (0 : ℝ) < (T_DEN : ℝ) * (dSq8Val : ℝ) := by norm_num [T_DEN, dSq8Val, D_MESH]
  have hMS_pos : (0 : ℝ) < (M6 : ℝ) * (S15 : ℝ) := by norm_num [M6, S15]
  have hleaf_chord : ∀ (r : Nat) (a : ℝ) (hiL hiR : Int),
      Gs tVal a * (M6 : ℝ) * (S15 : ℝ) ≤ (hiL : ℝ) →
      Gs tVal (a + ((2 ^ r : Nat) : ℝ) / (D_MESH : ℝ)) * (M6 : ℝ) * (S15 : ℝ) ≤ (hiR : ℝ) →
      hiL + (((4 ^ r : Nat) : Int) * chordG0) < 0 →
      hiR + (((4 ^ r : Nat) : Int) * chordG0) < 0 →
      ∀ y ∈ Set.Icc a (a + ((2 ^ r : Nat) : ℝ) / (D_MESH : ℝ)), Gs tVal y < 0 := by
    intro r a hiL hiR hL hR hltL hltR y hy
    let b := a + ((2 ^ r : Nat) : ℝ) / (D_MESH : ℝ)
    have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
    have hch := Gt_chord_upper hy hab
    have h4pow : ((4 ^ r : Nat) : ℝ) = ((2 : ℝ) ^ r) ^ 2 := by
      push_cast
      have h42 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h42, ← pow_mul, ← pow_mul, mul_comm]
    have hwidth : (b - a) ^ 2 / 8 = ((4 ^ r : Nat) : ℝ) / (dSq8Val : ℝ) := by
      dsimp [b]; rw [h4pow]
      have hd_val : (dSq8Val : ℝ) = 8 * (D_MESH : ℝ) ^ 2 := by norm_num [dSq8Val, D_MESH]
      rw [hd_val]; push_cast
      have hDne : (D_MESH : ℝ) ≠ 0 := by norm_num [D_MESH]
      field_simp [hDne]; ring
    have herr_MS : ((1 - tVal) * (W2_CAP : ℝ) * (b - a) ^ 2 / 8) * ((M6 : ℝ) * (S15 : ℝ)) ≤
        ((4 ^ r : Nat) : ℝ) * (chordG0 : ℝ) := by
      rw [mul_div_assoc, hwidth]
      have ht_sub : 1 - tVal = ((T_DEN : ℝ) - (T_NUM : ℝ)) / (T_DEN : ℝ) := by
        unfold tVal; have : (T_DEN : ℝ) ≠ 0 := by norm_num [T_DEN]
        field_simp
      rw [ht_sub]
      have h1 : (((T_DEN : ℝ) - (T_NUM : ℝ)) / (T_DEN : ℝ)) * (W2_CAP : ℝ) *
          (((4 ^ r : Nat) : ℝ) / (dSq8Val : ℝ)) * ((M6 : ℝ) * (S15 : ℝ)) =
          ((4 ^ r : Nat) : ℝ) * (((T_DEN : ℝ) - (T_NUM : ℝ)) * (W2_CAP : ℝ) *
            ((M6 : ℝ) * (S15 : ℝ))) / ((T_DEN : ℝ) * (dSq8Val : ℝ)) := by ring
      rw [h1, div_le_iff₀ hdR]
      have h4_nn : (0 : ℝ) ≤ ((4 ^ r : Nat) : ℝ) := by positivity
      nlinarith
    have hL_real : Gs tVal a * ((M6 : ℝ) * (S15 : ℝ)) +
        ((4 ^ r : Nat) : ℝ) * (chordG0 : ℝ) < 0 := by
      have hcast : ((hiL + (((4 ^ r : Nat) : Int) * chordG0) : Int) : ℝ) < 0 := by
        exact_mod_cast hltL
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hcast
      linarith
    have hR_real : Gs tVal b * ((M6 : ℝ) * (S15 : ℝ)) +
        ((4 ^ r : Nat) : ℝ) * (chordG0 : ℝ) < 0 := by
      have hcast : ((hiR + (((4 ^ r : Nat) : Int) * chordG0) : Int) : ℝ) < 0 := by
        exact_mod_cast hltR
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hcast
      change Gs tVal b * (M6 : ℝ) * (S15 : ℝ) ≤ (hiR : ℝ) at hR
      linarith
    have hmax_lt : max (Gs tVal a) (Gs tVal b) * ((M6 : ℝ) * (S15 : ℝ)) +
        ((4 ^ r : Nat) : ℝ) * (chordG0 : ℝ) < 0 := by
      rcases max_cases (Gs tVal a) (Gs tVal b) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; exact hL_real
      · rw [heq]; exact hR_real
    have hneg_MS : Gs tVal y * ((M6 : ℝ) * (S15 : ℝ)) < 0 := by
      have := mul_le_mul_of_nonneg_right hch hMS_pos.le
      linarith
    by_contra hnn
    have := mul_nonneg (not_lt.mp hnn) hMS_pos.le
    linarith
  induction rem with
  | zero =>
    intro lvl _ xL stsL radL gHiL gHiR _ hgL hgR hchk
    unfold checkGTree at hchk
    simp only [Bool.and_eq_true, iBlt_iff] at hchk
    exact hleaf_chord 0 xL gHiL gHiR hgL hgR (by simpa [Nat.pow, int_add_eq] using hchk.1)
      (by simpa [Nat.pow, int_add_eq] using hchk.2)
  | succ rem' ih =>
    intro lvl hlvl_sum xL stsL radL gHiL gHiR hstL hgL hgR hchk
    unfold checkGTree at hchk
    by_cases hprune : (iBlt (Int.add gHiL (Int.mul (Int.ofNat (Nat.pow 4 (Nat.succ rem'))) chordG0)) 0 &&
                       iBlt (Int.add gHiR (Int.mul (Int.ofNat (Nat.pow 4 (Nat.succ rem'))) chordG0)) 0) = true
    · simp only [Bool.and_eq_true, iBlt_iff] at hprune
      exact hleaf_chord (rem' + 1) xL gHiL gHiR hgL hgR
        (by simpa [int_add_eq, int_mul_eq] using hprune.1)
        (by simpa [int_add_eq, int_mul_eq] using hprune.2)
    · simp only [hprune, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hstep : stepStatesAtLevel lvl pfs stsL with
      | none => rw [hstep] at hchk; contradiction
      | some stsM =>
        rw [hstep] at hchk
        dsimp only at hchk
        cases hevM : evalGtUpperStep (Int.add radL 54) pfs stsM (Int.mul A0_INT S15) with
        | none => rw [hevM] at hchk; contradiction
        | some gHiM =>
          rw [hevM] at hchk
          dsimp only at hchk
          simp only [Bool.and_eq_true] at hchk
          have hlvl_lt : lvl < 12 := by omega
          have h11_sub : 11 - lvl = rem' := by omega
          have hstM := stepStatesAtLevel_sound hlvl_lt hvp hstL hstep
          rw [h11_sub] at hstM
          let xM := xL + ((2 ^ rem' : Nat) : ℝ) / (D_MESH : ℝ)
          have hstM' : List.Forall₂ (StateValid (Int.add radL 54) xM) bridgeFreqs stsM := hstM
          have hgM : Gs tVal xM * (M6 : ℝ) * (S15 : ℝ) ≤ (gHiM : ℝ) := by
            have h1 := evalGtUpperStep_sound hvp hstM' (Int.mul A0_INT S15) hevM
            unfold Gs Phi
            have hbase : ((Int.mul A0_INT S15 : Int) : ℝ) =
                ((A0_INT : ℝ) / (M6 : ℝ)) * (M6 : ℝ) * (S15 : ℝ) := by
              simp only [int_mul_eq, Int.cast_mul]
              have : (M6 : ℝ) ≠ 0 := by norm_num [M6]
              field_simp
            rw [hbase] at h1; linarith
          have hxR_eq : xM + ((2 ^ rem' : Nat) : ℝ) / (D_MESH : ℝ) =
              xL + ((2 ^ (rem' + 1) : Nat) : ℝ) / (D_MESH : ℝ) := by
            dsimp [xM]; rw [Nat.pow_succ]; push_cast; ring
          have hleft := ih (lvl + 1) (by omega) xL stsL radL gHiL gHiM hstL hgL hgM hchk.1
          have hright := ih (lvl + 1) (by omega) xM stsM (Int.add radL 54) gHiM gHiR
            hstM' hgM (by rw [hxR_eq]; exact hgR) hchk.2
          intro y hy
          by_cases hym : y ≤ xM
          · exact hleft y ⟨hy.1, hym⟩
          · exact hright y ⟨le_of_not_ge hym, by rw [hxR_eq]; exact hy.2⟩

/-- Certified positivity of `F0` across `[-1, 1]`. -/
theorem F0_pos_on_Icc : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 < F0 u := by
  have hchk := checkBridgeF_true
  unfold checkBridgeF at hchk
  cases hmk : mkPrecompList bridgeFreqs with
  | none => rw [hmk] at hchk; contradiction
  | some pfs =>
    rw [hmk] at hchk
    dsimp only at hchk
    have hvp := mkPrecompList_sound bridgeFreqs pfs hmk
    have hst0 := initStates_valid bridgeFreqs pfs hvp
    cases hst1_eq : stepStatesAtLevel 0 pfs (initStates pfs) with
    | none => rw [hst1_eq] at hchk; contradiction
    | some sts1 =>
      rw [hst1_eq] at hchk
      dsimp only at hchk
      have hst1 := stepStatesAtLevel_sound (by decide : 0 < 12) hvp hst0 hst1_eq
      have h1_eq : (0 : ℝ) + ((2 ^ (11 - 0) : Nat) : ℝ) / (D_MESH : ℝ) = 1 := by norm_num [D_MESH]
      rw [h1_eq] at hst1
      have hbase : ((Int.mul A0_INT S15 : Int) : ℝ) =
          ((A0_INT : ℝ) / (M6 : ℝ)) * (M6 : ℝ) * (S15 : ℝ) := by
        simp only [int_mul_eq, Int.cast_mul]
        have : (M6 : ℝ) ≠ 0 := by norm_num [M6]
        field_simp
      have hf0 : (evalFLowerStep 0 pfs (initStates pfs) (Int.mul A0_INT S15) : ℝ) ≤
          F0 0 * (M6 : ℝ) * (S15 : ℝ) := by
        have h := evalFLowerStep_sound hvp hst0 (Int.mul A0_INT S15)
        rw [F0List_eq_foldr 0]; rw [hbase] at h; linarith
      have hf1 : (evalFLowerStep 54 pfs sts1 (Int.mul A0_INT S15) : ℝ) ≤
          F0 (0 + ((2 ^ 11 : Nat) : ℝ) / (D_MESH : ℝ)) * (M6 : ℝ) * (S15 : ℝ) := by
        have h := evalFLowerStep_sound hvp hst1 (Int.mul A0_INT S15)
        have h01 : (0 : ℝ) + ((2 ^ 11 : Nat) : ℝ) / (D_MESH : ℝ) = 1 := by norm_num [D_MESH]
        rw [h01, F0List_eq_foldr 1]; rw [hbase] at h; linarith
      have hchord0 : (W2_CAP : ℝ) * ((M6 : ℝ) * (S15 : ℝ)) ≤ (chordF0Val : ℝ) * (dSq8Val : ℝ) := by
        unfold chordF0Val
        have hd : (0 : Int) < dSq8Val := by decide
        have := cDiv_ge hd (p := Int.mul W2_CAP (Int.mul M6 S15))
        simp only [int_mul_eq, Int.cast_mul] at this
        exact this
      have hpos01 := checkFTree_sound hvp chordF0Val hchord0 11 1 rfl 0 (initStates pfs) 0 _ _
        hst0 hf0 hf1 hchk
      have h01_end : (0 : ℝ) + ((2 ^ 11 : Nat) : ℝ) / (D_MESH : ℝ) = 1 := by norm_num [D_MESH]
      rw [h01_end] at hpos01
      intro u hu
      by_cases hu0 : 0 ≤ u
      · exact hpos01 u ⟨hu0, hu.2⟩
      · rw [← F0_neg u]
        exact hpos01 (-u) ⟨by linarith, by linarith [hu.1]⟩

/-- Certified upper bounds on `Gs tVal` across `[0, 2]` and `G1Val`. -/
theorem Gt_neg_and_G1_bound :
    (∀ y ∈ Set.Icc (0 : ℝ) 2, Gs tVal y < 0) ∧
    G1Val < -alphaVal * (1 - tVal) := by
  have hchk := checkBridgeG_true
  unfold checkBridgeG at hchk
  cases hmk : mkPrecompList bridgeFreqs with
  | none => rw [hmk] at hchk; contradiction
  | some pfs =>
    rw [hmk] at hchk
    dsimp only at hchk
    have hvp := mkPrecompList_sound bridgeFreqs pfs hmk
    have hst0 := initStates_valid bridgeFreqs pfs hvp
    cases hst1_eq : stepStatesAtLevel 0 pfs (initStates pfs) with
    | none => rw [hst1_eq] at hchk; contradiction
    | some sts1 =>
      rw [hst1_eq] at hchk
      dsimp only at hchk
      cases hst2_eq : stepStatesAtLevel 0 pfs sts1 with
      | none => rw [hst2_eq] at hchk; contradiction
      | some sts2 =>
        rw [hst2_eq] at hchk
        dsimp only at hchk
        have hst1 := stepStatesAtLevel_sound (by decide : 0 < 12) hvp hst0 hst1_eq
        have h1_eq : (0 : ℝ) + ((2 ^ (11 - 0) : Nat) : ℝ) / (D_MESH : ℝ) = 1 := by norm_num [D_MESH]
        rw [h1_eq] at hst1
        have hst2 := stepStatesAtLevel_sound (by decide : 0 < 12) hvp hst1 hst2_eq
        have h2_eq : (1 : ℝ) + ((2 ^ (11 - 0) : Nat) : ℝ) / (D_MESH : ℝ) = 2 := by norm_num [D_MESH]
        rw [h2_eq] at hst2
        cases hg0_eq : evalGtUpperStep 0 pfs (initStates pfs) (Int.mul A0_INT S15) with
        | none => rw [hg0_eq] at hchk; contradiction
        | some gHi0 =>
          cases hg1_eq : evalGtUpperStep 54 pfs sts1 (Int.mul A0_INT S15) with
          | none => rw [hg0_eq, hg1_eq] at hchk; contradiction
          | some gHi1 =>
            cases hg2_eq : evalGtUpperStep 108 pfs sts2 (Int.mul A0_INT S15) with
            | none => rw [hg0_eq, hg1_eq, hg2_eq] at hchk; contradiction
            | some gHi2 =>
              cases hg1u_eq : evalG1Upper pfs (Int.mul A0_INT S15) with
              | none => rw [hg0_eq, hg1_eq, hg2_eq, hg1u_eq] at hchk; contradiction
              | some g1Hi =>
                rw [hg0_eq, hg1_eq, hg2_eq, hg1u_eq] at hchk
                dsimp only at hchk
                simp only [Bool.and_eq_true, iBlt_iff] at hchk
                rcases hchk with ⟨⟨hokG1, htree01⟩, htree12⟩
                have hbase : ((Int.mul A0_INT S15 : Int) : ℝ) =
                    ((A0_INT : ℝ) / (M6 : ℝ)) * (M6 : ℝ) * (S15 : ℝ) := by
                  simp only [int_mul_eq, Int.cast_mul]
                  have : (M6 : ℝ) ≠ 0 := by norm_num [M6]
                  field_simp
                have hg0 : Gs tVal 0 * (M6 : ℝ) * (S15 : ℝ) ≤ (gHi0 : ℝ) := by
                  have h := evalGtUpperStep_sound hvp hst0 (Int.mul A0_INT S15) hg0_eq
                  unfold Gs Phi; rw [hbase] at h; linarith
                have hg1 : Gs tVal 1 * (M6 : ℝ) * (S15 : ℝ) ≤ (gHi1 : ℝ) := by
                  have h := evalGtUpperStep_sound hvp hst1 (Int.mul A0_INT S15) hg1_eq
                  unfold Gs Phi; rw [hbase] at h; linarith
                have hg2 : Gs tVal 2 * (M6 : ℝ) * (S15 : ℝ) ≤ (gHi2 : ℝ) := by
                  have h := evalGtUpperStep_sound hvp hst2 (Int.mul A0_INT S15) hg2_eq
                  unfold Gs Phi; rw [hbase] at h; linarith
                have hchordG0 : ((T_DEN : ℝ) - (T_NUM : ℝ)) * (W2_CAP : ℝ) * ((M6 : ℝ) * (S15 : ℝ)) ≤
                    (chordG0Val : ℝ) * ((T_DEN : ℝ) * (dSq8Val : ℝ)) := by
                  unfold chordG0Val
                  have hd : (0 : Int) < Int.mul T_DEN dSq8Val := by decide
                  have := cDiv_ge hd (p := Int.mul (Int.sub T_DEN T_NUM) (Int.mul W2_CAP (Int.mul M6 S15)))
                  simp only [int_mul_eq, int_sub_eq, Int.cast_mul, Int.cast_sub] at this ⊢
                  linarith
                have h01_end : (0 : ℝ) + ((2 ^ 11 : Nat) : ℝ) / (D_MESH : ℝ) = 1 := by norm_num [D_MESH]
                have h12_end : (1 : ℝ) + ((2 ^ 11 : Nat) : ℝ) / (D_MESH : ℝ) = 2 := by norm_num [D_MESH]
                have hneg01 := checkGTree_sound hvp chordG0Val hchordG0 11 1 rfl 0 (initStates pfs) 0
                  gHi0 gHi1 hst0 hg0 (by rw [h01_end]; exact hg1) htree01
                have hneg12 := checkGTree_sound hvp chordG0Val hchordG0 11 1 rfl 1 sts1 54
                  gHi1 gHi2 hst1 hg1 (by rw [h12_end]; exact hg2) htree12
                rw [h01_end] at hneg01
                rw [h12_end] at hneg12
                have hg1u : G1Val * (M6 : ℝ) * (S15 : ℝ) ≤ (g1Hi : ℝ) := by
                  have h := evalG1Upper_sound hvp (Int.mul A0_INT S15) hg1u_eq
                  unfold G1Val Phi; rw [hbase] at h; linarith
                have hg1_lt : G1Val < -alphaVal * (1 - tVal) := by
                  have hcast : ((Int.mul g1Hi (Int.mul 10000 T_DEN) : Int) : ℝ) <
                      ((Int.neg (Int.mul 7396 (Int.mul (Int.sub T_DEN T_NUM) (Int.mul M6 S15))) : Int) : ℝ) := by
                    exact_mod_cast hokG1
                  simp only [int_mul_eq, int_neg_eq, int_sub_eq, Int.cast_mul, Int.cast_neg,
                    Int.cast_sub] at hcast
                  unfold alphaVal tVal
                  norm_num [T_NUM, T_DEN, M6, S15] at hcast hg1u ⊢
                  linarith
                refine ⟨fun y hy => ?_, hg1_lt⟩
                by_cases hy1 : y ≤ 1
                · exact hneg01 y ⟨hy.1, hy1⟩
                · exact hneg12 y ⟨le_of_not_ge hy1, hy.2⟩

/-- Convexity of `s ↦ Gs s y` yields `Gs s y < -alphaVal * (s - tVal)` for all `s ∈ [tVal, 1]` and `y ∈ [0, 2]`. -/
theorem Gs_lt_slope {s y : ℝ} (hs : s ∈ Set.Icc tVal 1) (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    Gs s y < -alphaVal * (s - tVal) := by
  rcases Gt_neg_and_G1_bound with ⟨hGt, hG1⟩
  have h1mt_pos : 0 < 1 - tVal := by norm_num [tVal, T_NUM, T_DEN]
  let w0 : ℝ := (1 - s) / (1 - tVal)
  let w1 : ℝ := (s - tVal) / (1 - tVal)
  have hw0 : 0 ≤ w0 := div_nonneg (sub_nonneg.mpr hs.2) h1mt_pos.le
  have hw1 : 0 ≤ w1 := div_nonneg (sub_nonneg.mpr hs.1) h1mt_pos.le
  have hw_sum : w0 + w1 = 1 := by
    dsimp [w0, w1]; have := h1mt_pos.ne'; field_simp; ring
  let zsT := bridgeFreqs.map (fun f => mixVec tVal f y)
  let zs1 := bridgeFreqs.map (fun f => (uniformRe f.p f.q, uniformIm f.p f.q))
  have hzip_eq : List.zipWith (fun z w => (w0 * z.1 + w1 * w.1, w0 * z.2 + w1 * w.2)) zsT zs1 =
      bridgeFreqs.map (fun f => mixVec s f y) := by
    dsimp [zsT, zs1]
    suffices ∀ fs : List FreqSpec,
        List.zipWith (fun z w => (w0 * z.1 + w1 * w.1, w0 * z.2 + w1 * w.2))
          (fs.map (fun f => mixVec tVal f y))
          (fs.map (fun f => (uniformRe f.p f.q, uniformIm f.p f.q))) =
        fs.map (fun f => mixVec s f y) from this bridgeFreqs
    intro fs
    induction fs with
    | nil => rfl
    | cons f rest ih =>
      simp only [List.map_cons, List.zipWith_cons_cons, ih, List.cons.injEq, and_true]
      unfold mixVec
      have h1 : w0 * tVal + w1 = s := by
        dsimp [w0, w1]; have := h1mt_pos.ne'; field_simp; ring
      have h2 : w0 * (1 - tVal) = 1 - s := by
        dsimp [w0]; have := h1mt_pos.ne'; field_simp
      refine Prod.ext ?_ ?_ <;> dsimp
      · calc
          w0 * (tVal * uniformRe f.p f.q + (1 - tVal) * Real.cos (freqTheta f.p f.q * y)) +
              w1 * uniformRe f.p f.q
              = (w0 * tVal + w1) * uniformRe f.p f.q +
                (w0 * (1 - tVal)) * Real.cos (freqTheta f.p f.q * y) := by ring
          _ = s * uniformRe f.p f.q + (1 - s) * Real.cos (freqTheta f.p f.q * y) := by rw [h1, h2]
      · calc
          w0 * (tVal * uniformIm f.p f.q + (1 - tVal) * Real.sin (freqTheta f.p f.q * y)) +
              w1 * uniformIm f.p f.q
              = (w0 * tVal + w1) * uniformIm f.p f.q +
                (w0 * (1 - tVal)) * Real.sin (freqTheta f.p f.q * y) := by ring
          _ = s * uniformIm f.p f.q + (1 - s) * Real.sin (freqTheta f.p f.q * y) := by rw [h1, h2]
  have hconv := PhiList_convex_valid (fs := bridgeFreqs)
    (fun f hf => (bridgeFreqs_valid_props f hf).1) hw0 hw1 zsT zs1 (by simp [zsT, zs1])
  rw [hzip_eq] at hconv
  have hGs_le : Gs s y ≤ w0 * Gs tVal y + w1 * G1Val := by
    unfold Gs G1Val Phi
    have : (A0_INT : ℝ) / (M6 : ℝ) = (w0 + w1) * ((A0_INT : ℝ) / (M6 : ℝ)) := by
      rw [hw_sum, one_mul]
    linarith
  have hGt_y := hGt y hy
  rcases eq_or_lt_of_le hs.1 with rfl | hslt
  · have hw1_0 : w1 = 0 := by dsimp [w1]; simp
    have hw0_1 : w0 = 1 := by linarith
    rw [hw0_1, hw1_0] at hGs_le
    linarith
  · have hw1_pos : 0 < w1 := div_pos (sub_pos.mpr hslt) h1mt_pos
    have hmul0 : w0 * Gs tVal y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0 hGt_y.le
    have hmul1 : w1 * G1Val < w1 * (-alphaVal * (1 - tVal)) :=
      mul_lt_mul_of_pos_left hG1 hw1_pos
    have hrhs : w1 * (-alphaVal * (1 - tVal)) = -alphaVal * (s - tVal) := by
      dsimp [w1]; have := h1mt_pos.ne'; field_simp
    linarith

end IntervalAndTreeSoundness

/-! ### Section 5: Closed-Form Midpoint Geometric Telescoping Discrepancy -/

section MidpointTelescoping

lemma vecNorm_smul_abs (c x y : ℝ) : vecNorm (c * x) (c * y) = |c| * vecNorm x y := by
  unfold vecNorm
  have h : (c * x) ^ 2 + (c * y) ^ 2 = c ^ 2 * (x ^ 2 + y ^ 2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

noncomputable def midRe (θ : ℝ) (N : ℕ) : ℝ :=
  (∑ r ∈ Finset.range N, Real.cos (θ * ((r : ℝ) + 1 / 2) / (N : ℝ))) / (N : ℝ)

noncomputable def midIm (θ : ℝ) (N : ℕ) : ℝ :=
  (∑ r ∈ Finset.range N, Real.sin (θ * ((r : ℝ) + 1 / 2) / (N : ℝ))) / (N : ℝ)

lemma midVec_vecNorm_le_one (θ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    vecNorm (midRe θ N) (midIm θ N) ≤ 1 := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : midRe θ N = (1 / (N : ℝ)) * ∑ r ∈ Finset.range N, Real.cos (θ * ((r : ℝ) + 1 / 2) / (N : ℝ)) := by
    unfold midRe; ring
  have h2 : midIm θ N = (1 / (N : ℝ)) * ∑ r ∈ Finset.range N, Real.sin (θ * ((r : ℝ) + 1 / 2) / (N : ℝ)) := by
    unfold midIm; ring
  rw [h1, h2, vecNorm_smul (by positivity)]
  have hsum := vecNorm_sum_le (Finset.range N)
    (fun r => Real.cos (θ * ((r : ℝ) + 1 / 2) / (N : ℝ)))
    (fun r => Real.sin (θ * ((r : ℝ) + 1 / 2) / (N : ℝ)))
  have hones : (∑ r ∈ Finset.range N,
      vecNorm (Real.cos (θ * ((r : ℝ) + 1 / 2) / (N : ℝ)))
              (Real.sin (θ * ((r : ℝ) + 1 / 2) / (N : ℝ)))) = (N : ℝ) := by
    simp [vecNorm_cos_sin]
  rw [hones] at hsum
  calc
    (1 / (N : ℝ)) * vecNorm _ _ ≤ (1 / (N : ℝ)) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := one_div_mul_cancel hNR.ne'

private lemma sum_cos_odd_telescoping (u : ℝ) (m : ℕ) :
    2 * Real.sin u * (∑ r ∈ Finset.range m, Real.cos ((2 * (r : ℝ) + 1) * u)) =
      Real.sin (2 * (m : ℝ) * u) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 2 * (k : ℝ) * u = ((2 * (k : ℝ) + 1) * u) - u := by ring
    have h2 : 2 * ((k + 1 : ℕ) : ℝ) * u = ((2 * (k : ℝ) + 1) * u) + u := by push_cast; ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    ring

private lemma sum_sin_odd_telescoping (u : ℝ) (m : ℕ) :
    2 * Real.sin u * (∑ r ∈ Finset.range m, Real.sin ((2 * (r : ℝ) + 1) * u)) =
      1 - Real.cos (2 * (m : ℝ) * u) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 2 * (k : ℝ) * u = ((2 * (k : ℝ) + 1) * u) - u := by ring
    have h2 : 2 * ((k + 1 : ℕ) : ℝ) * u = ((2 * (k : ℝ) + 1) * u) + u := by push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring

/-- Exact closed-form midpoint target-integral discrepancy `|M_j - U_j| ≤ θ_j^2 / (24 * N^2)`. -/
theorem midpoint_uniform_vecNorm_le {p q N : ℕ} (hp : 0 < p) (hq : 0 < q) (hN : 1 ≤ N) :
    let θ := freqTheta p q
    vecNorm (midRe θ N - uniformRe p q) (midIm θ N - uniformIm p q) ≤
      θ ^ 2 / (24 * (N : ℝ) ^ 2) := by
  intro θ
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hπ : 0 < Real.pi := by linarith [Real.two_le_pi]
  have hθ_pos : 0 < θ := by dsimp [θ, freqTheta]; positivity
  let u : ℝ := θ / (2 * (N : ℝ))
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have h2Nu : 2 * (N : ℝ) * u = θ := by dsimp [u]; have := hNR.ne'; field_simp
  have hang_eq : ∀ r : ℕ, θ * ((r : ℝ) + 1 / 2) / (N : ℝ) = (2 * (r : ℝ) + 1) * u := by
    intro r; dsimp [u]; have := hNR.ne'; field_simp
  have hsum_c : (∑ r ∈ Finset.range N, Real.cos (θ * ((r : ℝ) + 1 / 2) / (N : ℝ))) =
      ∑ r ∈ Finset.range N, Real.cos ((2 * (r : ℝ) + 1) * u) :=
    Finset.sum_congr rfl fun r _ => by rw [hang_eq r]
  have hsum_s : (∑ r ∈ Finset.range N, Real.sin (θ * ((r : ℝ) + 1 / 2) / (N : ℝ))) =
      ∑ r ∈ Finset.range N, Real.sin ((2 * (r : ℝ) + 1) * u) :=
    Finset.sum_congr rfl fun r _ => by rw [hang_eq r]
  have hU_re : uniformRe p q = (Real.sin u / u) * midRe θ N := by
    unfold uniformRe midRe
    change Real.sin θ / θ = (Real.sin u / u) * ((∑ r ∈ Finset.range N, _) / (N : ℝ))
    rw [hsum_c]
    have htc := sum_cos_odd_telescoping u N
    rw [h2Nu] at htc
    rw [← htc, ← h2Nu]
    set S_c := ∑ r ∈ Finset.range N, Real.cos ((2 * (r : ℝ) + 1) * u)
    rw [div_mul_div_comm]
    have hnum : 2 * Real.sin u * S_c = 2 * (Real.sin u * S_c) := by ring
    have hden : 2 * (N : ℝ) * u = 2 * (u * (N : ℝ)) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hU_im : uniformIm p q = (Real.sin u / u) * midIm θ N := by
    unfold uniformIm midIm
    change (1 - Real.cos θ) / θ = (Real.sin u / u) * ((∑ r ∈ Finset.range N, _) / (N : ℝ))
    rw [hsum_s]
    have hts := sum_sin_odd_telescoping u N
    rw [h2Nu] at hts
    rw [← hts, ← h2Nu]
    set S_s := ∑ r ∈ Finset.range N, Real.sin ((2 * (r : ℝ) + 1) * u)
    rw [div_mul_div_comm]
    have hnum : 2 * Real.sin u * S_s = 2 * (Real.sin u * S_s) := by ring
    have hden : 2 * (N : ℝ) * u = 2 * (u * (N : ℝ)) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hdiff_re : midRe θ N - uniformRe p q = ((u - Real.sin u) / u) * midRe θ N := by
    rw [hU_re]; have := hu_pos.ne'; field_simp
  have hdiff_im : midIm θ N - uniformIm p q = ((u - Real.sin u) / u) * midIm θ N := by
    rw [hU_im]; have := hu_pos.ne'; field_simp
  rw [hdiff_re, hdiff_im, vecNorm_smul_abs]
  have hsinc_err : |(u - Real.sin u) / u| ≤ θ ^ 2 / (24 * (N : ℝ) ^ 2) := by
    rw [abs_div, abs_of_pos hu_pos, abs_sub_comm]
    have hsin3 := abs_sin_sub_le_cube_div_six u
    rw [abs_of_pos hu_pos] at hsin3
    calc
      |Real.sin u - u| / u ≤ (u ^ 3 / 6) / u := div_le_div_of_nonneg_right hsin3 hu_pos.le
      _ = u ^ 2 / 6 := by have := hu_pos.ne'; field_simp
      _ = θ ^ 2 / (24 * (N : ℝ) ^ 2) := by dsimp [u]; ring
  calc
    |(u - Real.sin u) / u| * vecNorm (midRe θ N) (midIm θ N)
        ≤ |(u - Real.sin u) / u| * 1 :=
          mul_le_mul_of_nonneg_left (midVec_vecNorm_le_one θ hN) (abs_nonneg _)
    _ = |(u - Real.sin u) / u| := mul_one _
    _ ≤ θ ^ 2 / (24 * (N : ℝ) ^ 2) := hsinc_err

end MidpointTelescoping

/-! ### Section 6: Quarter-Shift Empirical Expectation and Unordered-Pair Mixture -/

section EmpiricalMixture

lemma PhiList_smul {fs : List FreqSpec} {c : ℝ} (hc : 0 ≤ c) :
    ∀ zs : List (ℝ × ℝ),
    PhiList fs (zs.map (fun z => (c * z.1, c * z.2))) = c * PhiList fs zs := by
  induction fs with
  | nil => intro _; simp [PhiList]
  | cons f rest ih =>
    intro zs
    cases zs with
    | nil => simp [PhiList]
    | cons z zs' =>
      simp only [List.map_cons, PhiList, ih zs']
      have hterm : PhiTerm f (c * z.1, c * z.2) = c * PhiTerm f z := by
        unfold PhiTerm
        cases f.phase with
        | none =>
          rw [vecNorm_smul hc]; ring
        | some rv =>
          rcases rv with ⟨r, v⟩; ring
      rw [hterm]; ring

lemma PhiList_finset_avg_le {α : Type*} {S : Finset α} (_hS : S.Nonempty)
    {fs : List FreqSpec} (hpos : ∀ f ∈ fs, 0 < f.a) (z : α → FreqSpec → ℝ × ℝ) :
    PhiList fs (fs.map (fun f =>
      ((∑ p ∈ S, (z p f).1) / (S.card : ℝ), (∑ p ∈ S, (z p f).2) / (S.card : ℝ)))) ≤
      (∑ p ∈ S, PhiList fs (fs.map (fun f => z p f))) / (S.card : ℝ) := by
  induction fs with
  | nil => simp [PhiList]
  | cons f rest ih =>
    have ih' := ih (fun g hg => hpos g (List.mem_cons_of_mem f hg))
    simp only [List.map_cons, PhiList, Finset.sum_add_distrib, add_div]
    refine add_le_add ?_ ih'
    unfold PhiTerm
    cases f.phase with
    | some rv =>
      rcases rv with ⟨r, v⟩
      have hlin : -(((r : ℝ) * ((∑ p ∈ S, (z p f).1) / (S.card : ℝ)) +
                     (v : ℝ) * ((∑ p ∈ S, (z p f).2) / (S.card : ℝ))) / (M6 : ℝ)) =
          (∑ p ∈ S, -(((r : ℝ) * (z p f).1 + (v : ℝ) * (z p f).2) / (M6 : ℝ))) / (S.card : ℝ) := by
        simp only [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        ring
      exact le_of_eq hlin
    | none =>
      have ha : 0 ≤ (f.a : ℝ) / (M6 : ℝ) :=
        div_nonneg (by exact_mod_cast (hpos f List.mem_cons_self).le) (by norm_num [M6])
      have h1 : (∑ p ∈ S, (z p f).1) / (S.card : ℝ) = (1 / (S.card : ℝ)) * ∑ p ∈ S, (z p f).1 := by ring
      have h2 : (∑ p ∈ S, (z p f).2) / (S.card : ℝ) = (1 / (S.card : ℝ)) * ∑ p ∈ S, (z p f).2 := by ring
      rw [h1, h2, vecNorm_smul (by positivity)]
      have hsum := vecNorm_sum_le S (fun p => (z p f).1) (fun p => (z p f).2)
      calc
        ((f.a : ℝ) / (M6 : ℝ)) * ((1 / (S.card : ℝ)) * vecNorm _ _)
            ≤ ((f.a : ℝ) / (M6 : ℝ)) * ((1 / (S.card : ℝ)) * ∑ p ∈ S, vecNorm (z p f).1 (z p f).2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) ha
        _ = (∑ p ∈ S, ((f.a : ℝ) / (M6 : ℝ)) * vecNorm (z p f).1 (z p f).2) / (S.card : ℝ) := by
              rw [← Finset.mul_sum]; ring

noncomputable def qShift (N a : ℕ) : ℝ := ((a : ℝ) + 1 / 4) / (N : ℝ)

noncomputable def m2Vec (A : Finset ℕ) (N : ℕ) (f : FreqSpec) : ℝ × ℝ :=
  ((∑ a ∈ A, ∑ b ∈ A, Real.cos (freqTheta f.p f.q * (qShift N a + qShift N b))) / (A.card : ℝ) ^ 2,
   (∑ a ∈ A, ∑ b ∈ A, Real.sin (freqTheta f.p f.q * (qShift N a + qShift N b))) / (A.card : ℝ) ^ 2)

lemma empirical_F0_pos_and_le_Phi {A : Finset ℕ} {n : ℕ} (hsub : A ⊆ Finset.range (n + 1))
    (hk : 1 ≤ A.card) :
    let N := n + 1
    let kR := (A.card : ℝ)
    0 < (∑ a ∈ A, ∑ b ∈ A, F0 (qShift N a - qShift N b)) / kR ^ 2 ∧
    (∑ a ∈ A, ∑ b ∈ A, F0 (qShift N a - qShift N b)) / kR ^ 2 ≤
      (A0_INT : ℝ) / (M6 : ℝ) + Phi (bridgeFreqs.map (m2Vec A N)) := by
  intro N kR
  have hNR : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hkR : (0 : ℝ) < kR := by dsimp [kR]; exact_mod_cast hk
  have hA_ne : A.Nonempty := Finset.card_pos.mp hk
  have hdiff_mem : ∀ a ∈ A, ∀ b ∈ A, qShift N a - qShift N b ∈ Set.Icc (-1 : ℝ) 1 := by
    intro a ha b hb
    have ha_lt : a < N := Finset.mem_range.mp (hsub ha)
    have hb_lt : b < N := Finset.mem_range.mp (hsub hb)
    have haR : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp ha_lt
    have hbR : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hb_lt
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hsub_eq : qShift N a - qShift N b = ((a : ℝ) - (b : ℝ)) / (N : ℝ) := by
      unfold qShift; ring
    rw [hsub_eq]
    have hN_eq : (N : ℝ) = (n : ℝ) + 1 := by dsimp [N]; push_cast; rfl
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hNR, hN_eq]; linarith
    · rw [div_le_iff₀ hNR, hN_eq]; linarith
  -- 1) Strict positivity of empirical average of `F0`
  have hsum_pos : 0 < ∑ a ∈ A, ∑ b ∈ A, F0 (qShift N a - qShift N b) := by
    refine Finset.sum_pos (fun a ha => ?_) hA_ne
    exact Finset.sum_pos (fun b hb => F0_pos_on_Icc _ (hdiff_mem a ha b hb)) hA_ne
  refine ⟨div_pos hsum_pos (pow_pos hkR 2), ?_⟩
  -- 2) Upper bound by `(A0_INT / M6) + Phi (m2Vec)`
  have hF0_expand : (∑ a ∈ A, ∑ b ∈ A, F0 (qShift N a - qShift N b)) / kR ^ 2 =
      (A0_INT : ℝ) / (M6 : ℝ) +
      (∑ a ∈ A, ∑ b ∈ A, bridgeFreqs.foldr (fun f s => F0Term f (qShift N a - qShift N b) + s) 0) /
        kR ^ 2 := by
    have h1 : ∀ a b, F0 (qShift N a - qShift N b) =
        (A0_INT : ℝ) / (M6 : ℝ) +
        bridgeFreqs.foldr (fun f s => F0Term f (qShift N a - qShift N b) + s) 0 :=
      fun a b => F0List_eq_foldr _
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hk_ne := (pow_pos hkR 2).ne'
    dsimp [kR] at hk_ne ⊢
    field_simp [hk_ne]
  rw [hF0_expand]
  unfold Phi
  refine add_le_add le_rfl ?_
  suffices ∀ fs : List FreqSpec, (∀ f ∈ fs, 0 < f.a ∧ PhaseInDisk f) →
      (∑ a ∈ A, ∑ b ∈ A, fs.foldr (fun f s => F0Term f (qShift N a - qShift N b) + s) 0) / kR ^ 2 ≤
      PhiList fs (fs.map (m2Vec A N)) from
    this bridgeFreqs bridgeFreqs_valid_props
  intro fs
  induction fs with
  | nil => intro _; simp [PhiList]
  | cons f rest ih =>
    intro hvalid
    rcases hvalid f List.mem_cons_self with ⟨ha_pos, hdisk⟩
    have ih' := ih (fun g hg => hvalid g (List.mem_cons_of_mem f hg))
    simp only [List.foldr_cons, Finset.sum_add_distrib, add_div, List.map_cons, PhiList]
    refine add_le_add ?_ ih'
    let θ := freqTheta f.p f.q
    let mc : ℝ := (∑ a ∈ A, Real.cos (θ * qShift N a)) / kR
    let ms : ℝ := (∑ a ∈ A, Real.sin (θ * qShift N a)) / kR
    have hcos_diff : (∑ a ∈ A, ∑ b ∈ A, Real.cos (θ * (qShift N a - qShift N b))) / kR ^ 2 =
        mc ^ 2 + ms ^ 2 := by
      have hexp : ∀ a b, Real.cos (θ * (qShift N a - qShift N b)) =
          Real.cos (θ * qShift N a) * Real.cos (θ * qShift N b) +
          Real.sin (θ * qShift N a) * Real.sin (θ * qShift N b) := by
        intro a b; rw [mul_sub, Real.cos_sub]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
      dsimp [mc, ms]
      ring
    have hm2_re : (m2Vec A N f).1 = mc ^ 2 - ms ^ 2 := by
      unfold m2Vec; dsimp only
      change (∑ a ∈ A, ∑ b ∈ A, Real.cos (θ * (qShift N a + qShift N b))) / kR ^ 2 = _
      have hexp : ∀ a b, Real.cos (θ * (qShift N a + qShift N b)) =
          Real.cos (θ * qShift N a) * Real.cos (θ * qShift N b) -
          Real.sin (θ * qShift N a) * Real.sin (θ * qShift N b) := by
        intro a b; rw [mul_add, Real.cos_add]
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
      dsimp [mc, ms]
      ring
    have hm2_im : (m2Vec A N f).2 = 2 * mc * ms := by
      unfold m2Vec; dsimp only
      change (∑ a ∈ A, ∑ b ∈ A, Real.sin (θ * (qShift N a + qShift N b))) / kR ^ 2 = _
      have hexp : ∀ a b, Real.sin (θ * (qShift N a + qShift N b)) =
          Real.sin (θ * qShift N a) * Real.cos (θ * qShift N b) +
          Real.cos (θ * qShift N a) * Real.sin (θ * qShift N b) := by
        intro a b; rw [mul_add, Real.sin_add]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
      dsimp [mc, ms]
      ring
    have hm2_norm : vecNorm (m2Vec A N f).1 (m2Vec A N f).2 = mc ^ 2 + ms ^ 2 := by
      rw [hm2_re, hm2_im, vecNorm_complex_sq]
    unfold F0Term PhiTerm
    have haR : (0 : ℝ) < (f.a : ℝ) := by exact_mod_cast ha_pos
    have hM6_pos : (0 : ℝ) < (M6 : ℝ) := by norm_num [M6]
    unfold PhaseInDisk at hdisk
    cases hph : f.phase with
    | none =>
      have hpull : (∑ a ∈ A, ∑ b ∈ A, ((f.a : ℝ) / (M6 : ℝ)) * Real.cos (θ * (qShift N a - qShift N b))) / kR ^ 2 =
          ((f.a : ℝ) / (M6 : ℝ)) * ((∑ a ∈ A, ∑ b ∈ A, Real.cos (θ * (qShift N a - qShift N b))) / kR ^ 2) := by
        simp_rw [← Finset.mul_sum]; ring
      change (∑ a ∈ A, ∑ b ∈ A, ((f.a : ℝ) / (M6 : ℝ)) * Real.cos (θ * (qShift N a - qShift N b))) / kR ^ 2 ≤ _
      rw [hpull, hcos_diff, hm2_norm]
    | some rv =>
      rcases rv with ⟨r, v⟩
      rw [hph] at hdisk
      have hpull : (∑ a ∈ A, ∑ b ∈ A, -(((f.a : ℝ) / (M6 : ℝ)) * Real.cos (θ * (qShift N a - qShift N b)))) / kR ^ 2 =
          -(((f.a : ℝ) / (M6 : ℝ)) * ((∑ a ∈ A, ∑ b ∈ A, Real.cos (θ * (qShift N a - qShift N b))) / kR ^ 2)) := by
        simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
      change (∑ a ∈ A, ∑ b ∈ A, -(((f.a : ℝ) / (M6 : ℝ)) * Real.cos (θ * (qShift N a - qShift N b)))) / kR ^ 2 ≤ _
      rw [hpull, hcos_diff, ← hm2_norm]
      have hcs := dot_le_mul_vecNorm (r : ℝ) (v : ℝ) (m2Vec A N f).1 (m2Vec A N f).2
      have hrv_le : vecNorm (r : ℝ) (v : ℝ) ≤ (f.a : ℝ) := by
        rw [vecNorm, Real.sqrt_le_iff]
        refine ⟨haR.le, ?_⟩
        have : ((r * r + v * v : Int) : ℝ) ≤ ((f.a * f.a : Int) : ℝ) := by exact_mod_cast hdisk
        push_cast at this; nlinarith
      have hdot_le : (r : ℝ) * (m2Vec A N f).1 + (v : ℝ) * (m2Vec A N f).2 ≤
          (f.a : ℝ) * vecNorm (m2Vec A N f).1 (m2Vec A N f).2 :=
        hcs.trans (mul_le_mul_of_nonneg_right hrv_le (vecNorm_nonneg _ _))
      have hdiv_le : ((r : ℝ) * (m2Vec A N f).1 + (v : ℝ) * (m2Vec A N f).2) / (M6 : ℝ) ≤
          ((f.a : ℝ) / (M6 : ℝ)) * vecNorm (m2Vec A N f).1 (m2Vec A N f).2 := by
        calc
          ((r : ℝ) * (m2Vec A N f).1 + (v : ℝ) * (m2Vec A N f).2) / (M6 : ℝ)
              ≤ ((f.a : ℝ) * vecNorm (m2Vec A N f).1 (m2Vec A N f).2) / (M6 : ℝ) :=
                div_le_div_of_nonneg_right hdot_le hM6_pos.le
          _ = ((f.a : ℝ) / (M6 : ℝ)) * vecNorm (m2Vec A N f).1 (m2Vec A N f).2 := by ring
      linarith

/-- Symmetric double-sum identity over `P_pairs = {(a, b) ∈ A × A : a ≤ b}`. -/
lemma sum_orderedPairs_two_mul (A : Finset ℕ) (φ : ℕ × ℕ → ℝ)
    (hsym : ∀ a b, φ (a, b) = φ (b, a)) :
    let P_pairs := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
    2 * (∑ p ∈ P_pairs, φ p) = (∑ a ∈ A, ∑ b ∈ A, φ (a, b)) + ∑ a ∈ A, φ (a, a) := by
  intro P_pairs
  let Q_pairs : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.2 ≤ p.1)
  let D_pairs : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 = p.2)
  have hU : P_pairs ∪ Q_pairs = A ×ˢ A := by
    ext p
    simp only [P_pairs, Q_pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_total p.1 p.2 with hle | hle
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hle⟩
  have hI : P_pairs ∩ Q_pairs = D_pairs := by
    ext p
    simp only [P_pairs, Q_pairs, D_pairs, Finset.mem_inter, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨h, h1⟩, ⟨_, h2⟩⟩; exact ⟨h, le_antisymm h1 h2⟩
    · rintro ⟨h, heq⟩; exact ⟨⟨h, le_of_eq heq⟩, ⟨h, le_of_eq heq.symm⟩⟩
  have hPQ : (∑ p ∈ Q_pairs, φ p) = ∑ p ∈ P_pairs, φ p := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      ext <;> simp_all
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩,
        by ext <;> rfl⟩
    · intro p _
      exact hsym p.1 p.2
  have hDA : (∑ p ∈ D_pairs, φ p) = ∑ a ∈ A, φ (a, a) := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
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
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases p with ⟨p1, p2⟩
      dsimp at hp ⊢
      rw [hp.2]
  have hunion := Finset.sum_union_inter (s₁ := P_pairs) (s₂ := Q_pairs) (f := φ)
  rw [hU, hI, hPQ, hDA, Finset.sum_product] at hunion
  linarith

lemma orderedPairs_two_mul_card (A : Finset ℕ) :
    2 * (((A ×ˢ A).filter (fun p => p.1 ≤ p.2)).card : ℝ) =
      (A.card : ℝ) * ((A.card : ℝ) + 1) := by
  have h := sum_orderedPairs_two_mul A (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  linarith

lemma W1_eq :
    bridgeFreqs.foldr (fun f acc => (f.a : ℝ) / (M6 : ℝ) + acc) 0 = (1899075 : ℝ) / (M6 : ℝ) := by
  norm_num [bridgeFreqs, M6]

end EmpiricalMixture

/-! ### Section 7: Core Intermediate-`k` Contradiction and Main Bound -/

section MainBridgeProof

/-- **Theorem (Strict Intermediate-`k` Multi-Frequency Midpoint-Convexity Bound):**
Every finite additive 2-basis supported on `{0, ..., n}` `A ⊆ {0, ..., n}` covering `{0, ..., n}` satisfies
`5000 * (n + 1) < 2241 * A.card ^ 2 + 8500 * A.card`
(equivalently `n + 1 < 0.4482 * k^2 + 1.7 * k` for all `k = A.card ≥ 1`). -/
theorem basis_intermediate_bound_lt {A : Finset ℕ} {n : ℕ} (h : isAdd2Basis A n) :
    DEN_mid * (n + 1) < NUM_mid * A.card ^ 2 + D_mid * A.card := by
  classical
  let k : ℕ := A.card
  let N : ℕ := n + 1
  have htri : 2 * N ≤ k * (k + 1) := two_mul_succ_le_card_mul_succ h
  have hN1 : 1 ≤ N := Nat.succ_pos n
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    rw [h0] at htri
    omega
  -- Case 1: Elementary pair-counting covers `1 ≤ k ≤ 23`
  by_cases hk24 : k < 24
  · unfold DEN_mid NUM_mid D_mid
    change 5000 * N < 2241 * k ^ 2 + 8500 * k
    have h5000 : 5000 * N ≤ 2500 * (k * (k + 1)) := by omega
    have hpoly : 2500 * (k * (k + 1)) < 2241 * k ^ 2 + 8500 * k := by nlinarith
    omega
  -- Case 2: `k ≥ 24` via quarter-shifted multi-frequency midpoint-convexity expectation
  have hk_ge24 : 24 ≤ k := not_lt.mp hk24
  by_contra hnot_lt
  have hassume : NUM_mid * k ^ 2 + D_mid * k ≤ DEN_mid * N := not_lt.mp hnot_lt
  have hN_gt298 : 299 ≤ N := by
    unfold DEN_mid NUM_mid D_mid at hassume
    have hk_sq : 24 * 24 ≤ k ^ 2 := by nlinarith
    nlinarith
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk1R_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  -- Empirical expectation of `F0` on `qShift N`
  rcases empirical_F0_pos_and_le_Phi h.1 hk1 with ⟨hemp_pos, hemp_le⟩
  -- Unordered pair set `P_pairs` of size `M_card = k * (k + 1) / 2`
  let P_pairs : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
  let MR : ℝ := (P_pairs.card : ℝ)
  have h2M : 2 * MR = (k : ℝ) * ((k : ℝ) + 1) := orderedPairs_two_mul_card A
  have hMR_pos : 0 < MR := by
    have h2M_pos : 0 < 2 * MR := by rw [h2M]; positivity
    linarith only [h2M_pos]
  -- Select one witness pair `w r ∈ P_pairs` with `(w r).1 + (w r).2 = r` for each `r < N`
  have hw_ex : ∀ r ∈ Finset.range N, ∃ p ∈ P_pairs, p.1 + p.2 = r := by
    intro r hr
    have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rcases h.2 r hr_le with ⟨a, ha, b, hb, hab⟩
    rcases le_total a b with hle | hle
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hle⟩, hab⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hle⟩, by omega⟩
  let w : ℕ → ℕ × ℕ := fun r =>
    if hr : r ∈ Finset.range N then Classical.choose (hw_ex r hr) else (0, 0)
  have hw_mem : ∀ r ∈ Finset.range N, w r ∈ P_pairs := by
    intro r hr; dsimp only [w]; split_ifs; exact (Classical.choose_spec (hw_ex r hr)).1
  have hw_sum : ∀ r ∈ Finset.range N, (w r).1 + (w r).2 = r := by
    intro r hr; dsimp only [w]; split_ifs; exact (Classical.choose_spec (hw_ex r hr)).2
  have hw_inj : Set.InjOn w (Finset.range N : Set ℕ) := by
    intro r1 hr1 r2 hr2 heq
    have h1 := hw_sum r1 hr1
    have h2 := hw_sum r2 hr2
    rw [heq] at h1
    exact h1.symm.trans h2
  let T_set : Finset (ℕ × ℕ) := (Finset.range N).image w
  have hT_sub : T_set ⊆ P_pairs := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
    exact hw_mem r hr
  have hT_card : T_set.card = N := by
    rw [Finset.card_image_of_injOn hw_inj, Finset.card_range]
  let S_set : Finset (ℕ × ℕ) := P_pairs \ T_set
  have hTS_disj : Disjoint T_set S_set := Finset.disjoint_sdiff
  have hTS_union : T_set ∪ S_set = P_pairs := Finset.union_sdiff_of_subset hT_sub
  have hM_split : (T_set.card : ℝ) + (S_set.card : ℝ) = MR := by
    dsimp [MR]
    have hcard := Finset.card_union_of_disjoint hTS_disj
    rw [hTS_union] at hcard
    exact_mod_cast hcard.symm
  rw [hT_card] at hM_split
  -- Mixture weight `s = N / MR = 2 * N / (k * (k + 1))`
  let s : ℝ := (N : ℝ) / MR
  have hs_eq : s = 2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    dsimp [s]; rw [← h2M]; ring
  have hs_le_one : s ≤ 1 := by
    dsimp [s]; rw [div_le_one hMR_pos]; linarith [show (0 : ℝ) ≤ (S_set.card : ℝ) by positivity]
  have h1ms_eq : 1 - s = (S_set.card : ℝ) / MR := by
    dsimp [s]; have := hMR_pos.ne'; field_simp; linarith
  -- Lower bound `(k + 1) * (s - tVal) ≥ 17 / 5 - tVal > 0`, which also proves `tVal ≤ s`
  have hassumeR : (2241 : ℝ) * (k : ℝ) ^ 2 + 8500 * (k : ℝ) ≤ 5000 * (N : ℝ) := by
    unfold DEN_mid NUM_mid D_mid at hassume
    exact_mod_cast hassume
  have hks_sub : ((k : ℝ) + 1) * (s - tVal) ≥ 17 / 5 - tVal := by
    have hks : ((k : ℝ) + 1) * s = 2 * (N : ℝ) / (k : ℝ) := by
      rw [hs_eq]; have h1 := hkR_pos.ne'; have h2 := hk1R_pos.ne'; field_simp [h1, h2]
    have h2Nk : 2 * (N : ℝ) / (k : ℝ) ≥ tVal * (k : ℝ) + 17 / 5 := by
      rw [ge_iff_le, le_div_iff₀ hkR_pos]
      unfold tVal
      norm_num [T_NUM, T_DEN]
      linarith
    calc
      ((k : ℝ) + 1) * (s - tVal) = ((k : ℝ) + 1) * s - ((k : ℝ) + 1) * tVal := by ring
      _ ≥ (tVal * (k : ℝ) + 17 / 5) - ((k : ℝ) + 1) * tVal := by linarith
      _ = 17 / 5 - tVal := by ring
  have hs_ge_t : tVal ≤ s := by
    have hpos : 0 < 17 / 5 - tVal := by norm_num [tVal, T_NUM, T_DEN]
    have : 0 < ((k : ℝ) + 1) * (s - tVal) := lt_of_lt_of_le hpos hks_sub
    have hsub_pos : 0 < s - tVal := by
      by_contra hnp
      have hprod_np := mul_nonpos_of_nonneg_of_nonpos hk1R_pos.le (not_lt.mp hnp)
      linarith only [this, hprod_np]
    exact sub_nonneg.mp hsub_pos.le
  -- Define pair-sum Fourier vectors `ZVec`, diagonal `DVec`, and target midpoint `MVec`
  let pairAngle (f : FreqSpec) (p : ℕ × ℕ) : ℝ := qShift N p.1 + qShift N p.2
  have hpair_in02 : ∀ p ∈ P_pairs, ∀ f : FreqSpec, pairAngle f p ∈ Set.Icc (0 : ℝ) 2 := by
    intro p hp _
    have hp_prod := (Finset.mem_filter.mp hp).1
    rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
    have h1 : p.1 < N := Finset.mem_range.mp (h.1 hp1)
    have h2 : p.2 < N := Finset.mem_range.mp (h.1 hp2)
    have h1R : (p.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp h1
    have h2R : (p.2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp h2
    have hN_eq : (N : ℝ) = (n : ℝ) + 1 := by dsimp [N]; push_cast; rfl
    dsimp [pairAngle, qShift]
    refine ⟨by positivity, ?_⟩
    rw [← add_div, div_le_iff₀ hNR_pos, hN_eq]
    linarith
  let ZVec (f : FreqSpec) : ℝ × ℝ :=
    ((∑ p ∈ P_pairs, Real.cos (freqTheta f.p f.q * (qShift N p.1 + qShift N p.2))) / MR,
     (∑ p ∈ P_pairs, Real.sin (freqTheta f.p f.q * (qShift N p.1 + qShift N p.2))) / MR)
  let DVec (f : FreqSpec) : ℝ × ℝ :=
    ((∑ a ∈ A, Real.cos (freqTheta f.p f.q * (qShift N a + qShift N a))) / (k : ℝ),
     (∑ a ∈ A, Real.sin (freqTheta f.p f.q * (qShift N a + qShift N a))) / (k : ℝ))
  have hDVec_norm : ∀ f : FreqSpec, vecNorm (DVec f).1 (DVec f).2 ≤ 1 := by
    intro f
    dsimp [DVec]
    have h1 : (∑ a ∈ A, Real.cos (freqTheta f.p f.q * (qShift N a + qShift N a))) / (k : ℝ) =
        (1 / (k : ℝ)) * ∑ a ∈ A, Real.cos (freqTheta f.p f.q * (qShift N a + qShift N a)) := by ring
    have h2 : (∑ a ∈ A, Real.sin (freqTheta f.p f.q * (qShift N a + qShift N a))) / (k : ℝ) =
        (1 / (k : ℝ)) * ∑ a ∈ A, Real.sin (freqTheta f.p f.q * (qShift N a + qShift N a)) := by ring
    rw [h1, h2, vecNorm_smul (by positivity)]
    have hsum := vecNorm_sum_le A
      (fun a => Real.cos (freqTheta f.p f.q * (qShift N a + qShift N a)))
      (fun a => Real.sin (freqTheta f.p f.q * (qShift N a + qShift N a)))
    have hones : (∑ a ∈ A, vecNorm
        (Real.cos (freqTheta f.p f.q * (qShift N a + qShift N a)))
        (Real.sin (freqTheta f.p f.q * (qShift N a + qShift N a)))) = (k : ℝ) := by
      simp [vecNorm_cos_sin, k]
    rw [hones] at hsum
    calc
      (1 / (k : ℝ)) * vecNorm _ _ ≤ (1 / (k : ℝ)) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hkR_pos.ne'
  -- Relate `m2Vec A N f` to `((k + 1) / k) * ZVec f - (1 / k) * DVec f`
  let scaledZ : List (ℝ × ℝ) :=
    (bridgeFreqs.map ZVec).map (fun z => ((((k : ℝ) + 1) / (k : ℝ)) * z.1,
                                          (((k : ℝ) + 1) / (k : ℝ)) * z.2))
  have hm2_diff : ∀ f : FreqSpec,
      (m2Vec A N f).1 - (((k : ℝ) + 1) / (k : ℝ)) * (ZVec f).1 = -(1 / (k : ℝ)) * (DVec f).1 ∧
      (m2Vec A N f).2 - (((k : ℝ) + 1) / (k : ℝ)) * (ZVec f).2 = -(1 / (k : ℝ)) * (DVec f).2 := by
    intro f
    have hsym_c := sum_orderedPairs_two_mul A
      (fun p => Real.cos (freqTheta f.p f.q * (qShift N p.1 + qShift N p.2)))
      (fun a b => by dsimp; rw [add_comm (qShift N a)])
    have hsym_s := sum_orderedPairs_two_mul A
      (fun p => Real.sin (freqTheta f.p f.q * (qShift N p.1 + qShift N p.2)))
      (fun a b => by dsimp; rw [add_comm (qShift N a)])
    dsimp only at hsym_c hsym_s
    unfold m2Vec
    dsimp only [ZVec, DVec]
    change ((∑ a ∈ A, ∑ b ∈ A, _) / (k : ℝ) ^ 2 - _ = _) ∧
           ((∑ a ∈ A, ∑ b ∈ A, _) / (k : ℝ) ^ 2 - _ = _)
    have hk_ne := hkR_pos.ne'
    have hM_ne := hMR_pos.ne'
    have hMR_eq : MR = (k : ℝ) * ((k : ℝ) + 1) / 2 := by linarith only [h2M]
    constructor
    · set S_all := ∑ a ∈ A, ∑ b ∈ A, Real.cos (freqTheta f.p f.q * (qShift N a + qShift N b))
      set S_pair := ∑ p ∈ P_pairs, Real.cos (freqTheta f.p f.q * (qShift N p.1 + qShift N p.2))
      set S_diag := ∑ a ∈ A, Real.cos (freqTheta f.p f.q * (qShift N a + qShift N a))
      have hS : S_all = 2 * S_pair - S_diag := by linarith only [hsym_c]
      field_simp [hk_ne, hM_ne]
      rw [hMR_eq, hS]; ring
    · set S_all := ∑ a ∈ A, ∑ b ∈ A, Real.sin (freqTheta f.p f.q * (qShift N a + qShift N b))
      set S_pair := ∑ p ∈ P_pairs, Real.sin (freqTheta f.p f.q * (qShift N p.1 + qShift N p.2))
      set S_diag := ∑ a ∈ A, Real.sin (freqTheta f.p f.q * (qShift N a + qShift N a))
      have hS : S_all = 2 * S_pair - S_diag := by linarith only [hsym_s]
      field_simp [hk_ne, hM_ne]
      rw [hMR_eq, hS]; ring
  -- Bound `Phi (m2Vec) ≤ ((k + 1) / k) * Phi (ZVec) + W1 / k`
  have hPhi_m2 : Phi (bridgeFreqs.map (m2Vec A N)) ≤
      (((k : ℝ) + 1) / (k : ℝ)) * Phi (bridgeFreqs.map ZVec) +
      ((1899075 : ℝ) / (M6 : ℝ)) / (k : ℝ) := by
    have hlip := PhiList_lipschitz bridgeFreqs_valid_props
      (bridgeFreqs.map (m2Vec A N)) scaledZ (by simp) (by simp [scaledZ])
    have hhom := PhiList_smul (fs := bridgeFreqs) (c := ((k : ℝ) + 1) / (k : ℝ)) (by positivity)
      (bridgeFreqs.map ZVec)
    have hzip_le : (List.zip bridgeFreqs (List.zip (bridgeFreqs.map (m2Vec A N)) scaledZ)).foldr
        (fun t acc => ((t.1.a : ℝ) / (M6 : ℝ)) * vecNorm (t.2.1.1 - t.2.2.1) (t.2.1.2 - t.2.2.2) + acc) 0 ≤
        (bridgeFreqs.foldr (fun f acc => (f.a : ℝ) / (M6 : ℝ) + acc) 0) * (1 / (k : ℝ)) := by
      dsimp [scaledZ]
      suffices ∀ fs : List FreqSpec, (∀ f ∈ fs, 0 < f.a) →
          (List.zip fs (List.zip (fs.map (m2Vec A N))
            ((fs.map ZVec).map (fun z => ((((k : ℝ) + 1) / (k : ℝ)) * z.1,
                                          (((k : ℝ) + 1) / (k : ℝ)) * z.2))))).foldr
            (fun t acc => ((t.1.a : ℝ) / (M6 : ℝ)) * vecNorm (t.2.1.1 - t.2.2.1) (t.2.1.2 - t.2.2.2) + acc) 0 ≤
          (fs.foldr (fun f acc => (f.a : ℝ) / (M6 : ℝ) + acc) 0) * (1 / (k : ℝ)) from
        this bridgeFreqs (fun f hf => (bridgeFreqs_valid_props f hf).1)
      intro fs
      induction fs with
      | nil => intro _; simp
      | cons f rest ih =>
        intro hpos
        have ih' := ih (fun g hg => hpos g (List.mem_cons_of_mem f hg))
        simp only [List.map_cons, List.zip_cons_cons, List.foldr_cons]
        have ha : 0 ≤ (f.a : ℝ) / (M6 : ℝ) :=
          div_nonneg (by exact_mod_cast (hpos f List.mem_cons_self).le) (by norm_num [M6])
        rcases hm2_diff f with ⟨hd1, hd2⟩
        rw [hd1, hd2, vecNorm_smul_abs, abs_neg, abs_of_pos (by positivity : 0 < 1 / (k : ℝ))]
        have hdn := hDVec_norm f
        have hmul : ((f.a : ℝ) / (M6 : ℝ)) * ((1 / (k : ℝ)) * vecNorm (DVec f).1 (DVec f).2) ≤
            ((f.a : ℝ) / (M6 : ℝ)) * (1 / (k : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hdn (by positivity : 0 ≤ 1 / (k : ℝ))
          simpa [mul_one] using mul_le_mul_of_nonneg_left this ha
        linarith only [ih', hmul]
    rw [W1_eq] at hzip_le
    have hdiff_le : PhiList bridgeFreqs (bridgeFreqs.map (m2Vec A N)) - PhiList bridgeFreqs scaledZ ≤
        ((1899075 : ℝ) / (M6 : ℝ)) * (1 / (k : ℝ)) :=
      (abs_sub_le_iff.mp hlip).1.trans hzip_le
    dsimp [scaledZ] at hdiff_le
    rw [hhom] at hdiff_le
    unfold Phi
    have hdiv_eq : ((1899075 : ℝ) / (M6 : ℝ)) * (1 / (k : ℝ)) =
        ((1899075 : ℝ) / (M6 : ℝ)) / (k : ℝ) := mul_one_div _ _
    linarith only [hdiff_le, hdiv_eq]
  -- Identify the sum over `T_set` with `N * (midRe, midIm)`
  have hT_sum_cos : ∀ θ : ℝ,
      (∑ p ∈ T_set, Real.cos (θ * (qShift N p.1 + qShift N p.2))) = (N : ℝ) * midRe θ N := by
    intro θ
    dsimp [T_set]
    rw [Finset.sum_image (fun r1 hr1 r2 hr2 heq => hw_inj hr1 hr2 heq)]
    have hcongr : (∑ r ∈ Finset.range N, Real.cos (θ * (qShift N (w r).1 + qShift N (w r).2))) =
        ∑ r ∈ Finset.range N, Real.cos (θ * ((r : ℝ) + 1 / 2) / (N : ℝ)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hsr : ((w r).1 : ℝ) + ((w r).2 : ℝ) = (r : ℝ) := by exact_mod_cast hw_sum r hr
      have hq : qShift N (w r).1 + qShift N (w r).2 = ((r : ℝ) + 1 / 2) / (N : ℝ) := by
        unfold qShift; rw [← add_div, ← hsr]; ring
      rw [hq, mul_div_assoc]
    rw [hcongr]
    unfold midRe
    set S_sum := ∑ r ∈ Finset.range N, Real.cos (θ * ((r : ℝ) + 1 / 2) / (N : ℝ))
    have := hNR_pos.ne'; field_simp
  have hT_sum_sin : ∀ θ : ℝ,
      (∑ p ∈ T_set, Real.sin (θ * (qShift N p.1 + qShift N p.2))) = (N : ℝ) * midIm θ N := by
    intro θ
    dsimp [T_set]
    rw [Finset.sum_image (fun r1 hr1 r2 hr2 heq => hw_inj hr1 hr2 heq)]
    have hcongr : (∑ r ∈ Finset.range N, Real.sin (θ * (qShift N (w r).1 + qShift N (w r).2))) =
        ∑ r ∈ Finset.range N, Real.sin (θ * ((r : ℝ) + 1 / 2) / (N : ℝ)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hsr : ((w r).1 : ℝ) + ((w r).2 : ℝ) = (r : ℝ) := by exact_mod_cast hw_sum r hr
      have hq : qShift N (w r).1 + qShift N (w r).2 = ((r : ℝ) + 1 / 2) / (N : ℝ) := by
        unfold qShift; rw [← add_div, ← hsr]; ring
      rw [hq, mul_div_assoc]
    rw [hcongr]
    unfold midIm
    set S_sum := ∑ r ∈ Finset.range N, Real.sin (θ * ((r : ℝ) + 1 / 2) / (N : ℝ))
    have := hNR_pos.ne'; field_simp
  -- Replace target midpoints `(midRe, midIm)` inside `ZVec` by `(uniformRe, uniformIm)`:
  let ZUnifVec (f : FreqSpec) : ℝ × ℝ :=
    (s * uniformRe f.p f.q + (∑ p ∈ S_set, Real.cos (freqTheta f.p f.q * (qShift N p.1 + qShift N p.2))) / MR,
     s * uniformIm f.p f.q + (∑ p ∈ S_set, Real.sin (freqTheta f.p f.q * (qShift N p.1 + qShift N p.2))) / MR)
  have hZ_diff : ∀ f : FreqSpec,
      (ZVec f).1 - (ZUnifVec f).1 = s * (midRe (freqTheta f.p f.q) N - uniformRe f.p f.q) ∧
      (ZVec f).2 - (ZUnifVec f).2 = s * (midIm (freqTheta f.p f.q) N - uniformIm f.p f.q) := by
    intro f
    dsimp [ZVec, ZUnifVec, s]
    rw [← hTS_union, Finset.sum_union hTS_disj, Finset.sum_union hTS_disj,
        hT_sum_cos, hT_sum_sin]
    constructor <;> ring
  have hbridge_pq : ∀ f ∈ bridgeFreqs, 0 < f.p ∧ 0 < f.q := by decide
  have hs_pos : 0 < s := by dsimp [s]; positivity
  -- Bound `Phi (ZVec) ≤ Phi (ZUnifVec) + s * W2_CAP / (24 * N^2)`
  have hPhi_Z_unif : Phi (bridgeFreqs.map ZVec) ≤
      Phi (bridgeFreqs.map ZUnifVec) + s * (W2_CAP : ℝ) / (24 * (N : ℝ) ^ 2) := by
    have hlip := PhiList_lipschitz bridgeFreqs_valid_props
      (bridgeFreqs.map ZVec) (bridgeFreqs.map ZUnifVec) (by simp) (by simp)
    have hzip_le : (List.zip bridgeFreqs (List.zip (bridgeFreqs.map ZVec) (bridgeFreqs.map ZUnifVec))).foldr
        (fun t acc => ((t.1.a : ℝ) / (M6 : ℝ)) * vecNorm (t.2.1.1 - t.2.2.1) (t.2.1.2 - t.2.2.2) + acc) 0 ≤
        s * (bridgeFreqs.foldr (fun f acc =>
          ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 + acc) 0) / (24 * (N : ℝ) ^ 2) := by
      suffices ∀ fs : List FreqSpec, (∀ f ∈ fs, 0 < f.a ∧ 0 < f.p ∧ 0 < f.q) →
          (List.zip fs (List.zip (fs.map ZVec) (fs.map ZUnifVec))).foldr
            (fun t acc => ((t.1.a : ℝ) / (M6 : ℝ)) * vecNorm (t.2.1.1 - t.2.2.1) (t.2.1.2 - t.2.2.2) + acc) 0 ≤
          s * (fs.foldr (fun f acc =>
            ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 + acc) 0) / (24 * (N : ℝ) ^ 2) from
        this bridgeFreqs (fun f hf => ⟨(bridgeFreqs_valid_props f hf).1, hbridge_pq f hf⟩)
      intro fs
      induction fs with
      | nil => intro _; simp
      | cons f rest ih =>
        intro hall
        rcases hall f List.mem_cons_self with ⟨ha, hp, hq⟩
        have ih' := ih (fun g hg => hall g (List.mem_cons_of_mem f hg))
        simp only [List.map_cons, List.zip_cons_cons, List.foldr_cons]
        have haR : 0 ≤ (f.a : ℝ) / (M6 : ℝ) :=
          div_nonneg (by exact_mod_cast ha.le) (by norm_num [M6])
        rcases hZ_diff f with ⟨hd1, hd2⟩
        rw [hd1, hd2, vecNorm_smul hs_pos.le]
        set vn := vecNorm (midRe (freqTheta f.p f.q) N - uniformRe f.p f.q)
          (midIm (freqTheta f.p f.q) N - uniformIm f.p f.q)
        have hmid : vn ≤ (freqTheta f.p f.q) ^ 2 / (24 * (N : ℝ) ^ 2) :=
          midpoint_uniform_vecNorm_le hp hq hN1
        have hmul : ((f.a : ℝ) / (M6 : ℝ)) * (s * vn) ≤
            s * (((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2) / (24 * (N : ℝ) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hmid (mul_nonneg haR hs_pos.le)
          calc
            ((f.a : ℝ) / (M6 : ℝ)) * (s * vn)
                = ((f.a : ℝ) / (M6 : ℝ) * s) * vn := by ring
            _ ≤ ((f.a : ℝ) / (M6 : ℝ) * s) * ((freqTheta f.p f.q) ^ 2 / (24 * (N : ℝ) ^ 2)) := h1
            _ = s * (((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2) / (24 * (N : ℝ) ^ 2) := by ring
        have hadd_div : s * (((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 +
            rest.foldr (fun f acc => ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 + acc) 0) /
            (24 * (N : ℝ) ^ 2) =
            s * (((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2) / (24 * (N : ℝ) ^ 2) +
            s * (rest.foldr (fun f acc => ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 + acc) 0) /
            (24 * (N : ℝ) ^ 2) := by ring
        rw [hadd_div]
        linarith only [ih', hmul]
    have hw2 := W2_lt_cap.le
    have hw2_s : s * (bridgeFreqs.foldr (fun f acc =>
        ((f.a : ℝ) / (M6 : ℝ)) * (freqTheta f.p f.q) ^ 2 + acc) 0) / (24 * (N : ℝ) ^ 2) ≤
        s * (W2_CAP : ℝ) / (24 * (N : ℝ) ^ 2) := by
      have hden_pos : 0 < 24 * (N : ℝ) ^ 2 := by positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 hs_pos.le) hden_pos.le
    unfold Phi
    have habs := le_abs_self (PhiList bridgeFreqs (bridgeFreqs.map ZVec) -
                              PhiList bridgeFreqs (bridgeFreqs.map ZUnifVec))
    linarith
  -- Bound `(A0_INT / M6) + Phi (ZUnifVec) < -alphaVal * (s - tVal)` by cases on `S_set.Nonempty`
  have hZUnif_lt : (A0_INT : ℝ) / (M6 : ℝ) + Phi (bridgeFreqs.map ZUnifVec) <
      -alphaVal * (s - tVal) := by
    by_cases hSne : S_set.Nonempty
    · have hScard_pos : (0 : ℝ) < (S_set.card : ℝ) := by exact_mod_cast hSne.card_pos
      have hZUnif_avg : bridgeFreqs.map ZUnifVec =
          bridgeFreqs.map (fun f =>
            ((∑ p ∈ S_set, (mixVec s f (qShift N p.1 + qShift N p.2)).1) / (S_set.card : ℝ),
             (∑ p ∈ S_set, (mixVec s f (qShift N p.1 + qShift N p.2)).2) / (S_set.card : ℝ))) := by
        apply List.map_congr_left
        intro f _
        unfold mixVec
        dsimp [ZUnifVec]
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        have h1 := hScard_pos.ne'
        have h2 := hMR_pos.ne'
        refine Prod.ext ?_ ?_ <;> dsimp
        · rw [h1ms_eq]; field_simp [h1, h2]
        · rw [h1ms_eq]; field_simp [h1, h2]
      rw [hZUnif_avg]
      have havg := PhiList_finset_avg_le hSne (fs := bridgeFreqs)
        (fun f hf => (bridgeFreqs_valid_props f hf).1)
        (fun p f => mixVec s f (qShift N p.1 + qShift N p.2))
      have hGs_each : ∀ p ∈ S_set, Gs s (qShift N p.1 + qShift N p.2) < -alphaVal * (s - tVal) := by
        intro p hp
        have hp_P : p ∈ P_pairs := (Finset.mem_sdiff.mp hp).1
        exact Gs_lt_slope ⟨hs_ge_t, hs_le_one⟩ (hpair_in02 p hp_P ⟨1, 1, 1, none⟩)
      have hsum_lt : (∑ p ∈ S_set, Gs s (qShift N p.1 + qShift N p.2)) <
          (S_set.card : ℝ) * (-alphaVal * (s - tVal)) := by
        calc
          (∑ p ∈ S_set, Gs s (qShift N p.1 + qShift N p.2))
              < ∑ _p ∈ S_set, (-alphaVal * (s - tVal)) :=
                Finset.sum_lt_sum_of_nonempty hSne hGs_each
          _ = (S_set.card : ℝ) * (-alphaVal * (s - tVal)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
      have hsum_Gs_eq : (∑ p ∈ S_set, Gs s (qShift N p.1 + qShift N p.2)) / (S_set.card : ℝ) =
          (A0_INT : ℝ) / (M6 : ℝ) +
          (∑ p ∈ S_set, PhiList bridgeFreqs (bridgeFreqs.map (fun f =>
            mixVec s f (qShift N p.1 + qShift N p.2)))) / (S_set.card : ℝ) := by
        unfold Gs Phi
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div]
        rw [mul_div_cancel_left₀ _ hScard_pos.ne']
      unfold Phi
      have hdiv_lt : (∑ p ∈ S_set, Gs s (qShift N p.1 + qShift N p.2)) / (S_set.card : ℝ) <
          -alphaVal * (s - tVal) := (div_lt_iff₀ hScard_pos).mpr (by linarith)
      linarith
    · have hS_emp : S_set = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      have hs1 : s = 1 := by
        have h0 : (S_set.card : ℝ) = 0 := by simp [hS_emp]
        have h1ms0 : 1 - s = 0 := by rw [h1ms_eq, h0, zero_div]
        linarith
      have hZ1 : bridgeFreqs.map ZUnifVec =
          bridgeFreqs.map (fun f => (uniformRe f.p f.q, uniformIm f.p f.q)) := by
        apply List.map_congr_left
        intro f _
        dsimp [ZUnifVec]
        simp [hS_emp, hs1]
      rw [hZ1, hs1]
      exact Gt_neg_and_G1_bound.2
  -- Combine all bounds after multiplying by `k`:
  have hk_emp_pos : 0 < (k : ℝ) * ((∑ a ∈ A, ∑ b ∈ A, F0 (qShift N a - qShift N b)) / (k : ℝ) ^ 2) :=
    mul_pos hkR_pos hemp_pos
  have hk_emp_le1 : (k : ℝ) * ((∑ a ∈ A, ∑ b ∈ A, F0 (qShift N a - qShift N b)) / (k : ℝ) ^ 2) ≤
      ((k : ℝ) + 1) * ((A0_INT : ℝ) / (M6 : ℝ) + Phi (bridgeFreqs.map ZVec)) +
      ((1899075 : ℝ) / (M6 : ℝ) - (A0_INT : ℝ) / (M6 : ℝ)) := by
    have hm1 := mul_le_mul_of_nonneg_left hemp_le hkR_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hPhi_m2 hkR_pos.le
    have hkc1 : (k : ℝ) * ((((k : ℝ) + 1) / (k : ℝ)) * Phi (bridgeFreqs.map ZVec)) =
        ((k : ℝ) + 1) * Phi (bridgeFreqs.map ZVec) := by
      have := hkR_pos.ne'; field_simp
    have hkc2 : (k : ℝ) * (((1899075 : ℝ) / (M6 : ℝ)) / (k : ℝ)) = (1899075 : ℝ) / (M6 : ℝ) := by
      have := hkR_pos.ne'; field_simp
    linarith
  have hk_Z_lt : ((k : ℝ) + 1) * ((A0_INT : ℝ) / (M6 : ℝ) + Phi (bridgeFreqs.map ZVec)) <
      -alphaVal * (17 / 5 - tVal) + (W2_CAP : ℝ) / (12 * (N : ℝ) * (k : ℝ)) := by
    have h1 : (A0_INT : ℝ) / (M6 : ℝ) + Phi (bridgeFreqs.map ZVec) <
        -alphaVal * (s - tVal) + s * (W2_CAP : ℝ) / (24 * (N : ℝ) ^ 2) := by
      linarith
    have hm := mul_lt_mul_of_pos_left h1 hk1R_pos
    have halpha_pos : 0 < alphaVal := by norm_num [alphaVal]
    have hslope_le : ((k : ℝ) + 1) * (-alphaVal * (s - tVal)) ≤ -alphaVal * (17 / 5 - tVal) := by
      have := mul_le_mul_of_nonneg_left hks_sub halpha_pos.le
      linarith
    have herr_eq : ((k : ℝ) + 1) * (s * (W2_CAP : ℝ) / (24 * (N : ℝ) ^ 2)) =
        (W2_CAP : ℝ) / (12 * (N : ℝ) * (k : ℝ)) := by
      rw [hs_eq]
      have hne1 := hkR_pos.ne'; have hne2 := hk1R_pos.ne'; have hne3 := hNR_pos.ne'
      field_simp [hne1, hne2, hne3]
      ring
    linarith
  have herr_num_le : (W2_CAP : ℝ) / (12 * (N : ℝ) * (k : ℝ)) ≤ (W2_CAP : ℝ) / (12 * 298 * 24) := by
    have hNk_nat : 12 * 298 * 24 ≤ 12 * N * k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 12 (by omega : 298 ≤ N)) hk_ge24
    have hNk : (12 * 298 * 24 : ℝ) ≤ 12 * (N : ℝ) * (k : ℝ) := by exact_mod_cast hNk_nat
    exact div_le_div_of_nonneg_left (by norm_num [W2_CAP]) (by norm_num) hNk
  have hresid_neg : -alphaVal * (17 / 5 - tVal) +
      ((1899075 : ℝ) / (M6 : ℝ) - (A0_INT : ℝ) / (M6 : ℝ)) +
      (W2_CAP : ℝ) / (12 * 298 * 24) < 0 := by
    norm_num [alphaVal, tVal, T_NUM, T_DEN, M6, A0_INT, W2_CAP]
  linarith

end MainBridgeProof

/-! ### Section 8: Exported Corollaries and Uniform Large-`n` Bridge Combinators -/

/-- **Theorem (`basis_intermediate_bound`):**
For every finite additive 2-basis supported on `{0, ..., n}` `A` covering `{0, ..., n}`,
`DEN_mid * (n + 1) ≤ NUM_mid * A.card ^ 2 + D_mid * A.card`
(`5000 * (n + 1) ≤ 2241 * A.card ^ 2 + 8500 * A.card`). -/
theorem basis_intermediate_bound {A : Finset ℕ} {n : ℕ} (h : isAdd2Basis A n) :
    DEN_mid * (n + 1) ≤ NUM_mid * A.card ^ 2 + D_mid * A.card :=
  (basis_intermediate_bound_lt h).le

/-- Real-valued strict intermediate bound `n + 1 < 0.4482 * k^2 + 1.7 * k`. -/
theorem basis_intermediate_bound_real {A : Finset ℕ} {n : ℕ} (h : isAdd2Basis A n) :
    (n : ℝ) + 1 < (2241 / 5000 : ℝ) * (A.card : ℝ) ^ 2 + (17 / 10 : ℝ) * (A.card : ℝ) := by
  have hlt : ((DEN_mid * (n + 1) : ℕ) : ℝ) <
      ((NUM_mid * A.card ^ 2 + D_mid * A.card : ℕ) : ℝ) := by
    exact_mod_cast basis_intermediate_bound_lt h
  unfold DEN_mid NUM_mid D_mid at hlt
  push_cast at hlt
  linarith

/-- Strict improvement over the 17-frequency `0.4484 * k^2 + 2 * k` baseline. -/
theorem basis_intermediate_bound_eriksson {A : Finset ℕ} {n : ℕ} (h : isAdd2Basis A n) :
    10000 * (n + 1) < 4484 * A.card ^ 2 + 20000 * A.card := by
  have hlt := basis_intermediate_bound_lt h
  unfold DEN_mid NUM_mid D_mid at hlt
  omega

/-- Dual maximal-span `n2Flat k` strict bound `5000 * (n2Flat k + 1) < 2241 * k^2 + 8500 * k` for `k ≥ 1`. -/
theorem n2Flat_intermediate_bound_lt {k : ℕ} (hk : 1 ≤ k) :
    DEN_mid * (n2Flat k + 1) < NUM_mid * k ^ 2 + D_mid * k := by
  rcases n2Flat_spec hk with ⟨A, hA, hcard⟩
  have hlt := basis_intermediate_bound_lt hA
  have hsq : A.card ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hcard 2
  calc
    DEN_mid * (n2Flat k + 1) < NUM_mid * A.card ^ 2 + D_mid * A.card := hlt
    _ ≤ NUM_mid * k ^ 2 + D_mid * k :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hsq) (Nat.mul_le_mul_left _ hcard)

/-- Dual maximal-span `n2Flat k` non-strict bound `5000 * (n2Flat k + 1) ≤ 2241 * k^2 + 8500 * k` for `k ≥ 1`. -/
theorem n2Flat_intermediate_bound {k : ℕ} (hk : 1 ≤ k) :
    DEN_mid * (n2Flat k + 1) ≤ NUM_mid * k ^ 2 + D_mid * k :=
  (n2Flat_intermediate_bound_lt hk).le

/-- Real-valued dual maximal-span bound `n2Flat k + 1 < 0.4482 * k^2 + 1.7 * k` for `k ≥ 1`. -/
theorem n2Flat_intermediate_bound_real {k : ℕ} (hk : 1 ≤ k) :
    (n2Flat k : ℝ) + 1 < (2241 / 5000 : ℝ) * (k : ℝ) ^ 2 + (17 / 10 : ℝ) * (k : ℝ) := by
  have hlt : ((DEN_mid * (n2Flat k + 1) : ℕ) : ℝ) <
      ((NUM_mid * k ^ 2 + D_mid * k : ℕ) : ℝ) := by
    exact_mod_cast n2Flat_intermediate_bound_lt hk
  unfold DEN_mid NUM_mid D_mid at hlt
  push_cast at hlt
  linarith

/-- General uniform bridge stitching `basis_intermediate_bound_real` with any large-`n` upper bound
valid for `n ≥ N0`, producing an unconditional all-`(A, n)` bound `n ≤ c * k^2 + d * k`. -/
theorem basis_uniform_bridge_of_large_n {N0 K : ℕ} {c d : ℝ}
    (hc : 0 ≤ c) (hc_le : c ≤ 2241 / 5000) (hd : 0 ≤ d)
    (hlarge : ∀ {A : Finset ℕ} {n : ℕ}, isAdd2Basis A n → N0 ≤ n →
      (n : ℝ) ≤ c * (A.card : ℝ) ^ 2 + d * (A.card : ℝ))
    (hlow_join : (2241 / 5000 - c) * (K : ℝ) + 17 / 10 ≤ d)
    (hhigh_join : (N0 : ℝ) ≤ c * ((K + 1 : ℕ) : ℝ) ^ 2 + d * ((K + 1 : ℕ) : ℝ)) :
    ∀ {A : Finset ℕ} {n : ℕ}, isAdd2Basis A n →
      (n : ℝ) ≤ c * (A.card : ℝ) ^ 2 + d * (A.card : ℝ) := by
  intro A n hA
  by_cases hn : N0 ≤ n
  · exact hlarge hA hn
  · by_cases hk : A.card ≤ K
    · have hmid := basis_intermediate_bound_real hA
      have hk_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
      have hk_le : (A.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
      have hdiff : 0 ≤ (2241 / 5000 : ℝ) - c := sub_nonneg.mpr hc_le
      have h1 : ((2241 / 5000 : ℝ) - c) * (A.card : ℝ) ≤ ((2241 / 5000 : ℝ) - c) * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hk_le hdiff
      have h2 : ((2241 / 5000 : ℝ) - c) * (A.card : ℝ) + 17 / 10 ≤ d := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 hk_nn
      nlinarith
    · have hk_ge : K + 1 ≤ A.card := by omega
      have hk_leR : ((K + 1 : ℕ) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hk_ge
      have hsq : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ (A.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hk_leR 2
      have hn_lt : (n : ℝ) < (N0 : ℝ) := by exact_mod_cast not_le.mp hn
      have hmon : c * ((K + 1 : ℕ) : ℝ) ^ 2 + d * ((K + 1 : ℕ) : ℝ) ≤
          c * (A.card : ℝ) ^ 2 + d * (A.card : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hsq hc) (mul_le_mul_of_nonneg_left hk_leR hd)
      linarith

/-- Dual `n2Flat k` uniform bridge corollary for all `k ≥ 1`. -/
theorem n2Flat_uniform_bridge_of_large_n {N0 K : ℕ} {c d : ℝ}
    (hc : 0 ≤ c) (hc_le : c ≤ 2241 / 5000) (hd : 0 ≤ d)
    (hlarge : ∀ {A : Finset ℕ} {n : ℕ}, isAdd2Basis A n → N0 ≤ n →
      (n : ℝ) ≤ c * (A.card : ℝ) ^ 2 + d * (A.card : ℝ))
    (hlow_join : (2241 / 5000 - c) * (K : ℝ) + 17 / 10 ≤ d)
    (hhigh_join : (N0 : ℝ) ≤ c * ((K + 1 : ℕ) : ℝ) ^ 2 + d * ((K + 1 : ℕ) : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    (n2Flat k : ℝ) ≤ c * (k : ℝ) ^ 2 + d * (k : ℝ) := by
  rcases n2Flat_spec hk with ⟨A, hA, hcard⟩
  have h1 := basis_uniform_bridge_of_large_n hc hc_le hd hlarge hlow_join hhigh_join hA
  have hcardR : (A.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
  have hsqR : (A.card : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcardR 2
  have hmon : c * (A.card : ℝ) ^ 2 + d * (A.card : ℝ) ≤ c * (k : ℝ) ^ 2 + d * (k : ℝ) :=
    add_le_add (mul_le_mul_of_nonneg_left hsqR hc) (mul_le_mul_of_nonneg_left hcardR hd)
  linarith

end Erdos791
