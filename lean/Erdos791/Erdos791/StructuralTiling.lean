import Erdos791.Basic

/-!
# Structural Tiling Theory, Kohonen `s = 5` Optimality, and Finite CRT Overflow Analysis

This module establishes five structural results for finite additive 2-bases and multi-segment
tilings associated with Erdős Problem #791:

1. **Exact Same-Pair 4-Segment Basis Truncation & Concrete Placements:**
   From `fourSegBasis_covers`, we prove `fourSegBasis_isAdd2Basis_trunc` producing an explicit
   additive 2-basis supported on `{0, ..., n}` of cardinality at most `(|I| + |J| + |K| + |L|) * t + |I|`
   covering `[0, m * t * (t - 1) - 1]` for every even `t ≥ 4` and `m ≥ 1`. We formally verify
   by kernel reduction (`decide`) that both concrete placements `(l = 26, m = 195)` (achieving
   asymptotic ratio `15 / 52`) and `(l = 42, m = 510)` (achieving Kohonen's record ratio `85 / 294`)
   satisfy the exact same-pair covering hypothesis.

2. **Counterexample to the Relaxed Union Premise (`t = 4, m = 4`):**
   Following the independent referee verification construction (`TileCheck.lean`), we verify
   that `I = J = {0}`, `K = {1}`, `L = {2}` at `t = 4, m = 4` satisfies the relaxed union
   condition `x - 1, x ∈ (J + K) ∪ (J + L) ∪ (K + L)` for all `x < 4`, yet its 4-segment basis
   fails to cover `40` and `43` in `[0, 48)`.

3. **Mixed-Pair 4-Segment Covering Theorem:**
   Following and attributing the local parity-division covering argument from the independent
   referee verification (`MixedTile.lean`), we prove `mixed_tile_local` and lift it to the
   global extended covering theorem `fourSegBasis_covers_extended` incorporating the three-way
   mixed conjunction `1 ≤ x ∧ x - 1 ∈ K + L ∧ x ∈ J + K ∧ x ∈ J + L`, together with a verified
   strict separation witness at `m = 4`.

4. **Global Optimality of `s = 5` in Kohonen's Parametric Family:**
   For `kohonenL s v = 4 * s + v + 5` and `kohonenM s v = 4 * v * (s + 1) + 2 * s ^ 2 + 10 * s + 2`,
   we establish the continuous envelope bound `M / L^2 ≤ 2 * (s + 1)^2 / (7 * s^2 + 13 * s + 9)`,
   its unique maximum `24 / 83` at `s = 5`, and the sharp discrete global maximum `85 / 294` across
   all `(s, v) ∈ ℕ × ℕ`, uniquely attained at `(s, v) = (5, 17)` (`L = 42, M = 510`).

5. **Finite Multi-Segment CRT Sufficiency & Frobenius Overflow Counterexamples (`r = 8, 9`):**
   We prove via exact Bézout modular uniqueness that naive length-`≈ t` coprime stride segments
   suffer Frobenius overflow at `y = p * q - p - q < U` for `r = 8` (`t = 44018`) and `r = 9`
   (`t = 30344`), leaving both `y` and `y + U` uncovered, and establish the complementary
   positive finite-segment CRT block-coverage theorem `coprime_segments_cover_block` once
   `Lp ≥ q`, `Lq ≥ p + U / q + 1`, and `(p - 1) * (q - 1) ≤ U`.
-/

namespace Erdos791

/-! ### Section 1: Exact Same-Pair 4-Segment Basis Truncation & Verified Witnesses -/

section SamePairTiling

/-- Exact same-pair tile-covering predicate required by `fourSegBasis_covers`: every block
`x < m` is either covered directly by `(I + J) ∪ (I + K) ∪ (I + L)` or has `{x - 1, x}`
contained within a single cross-pair sumset among `J + K`, `J + L`, or `K + L`. -/
abbrev SamePairTileCover (m : ℕ) (I J K L : Finset ℕ) : Prop :=
  ∀ x < m,
    (∃ a ∈ I, ∃ b ∈ J, a + b = x) ∨
    (∃ a ∈ I, ∃ b ∈ K, a + b = x) ∨
    (∃ a ∈ I, ∃ b ∈ L, a + b = x) ∨
    (1 ≤ x ∧ (∃ a ∈ J, ∃ b ∈ K, a + b = x - 1) ∧ (∃ a ∈ J, ∃ b ∈ K, a + b = x)) ∨
    (1 ≤ x ∧ (∃ a ∈ J, ∃ b ∈ L, a + b = x - 1) ∧ (∃ a ∈ J, ∃ b ∈ L, a + b = x)) ∨
    (1 ≤ x ∧ (∃ a ∈ K, ∃ b ∈ L, a + b = x - 1) ∧ (∃ a ∈ K, ∃ b ∈ L, a + b = x))

/-- **Truncated 4-Segment Additive 2-Basis Theorem:** For even `t ≥ 4` and `1 ≤ m`, if
`(I, J, K, L)` satisfies `SamePairTileCover m I J K L`, then truncating `fourSegBasis t I J K L`
to `[0, m * (t * (t - 1)) - 1]` yields a valid `isAdd2Basis` for `m * (t * (t - 1)) - 1` of
cardinality at most `(I.card + J.card + K.card + L.card) * t + I.card`. -/
theorem fourSegBasis_isAdd2Basis_trunc {t m : ℕ} (ht : 4 ≤ t) (heven : Even t) (hm : 1 ≤ m)
    (I J K L : Finset ℕ) (hcov : SamePairTileCover m I J K L) :
    isAdd2Basis ((fourSegBasis t I J K L).filter (· ≤ m * (t * (t - 1)) - 1))
      (m * (t * (t - 1)) - 1) ∧
    ((fourSegBasis t I J K L).filter (· ≤ m * (t * (t - 1)) - 1)).card ≤
      (I.card + J.card + K.card + L.card) * t + I.card := by
  have hU_pos : 1 ≤ t * (t - 1) := by
    have : 4 * 3 ≤ t * (t - 1) := Nat.mul_le_mul ht (by omega)
    omega
  have hmU_pos : 1 ≤ m * (t * (t - 1)) := Nat.mul_le_mul hm hU_pos
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_range.mpr (by omega)
  · intro n hn
    have hn_lt : n < m * (t * (t - 1)) := by omega
    rcases fourSegBasis_covers ht heven I J K L hcov n hn_lt with ⟨a, ha, b, hb, hab⟩
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, by omega⟩,
      b, Finset.mem_filter.mpr ⟨hb, by omega⟩, hab⟩
  · exact (Finset.card_filter_le _ _).trans (fourSegBasis_card_le I J K L)

/-! #### Divide-and-Conquer Kernel Decision Helpers for Concrete Tile Placements -/

private def allRangeAux (fuel lo count : ℕ) (p : ℕ → Bool) : Bool :=
  match fuel with
  | 0 => decide (count = 0)
  | fuel' + 1 =>
    if count = 0 then true
    else if count = 1 then p lo
    else
      let half := count / 2
      allRangeAux fuel' lo half p && allRangeAux fuel' (lo + half) (count - half) p

private lemma allRangeAux_sound :
    ∀ (fuel lo count : ℕ) (p : ℕ → Bool),
      allRangeAux fuel lo count p = true →
      ∀ x, lo ≤ x → x < lo + count → p x = true
  | 0, lo, count, _, h, x, hlo, hhi => by
      simp only [allRangeAux, decide_eq_true_eq] at h
      omega
  | fuel + 1, lo, count, p, h, x, hlo, hhi => by
      unfold allRangeAux at h
      split_ifs at h with hc0 hc1
      · omega
      · have hxeq : x = lo := by omega
        rwa [hxeq]
      · rw [Bool.and_eq_true] at h
        by_cases hx : x < lo + count / 2
        · exact allRangeAux_sound fuel lo (count / 2) p h.1 x hlo hx
        · exact allRangeAux_sound fuel (lo + count / 2) (count - count / 2) p h.2 x
            (by omega) (by omega)

private def checkPairList (A B : List ℕ) (x : ℕ) : Bool :=
  A.any (fun a => B.any (fun b => a + b == x))

private lemma checkPairList_sound {A B : List ℕ} {SA SB : Finset ℕ} {x : ℕ}
    (hA : ∀ a ∈ A, a ∈ SA) (hB : ∀ b ∈ B, b ∈ SB)
    (h : checkPairList A B x = true) :
    ∃ a ∈ SA, ∃ b ∈ SB, a + b = x := by
  unfold checkPairList at h
  rw [List.any_eq_true] at h
  rcases h with ⟨a, ha, hb⟩
  rw [List.any_eq_true] at hb
  rcases hb with ⟨b, hb_mem, heq⟩
  rw [beq_iff_eq] at heq
  exact ⟨a, hA a ha, b, hB b hb_mem, heq⟩

private def checkSamePairAt (I J K L : List ℕ) (x : ℕ) : Bool :=
  checkPairList I J x ||
  checkPairList I K x ||
  checkPairList I L x ||
  ( decide (1 ≤ x) &&
    ((checkPairList J K (x - 1) && checkPairList J K x) ||
     (checkPairList J L (x - 1) && checkPairList J L x) ||
     (checkPairList K L (x - 1) && checkPairList K L x)) )

private lemma samePairTileCover_of_lists {m : ℕ} {iL jL kL lL : List ℕ} {I J K L : Finset ℕ}
    (hI : ∀ a ∈ iL, a ∈ I) (hJ : ∀ a ∈ jL, a ∈ J)
    (hK : ∀ a ∈ kL, a ∈ K) (hL : ∀ a ∈ lL, a ∈ L)
    (hcheck : allRangeAux 10 0 m (checkSamePairAt iL jL kL lL) = true) :
    SamePairTileCover m I J K L := by
  intro x hx
  have h := allRangeAux_sound 10 0 m (checkSamePairAt iL jL kL lL) hcheck x
    (Nat.zero_le x) (by omega)
  unfold checkSamePairAt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | ⟨hx1, (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩⟩
  · exact Or.inl (checkPairList_sound hI hJ h)
  · exact Or.inr (Or.inl (checkPairList_sound hI hK h))
  · exact Or.inr (Or.inr (Or.inl (checkPairList_sound hI hL h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hx1, checkPairList_sound hJ hK h1, checkPairList_sound hJ hK h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hx1, checkPairList_sound hJ hL h1, checkPairList_sound hJ hL h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hx1, checkPairList_sound hK hL h1, checkPairList_sound hK hL h2⟩))))

/-! #### Verified Placement 1: `(l = 26, m = 195)` Achieving Ratio `15 / 52` -/

def placement26_I : Finset ℕ := {0, 4, 58, 59, 60, 61, 62}
def placement26_J : Finset ℕ := {0, 1, 2, 3}
def placement26_K : Finset ℕ := {116, 120, 124, 128, 132}
def placement26_L : Finset ℕ := {8, 13, 18, 23, 28, 33, 38, 43, 48, 53}

theorem placement26_195_params :
    placement26_I.card = 7 ∧
    placement26_J.card = 4 ∧
    placement26_K.card = 5 ∧
    placement26_L.card = 10 ∧
    placement26_I.card + placement26_J.card + placement26_K.card + placement26_L.card = 26 ∧
    (195 : ℚ) / (26 : ℚ) ^ 2 = 15 / 52 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num

/-- Formal kernel verification (`decide`) that the `(l = 26, m = 195)` placement satisfies
the exact same-pair hypothesis of `fourSegBasis_covers`. -/
theorem placement26_195_samePairCover :
    SamePairTileCover 195 placement26_I placement26_J placement26_K placement26_L := by
  refine samePairTileCover_of_lists
    (iL := [0, 4, 58, 59, 60, 61, 62])
    (jL := [0, 1, 2, 3])
    (kL := [116, 120, 124, 128, 132])
    (lL := [8, 13, 18, 23, 28, 33, 38, 43, 48, 53])
    (by simp [placement26_I])
    (by simp [placement26_J])
    (by simp [placement26_K])
    (by simp [placement26_L])
    (by decide)

theorem placement26_195_isAdd2Basis_trunc {t : ℕ} (ht : 4 ≤ t) (heven : Even t) :
    isAdd2Basis
      ((fourSegBasis t placement26_I placement26_J placement26_K placement26_L).filter
        (· ≤ 195 * (t * (t - 1)) - 1))
      (195 * (t * (t - 1)) - 1) ∧
    ((fourSegBasis t placement26_I placement26_J placement26_K placement26_L).filter
        (· ≤ 195 * (t * (t - 1)) - 1)).card ≤ 26 * t + 7 := by
  have h := fourSegBasis_isAdd2Basis_trunc ht heven (by decide : 1 ≤ 195)
    placement26_I placement26_J placement26_K placement26_L placement26_195_samePairCover
  rcases placement26_195_params with ⟨hI, _, _, _, hsum, _⟩
  refine ⟨h.1, h.2.trans ?_⟩
  rw [hsum, hI]

theorem placement26_195_le_n2Flat {t : ℕ} (ht : 4 ≤ t) (heven : Even t) :
    195 * (t * (t - 1)) - 1 ≤ n2Flat (26 * t + 7) := by
  rcases placement26_195_isAdd2Basis_trunc ht heven with ⟨hbasis, hcard⟩
  exact le_n2Flat hbasis hcard

/-! #### Verified Placement 2: `(l = 42, m = 510)` Achieving Ratio `85 / 294` -/

def placement42_I : Finset ℕ := {0, 5, 112, 117, 122, 127, 132, 137}
def placement42_J : Finset ℕ := {0, 1, 2, 3, 4, 367, 368, 369, 370, 371, 372}
def placement42_K : Finset ℕ :=
  {10, 16, 22, 28, 34, 40, 46, 52, 58, 64, 70, 76, 82, 88, 94, 100, 106}
def placement42_L : Finset ℕ := {224, 225, 226, 227, 228, 229}

theorem placement42_510_params :
    placement42_I.card = 8 ∧
    placement42_J.card = 11 ∧
    placement42_K.card = 17 ∧
    placement42_L.card = 6 ∧
    placement42_I.card + placement42_J.card + placement42_K.card + placement42_L.card = 42 ∧
    (510 : ℚ) / (42 : ℚ) ^ 2 = 85 / 294 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num

/-- Formal kernel verification (`decide`) that Kohonen's `(l = 42, m = 510)` placement
satisfies the exact same-pair hypothesis of `fourSegBasis_covers`. -/
theorem placement42_510_samePairCover :
    SamePairTileCover 510 placement42_I placement42_J placement42_K placement42_L := by
  refine samePairTileCover_of_lists
    (iL := [0, 5, 112, 117, 122, 127, 132, 137])
    (jL := [0, 1, 2, 3, 4, 367, 368, 369, 370, 371, 372])
    (kL := [10, 16, 22, 28, 34, 40, 46, 52, 58, 64, 70, 76, 82, 88, 94, 100, 106])
    (lL := [224, 225, 226, 227, 228, 229])
    (by simp [placement42_I])
    (by simp [placement42_J])
    (by simp [placement42_K])
    (by simp [placement42_L])
    (by decide)

theorem placement42_510_isAdd2Basis_trunc {t : ℕ} (ht : 4 ≤ t) (heven : Even t) :
    isAdd2Basis
      ((fourSegBasis t placement42_I placement42_J placement42_K placement42_L).filter
        (· ≤ 510 * (t * (t - 1)) - 1))
      (510 * (t * (t - 1)) - 1) ∧
    ((fourSegBasis t placement42_I placement42_J placement42_K placement42_L).filter
        (· ≤ 510 * (t * (t - 1)) - 1)).card ≤ 42 * t + 8 := by
  have h := fourSegBasis_isAdd2Basis_trunc ht heven (by decide : 1 ≤ 510)
    placement42_I placement42_J placement42_K placement42_L placement42_510_samePairCover
  rcases placement42_510_params with ⟨hI, _, _, _, hsum, _⟩
  refine ⟨h.1, h.2.trans ?_⟩
  rw [hsum, hI]

theorem placement42_510_le_n2Flat {t : ℕ} (ht : 4 ≤ t) (heven : Even t) :
    510 * (t * (t - 1)) - 1 ≤ n2Flat (42 * t + 8) := by
  rcases placement42_510_isAdd2Basis_trunc ht heven with ⟨hbasis, hcard⟩
  exact le_n2Flat hbasis hcard

end SamePairTiling

/-! ### Section 2: Counterexample Disproving the Relaxed Union Quantifier (`t = 4, m = 4`) -/

section RelaxedUnionCounterexample

/-- Pairwise sumset `S + T = {a + b : a ∈ S, b ∈ T}` of finite sets of natural numbers. -/
def sumset (S T : Finset ℕ) : Finset ℕ :=
  (S ×ˢ T).image (fun p => p.1 + p.2)

lemma mem_sumset {S T : Finset ℕ} {n : ℕ} :
    n ∈ sumset S T ↔ ∃ a ∈ S, ∃ b ∈ T, a + b = n := by
  unfold sumset
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- **Relaxed Union Counterexample — Premise (`t = 4, m = 4`):**
Attribution: Adapted from the independent referee formal verification (`TileCheck.lean`).
For `I = J = {0}`, `K = {1}`, `L = {2}` and `m = 4`, every `x < 4` either lies in
`direct = (I + J) ∪ (I + K) ∪ (I + L)` or satisfies `1 ≤ x` with both `x - 1` and `x` in the
combined cross-pair union `(J + K) ∪ (J + L) ∪ (K + L)` (specifically, at `x = 3`,
`2 ∈ J + L` while `3 ∈ K + L`). -/
theorem union_premise_holds_t4_m4 :
    let I : Finset ℕ := {0}
    let J : Finset ℕ := {0}
    let K : Finset ℕ := {1}
    let L : Finset ℕ := {2}
    let direct := sumset I J ∪ sumset I K ∪ sumset I L
    let cross := sumset J K ∪ sumset J L ∪ sumset K L
    ∀ x < 4, x ∈ direct ∨ (1 ≤ x ∧ x - 1 ∈ cross ∧ x ∈ cross) := by
  decide +kernel

/-- The same `(I, J, K, L) = ({0}, {0}, {1}, {2})` placement violates the exact same-pair
hypothesis `SamePairTileCover` on `m = 4` (since block `x = 3` is not in `direct` and no
single pair among `J + K = {1}`, `J + L = {2}`, `K + L = {3}` contains `{2, 3}`). -/
theorem same_pair_premise_fails_t4_m4 :
    ¬ SamePairTileCover 4 ({0} : Finset ℕ) {0} {1} {2} := by
  decide +kernel

/-- **Relaxed Union Counterexample — Conclusion Fails (`t = 4, m = 4`):**
Attribution: Adapted from the independent referee formal verification (`TileCheck.lean`).
With `t = 4`, `m = 4`, and `4 * (4 * (4 - 1)) = 48`, the self-sumset of
`fourSegBasis 4 {0} {0} {1} {2}` misses `{40, 43}` inside `[0, 48)`. -/
theorem union_conclusion_fails_misses_40_43 :
    Finset.range 48 \ sumset (fourSegBasis 4 {0} {0} {1} {2}) (fourSegBasis 4 {0} {0} {1} {2}) =
      ({40, 43} : Finset ℕ) := by
  decide +kernel

theorem union_counterexample_misses_40_and_43 :
    (¬ ∃ a ∈ fourSegBasis 4 {0} {0} {1} {2}, ∃ b ∈ fourSegBasis 4 {0} {0} {1} {2}, a + b = 40) ∧
    (¬ ∃ a ∈ fourSegBasis 4 {0} {0} {1} {2}, ∃ b ∈ fourSegBasis 4 {0} {0} {1} {2}, a + b = 43) := by
  have h40 : 40 ∈ Finset.range 48 \
      sumset (fourSegBasis 4 {0} {0} {1} {2}) (fourSegBasis 4 {0} {0} {1} {2}) := by
    rw [union_conclusion_fails_misses_40_43]
    decide
  have h43 : 43 ∈ Finset.range 48 \
      sumset (fourSegBasis 4 {0} {0} {1} {2}) (fourSegBasis 4 {0} {0} {1} {2}) := by
    rw [union_conclusion_fails_misses_40_43]
    decide
  rw [Finset.mem_sdiff, mem_sumset] at h40 h43
  exact ⟨h40.2, h43.2⟩

end RelaxedUnionCounterexample

/-! ### Section 3: Formal Mixed-Pair 4-Segment Covering Theorem -/

section MixedPairTiling

/-- **Local Mixed-Pair Segment Covering Theorem (`mixed_tile_local`):**
Attribution: Proof adapted from the independent referee formal verification (`MixedTile.lean`).
For even `t ≥ 4` and any local offset `r < t * (t - 1)`, either `r ∈ segH0 t + segS1 t`,
`r ∈ segH0 t + segSm1 t`, or `t * (t - 1) + r ∈ segS1 t + segSm1 t`. -/
theorem mixed_tile_local {t r : ℕ} (ht : 4 ≤ t) (heven : Even t) (hr : r < t * (t - 1)) :
    (∃ a ∈ segH0 t, ∃ b ∈ segS1 t, a + b = r) ∨
    (∃ a ∈ segH0 t, ∃ b ∈ segSm1 t, a + b = r) ∨
    (∃ a ∈ segS1 t, ∃ b ∈ segSm1 t, a + b = t * (t - 1) + r) := by
  let u := r / t
  let v := r % t
  have hp : 0 < t := by omega
  have hu : u < t - 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm]; exact hr)
  have hv : v < t := Nat.mod_lt r hp
  have hr' : r = u * t + v := by
    rw [Nat.mul_comm u, Nat.add_comm]
    exact (Nat.mod_add_div r t).symm
  simp only [segH0, segS1, segSm1, Finset.mem_image, Finset.mem_range, exists_exists_and_eq_and]
  by_cases h : v ≤ u
  · left
    refine ⟨u - v, by omega, v, hv, ?_⟩
    rw [hr', Nat.sub_mul]
    have hm := Nat.mul_le_mul_right t h
    rw [Nat.mul_add, Nat.mul_one]
    omega
  by_cases h' : t ≤ u + v + 1
  · right; left
    let i := u + v + 1 - t
    let j := t - v
    refine ⟨i, by unfold i; omega, j, by unfold j; omega, ?_⟩
    have hs : i + j = u + 1 := by unfold i j; omega
    have hvj : v + j = t := by unfold j; omega
    have ht' : (t - 1).succ = t := by omega
    apply Nat.add_right_cancel (m := j)
    calc
      i * t + j * (t - 1) + j = (i + j) * t := by
        rw [Nat.add_mul, Nat.add_assoc, ← Nat.mul_succ, ht']
      _ = r + j := by rw [hs, Nat.add_mul, Nat.one_mul, hr', Nat.add_assoc, hvj]
  right; right
  obtain ⟨z, hz⟩ := heven
  have hm : (t - 1).succ = t := by omega
  suffices hh : ∃ a < t, ∃ b < t,
      (a + b = t - 1 + u ∧ a = b + v) ∨ (a + b = t + u ∧ a + t = b + v) by
    obtain ⟨a, ha, b, hb, hs⟩ := hh
    refine ⟨a, ha, b, hb, ?_⟩
    have hlin : a * (t + 1) + b * (t - 1) + b = (a + b) * t + a := by
      have eq : b * (t - 1) + b = b * t := by rw [← Nat.mul_succ, hm]
      rw [Nat.add_assoc, eq]
      ring
    have htm : (t - 1) * t + t = t * t := by rw [← Nat.succ_mul, hm]
    rw [hr', Nat.mul_comm t (t - 1)]
    rcases hs with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hs, Nat.add_mul] at hlin
      omega
    · rw [hs, Nat.add_mul] at hlin
      omega
  by_cases hpv : (u + v) % 2 = 0
  · let a := (u + v) / 2
    have ha : a + a = u + v := by unfold a; omega
    have hex : v ≤ a + t := hv.le.trans (Nat.le_add_left t a)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hex
    exact ⟨a, by omega, b, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · let a := (t - 1 + u + v) / 2
    have ha : a + a = t - 1 + u + v := by unfold a; omega
    have hvu : v ≤ t - 1 + u := Nat.le_trans (Nat.le_sub_one_of_lt hv) (Nat.le_add_right _ _)
    have hex : v ≤ a := by linarith only [hvu, ha]
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hex
    exact ⟨a, by omega, b, by omega, Or.inl ⟨by omega, by omega⟩⟩

/-! #### Pointwise Local Segment-Pair Covering Helpers -/

private lemma local_V_H0_cover {t r : ℕ} (ht : 2 ≤ t) (hr : r < t * (t - 1)) :
    ∃ v ∈ segV t, ∃ h ∈ segH0 t, v + h = r := by
  have ht0 : 0 < t := by omega
  have hq : r / t < t := by
    rw [Nat.div_lt_iff_lt_mul ht0]
    have : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
    omega
  refine ⟨r % t, Finset.mem_range.mpr (by have := Nat.mod_lt r ht0; omega),
    (r / t) * t, Finset.mem_image.mpr ⟨r / t, Finset.mem_range.mpr hq, rfl⟩, ?_⟩
  have hdm := Nat.div_add_mod r t
  rw [mul_comm] at hdm
  omega

private lemma local_V_S1_cover {t r : ℕ} (ht : 2 ≤ t) (hr : r < t * (t - 1)) :
    ∃ v ∈ segV t, ∃ s ∈ segS1 t, v + s = r := by
  have ht1 : 0 < t + 1 := by omega
  have hq : r / (t + 1) < t := by
    rw [Nat.div_lt_iff_lt_mul ht1]
    have : t * (t - 1) ≤ t * (t + 1) := Nat.mul_le_mul_left t (by omega)
    omega
  refine ⟨r % (t + 1), Finset.mem_range.mpr (by have := Nat.mod_lt r ht1; omega),
    (r / (t + 1)) * (t + 1), Finset.mem_image.mpr ⟨r / (t + 1), Finset.mem_range.mpr hq, rfl⟩, ?_⟩
  have hdm := Nat.div_add_mod r (t + 1)
  rw [mul_comm] at hdm
  omega

private lemma local_V_Sm1_cover {t r : ℕ} (ht : 2 ≤ t) (hr : r < t * (t - 1)) :
    ∃ v ∈ segV t, ∃ s ∈ segSm1 t, v + s = r := by
  have htm1 : 0 < t - 1 := by omega
  have hq : r / (t - 1) < t := (Nat.div_lt_iff_lt_mul htm1).mpr hr
  refine ⟨r % (t - 1), Finset.mem_range.mpr (by have := Nat.mod_lt r htm1; omega),
    (r / (t - 1)) * (t - 1), Finset.mem_image.mpr ⟨r / (t - 1), Finset.mem_range.mpr hq, rfl⟩, ?_⟩
  have hdm := Nat.div_add_mod r (t - 1)
  rw [mul_comm] at hdm
  omega

private lemma local_H0_S1_cover_pair {t r : ℕ} (ht : 2 ≤ t) (hr : r < t * (t - 1)) :
    (∃ h ∈ segH0 t, ∃ s ∈ segS1 t, h + s = r) ∨
    (∃ h ∈ segH0 t, ∃ s ∈ segS1 t, h + s = t * (t - 1) + r) := by
  have ht0 : 0 < t := by omega
  have hu : r / t < t - 1 := (Nat.div_lt_iff_lt_mul ht0).mpr (by rw [mul_comm]; exact hr)
  have hv : r % t < t := Nat.mod_lt r ht0
  have hr' : r = (r / t) * t + r % t := by
    have := Nat.div_add_mod r t
    rw [mul_comm] at this
    omega
  simp only [segH0, segS1, Finset.mem_image, Finset.mem_range, exists_exists_and_eq_and]
  by_cases hle : r % t ≤ r / t
  · left
    refine ⟨r / t - r % t, by omega, r % t, hv, ?_⟩
    have hm := Nat.mul_le_mul_right t hle
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one]
    omega
  · right
    have hq0 : 0 ≤ r / t := Nat.zero_le _
    refine ⟨t - 1 + r / t - r % t, by omega, r % t, hv, ?_⟩
    have hvu : r % t ≤ t - 1 + r / t := by omega
    have hm := Nat.mul_le_mul_right t hvu
    rw [Nat.add_mul, mul_comm (t - 1) t] at hm
    rw [Nat.sub_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one, mul_comm (t - 1) t]
    omega

private lemma local_H0_Sm1_cover_pair {t r : ℕ} (ht : 2 ≤ t) (hr : r < t * (t - 1)) :
    (∃ h ∈ segH0 t, ∃ s ∈ segSm1 t, h + s = r) ∨
    (∃ h ∈ segH0 t, ∃ s ∈ segSm1 t, h + s = t * (t - 1) + r) := by
  have ht0 : 0 < t := by omega
  let u := r / t
  let v := r % t
  have hu : u < t - 1 := (Nat.div_lt_iff_lt_mul ht0).mpr (by rw [mul_comm]; exact hr)
  have hv : v < t := Nat.mod_lt r ht0
  have hr' : r = u * t + v := by
    have := Nat.div_add_mod r t
    dsimp [u, v]
    rw [mul_comm] at this
    omega
  simp only [segH0, segSm1, Finset.mem_image, Finset.mem_range, exists_exists_and_eq_and]
  by_cases hv0 : v = 0
  · left
    refine ⟨u, by omega, 0, ht0, ?_⟩
    rw [hr', hv0]
    omega
  · let j := t - v
    have hj_lt : j < t := by dsimp [j]; omega
    have hvj : v + j = t := by dsimp [j]; omega
    have ht' : (t - 1).succ = t := by omega
    by_cases h' : t ≤ u + v + 1
    · left
      let i := u + v + 1 - t
      refine ⟨i, by dsimp [i]; omega, j, hj_lt, ?_⟩
      have hs : i + j = u + 1 := by dsimp [i, j]; omega
      apply Nat.add_right_cancel (m := j)
      calc
        i * t + j * (t - 1) + j = (i + j) * t := by
          rw [Nat.add_mul, Nat.add_assoc, ← Nat.mul_succ, ht']
        _ = r + j := by rw [hs, Nat.add_mul, Nat.one_mul, hr', Nat.add_assoc, hvj]
    · right
      let i := u + v
      refine ⟨i, by dsimp [i]; omega, j, hj_lt, ?_⟩
      have hs : i + j = t + u := by dsimp [i, j]; omega
      apply Nat.add_right_cancel (m := j)
      calc
        i * t + j * (t - 1) + j = (i + j) * t := by
          have hj_mul : j * (t - 1) + j = j * t := by rw [← Nat.mul_succ, ht']
          rw [Nat.add_assoc, hj_mul, ← Nat.add_mul]
        _ = (t + u) * t := by rw [hs]
        _ = t * (t - 1) + t + u * t := by
          have htt : t * t = t * (t - 1) + t := by
            nth_rw 2 [← ht']
            rw [Nat.mul_succ]
          rw [Nat.add_mul, htt]
        _ = t * (t - 1) + r + j := by rw [hr', ← hvj]; ring

private lemma local_S1_Sm1_cover_pair {t r : ℕ} (ht : 4 ≤ t) (heven : Even t)
    (hr : r < t * (t - 1)) :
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

/-- Extended tile-covering predicate combining direct `I`-pair coverage, same-pair consecutive
block coverage, and the three-way mixed conjunction `1 ≤ x ∧ x - 1 ∈ K + L ∧ x ∈ J + K ∧ x ∈ J + L`. -/
abbrev ExtendedTileCover (m : ℕ) (I J K L : Finset ℕ) : Prop :=
  ∀ x < m,
    (∃ a ∈ I, ∃ b ∈ J, a + b = x) ∨
    (∃ a ∈ I, ∃ b ∈ K, a + b = x) ∨
    (∃ a ∈ I, ∃ b ∈ L, a + b = x) ∨
    (1 ≤ x ∧ (∃ a ∈ J, ∃ b ∈ K, a + b = x - 1) ∧ (∃ a ∈ J, ∃ b ∈ K, a + b = x)) ∨
    (1 ≤ x ∧ (∃ a ∈ J, ∃ b ∈ L, a + b = x - 1) ∧ (∃ a ∈ J, ∃ b ∈ L, a + b = x)) ∨
    (1 ≤ x ∧ (∃ a ∈ K, ∃ b ∈ L, a + b = x - 1) ∧ (∃ a ∈ K, ∃ b ∈ L, a + b = x)) ∨
    (1 ≤ x ∧ (∃ a ∈ K, ∃ b ∈ L, a + b = x - 1) ∧
      (∃ a ∈ J, ∃ b ∈ K, a + b = x) ∧ (∃ a ∈ J, ∃ b ∈ L, a + b = x))

/-- **Extended 4-Segment Covering Theorem (`fourSegBasis_covers_extended`):**
For even `t ≥ 4` and `U = t * (t - 1)`, if every block index `x < m` satisfies direct coverage,
same-pair coverage, or the three-way mixed conjunction
`1 ≤ x ∧ x - 1 ∈ K + L ∧ x ∈ J + K ∧ x ∈ J + L`, then `fourSegBasis t I J K L` covers
`[0, m * (t * (t - 1)))`. -/
theorem fourSegBasis_covers_extended {t m : ℕ} (ht : 4 ≤ t) (heven : Even t)
    (I J K L : Finset ℕ) (hcov : ExtendedTileCover m I J K L) :
    ∀ n < m * (t * (t - 1)),
      ∃ a ∈ fourSegBasis t I J K L, ∃ b ∈ fourSegBasis t I J K L, a + b = n := by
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
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (mem_shiftSet_of_mem hv hxi)))
  have memH0 : ∀ {h xj}, h ∈ segH0 t → xj ∈ J → h + U * xj ∈ fourSegBasis t I J K L := by
    intro h xj hh hxj
    unfold fourSegBasis
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (mem_shiftSet_of_mem hh hxj)))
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
    ⟨hx1, ⟨xk1, hxk1, xl1, hxl1, hkl1⟩, ⟨xk2, hxk2, xl2, hxl2, hkl2⟩⟩ |
    ⟨hx1, ⟨xk1, hxk1, xl1, hxl1, hkl1⟩, ⟨xj2, hxj2, xk2, hxk2, hjk2⟩,
      ⟨xj3, hxj3, xl3, hxl3, hjl3⟩⟩
  · rcases local_V_H0_cover (by omega) hr with ⟨v, hv, h, hh, hvh⟩
    refine ⟨v + U * xi, memV hv hxi, h + U * xj, memH0 hh hxj, ?_⟩
    rw [hnx]; linear_combination hvh + U * hxij
  · rcases local_V_S1_cover (by omega) hr with ⟨v, hv, s, hs, hvs⟩
    refine ⟨v + U * xi, memV hv hxi, s + U * xk, memS1 hs hxk, ?_⟩
    rw [hnx]; linear_combination hvs + U * hxik
  · rcases local_V_Sm1_cover (by omega) hr with ⟨v, hv, s, hs, hvs⟩
    refine ⟨v + U * xi, memV hv hxi, s + U * xl, memSm1 hs hxl, ?_⟩
    rw [hnx]; linear_combination hvs + U * hxil
  · rcases local_H0_S1_cover_pair (by omega) hr with ⟨h, hh, s, hs, hhs⟩ | ⟨h, hh, s, hs, hhs⟩
    · refine ⟨h + U * xj2, memH0 hh hxj2, s + U * xk2, memS1 hs hxk2, ?_⟩
      rw [hnx]; linear_combination hhs + U * hjk2
    · refine ⟨h + U * xj1, memH0 hh hxj1, s + U * xk1, memS1 hs hxk1, ?_⟩
      have hx_sub : (x - 1) + 1 = x := Nat.sub_add_cancel hx1
      rw [hnx]; linear_combination hhs + U * hjk1 + U * hx_sub
  · rcases local_H0_Sm1_cover_pair (by omega) hr with ⟨h, hh, s, hs, hhs⟩ | ⟨h, hh, s, hs, hhs⟩
    · refine ⟨h + U * xj2, memH0 hh hxj2, s + U * xl2, memSm1 hs hxl2, ?_⟩
      rw [hnx]; linear_combination hhs + U * hjl2
    · refine ⟨h + U * xj1, memH0 hh hxj1, s + U * xl1, memSm1 hs hxl1, ?_⟩
      have hx_sub : (x - 1) + 1 = x := Nat.sub_add_cancel hx1
      rw [hnx]; linear_combination hhs + U * hjl1 + U * hx_sub
  · rcases local_S1_Sm1_cover_pair ht heven hr with ⟨s1, hs1, s2, hs2, hss⟩ | ⟨s1, hs1, s2, hs2, hss⟩
    · refine ⟨s1 + U * xk2, memS1 hs1 hxk2, s2 + U * xl2, memSm1 hs2 hxl2, ?_⟩
      rw [hnx]; linear_combination hss + U * hkl2
    · refine ⟨s1 + U * xk1, memS1 hs1 hxk1, s2 + U * xl1, memSm1 hs2 hxl1, ?_⟩
      have hx_sub : (x - 1) + 1 = x := Nat.sub_add_cancel hx1
      rw [hnx]; linear_combination hss + U * hkl1 + U * hx_sub
  · rcases mixed_tile_local ht heven hr with
      ⟨h, hh, s, hs, hhs⟩ | ⟨h, hh, s, hs, hhs⟩ | ⟨s1, hs1, s2, hs2, hss⟩
    · refine ⟨h + U * xj2, memH0 hh hxj2, s + U * xk2, memS1 hs hxk2, ?_⟩
      rw [hnx]; linear_combination hhs + U * hjk2
    · refine ⟨h + U * xj3, memH0 hh hxj3, s + U * xl3, memSm1 hs hxl3, ?_⟩
      rw [hnx]; linear_combination hhs + U * hjl3
    · refine ⟨s1 + U * xk1, memS1 hs1 hxk1, s2 + U * xl1, memSm1 hs2 hxl1, ?_⟩
      have hx_sub : (x - 1) + 1 = x := Nat.sub_add_cancel hx1
      rw [hnx]; linear_combination hss + U * hkl1 + U * hx_sub

theorem fourSegBasis_extended_isAdd2Basis_trunc {t m : ℕ} (ht : 4 ≤ t) (heven : Even t)
    (hm : 1 ≤ m) (I J K L : Finset ℕ) (hcov : ExtendedTileCover m I J K L) :
    isAdd2Basis ((fourSegBasis t I J K L).filter (· ≤ m * (t * (t - 1)) - 1))
      (m * (t * (t - 1)) - 1) ∧
    ((fourSegBasis t I J K L).filter (· ≤ m * (t * (t - 1)) - 1)).card ≤
      (I.card + J.card + K.card + L.card) * t + I.card := by
  have hU_pos : 1 ≤ t * (t - 1) := by
    have : 4 * 3 ≤ t * (t - 1) := Nat.mul_le_mul ht (by omega)
    omega
  have hmU_pos : 1 ≤ m * (t * (t - 1)) := Nat.mul_le_mul hm hU_pos
  refine ⟨⟨?_, ?_⟩, (Finset.card_filter_le _ _).trans (fourSegBasis_card_le I J K L)⟩
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_range.mpr (by omega)
  · intro n hn
    have hn_lt : n < m * (t * (t - 1)) := by omega
    rcases fourSegBasis_covers_extended ht heven I J K L hcov n hn_lt with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, by omega⟩,
      b, Finset.mem_filter.mpr ⟨hb, by omega⟩, hab⟩

/-- **Strict Separation Witness (`m = 4`):** `I = {0}`, `J = {0, 2}`, `K = {1}`, `L = {1}`
fails `SamePairTileCover` (at `x = 3`, where `J + K = J + L = {1, 3}` and `K + L = {2}`)
yet satisfies `ExtendedTileCover` via the mixed rule at `x = 3`, hence covers
`[0, 4 * (t * (t - 1)))` for all even `t ≥ 4`. -/
theorem mixed_tile_strict_separation_witness :
    ¬ SamePairTileCover 4 ({0} : Finset ℕ) {0, 2} {1} {1} ∧
    ExtendedTileCover 4 ({0} : Finset ℕ) {0, 2} {1} {1} := by
  constructor <;> decide +kernel

end MixedPairTiling

/-! ### Section 4: Global Optimality of `s = 5` in Kohonen's Parametric Family -/

section KohonenOptimality

/-- Total segment-count parameter `l(s, v) = 4s + v + 5` in Kohonen's 4-segment family. -/
def kohonenL (s v : ℕ) : ℕ := 4 * s + v + 5

/-- Covered tile-span parameter `m(s, v) = 4v(s + 1) + 2s^2 + 10s + 2` in Kohonen's family. -/
def kohonenM (s v : ℕ) : ℕ := 4 * v * (s + 1) + 2 * s ^ 2 + 10 * s + 2

lemma kohonenL_pos (s v : ℕ) : 0 < kohonenL s v := by
  unfold kohonenL
  omega

/-- **Kohonen Envelope Bound:** For all `s, v ∈ ℕ`,
`(7s^2 + 13s + 9) * kohonenM s v ≤ 2(s + 1)^2 * (kohonenL s v)^2`, witnessed by the exact
sum-of-squares deficit `2 * ((s + 1)v - (3s^2 + 4s + 4))^2`. -/
theorem kohonen_envelope_bound (s v : ℕ) :
    (7 * s ^ 2 + 13 * s + 9) * kohonenM s v ≤ 2 * (s + 1) ^ 2 * (kohonenL s v) ^ 2 := by
  unfold kohonenL kohonenM
  zify
  have hsos :
      2 * ((s : ℤ) + 1) ^ 2 * (4 * (s : ℤ) + (v : ℤ) + 5) ^ 2 -
        (7 * (s : ℤ) ^ 2 + 13 * (s : ℤ) + 9) *
          (4 * (v : ℤ) * ((s : ℤ) + 1) + 2 * (s : ℤ) ^ 2 + 10 * (s : ℤ) + 2) =
      2 * (((s : ℤ) + 1) * (v : ℤ) - (3 * (s : ℤ) ^ 2 + 4 * (s : ℤ) + 4)) ^ 2 := by
    ring
  nlinarith [sq_nonneg (((s : ℤ) + 1) * (v : ℤ) - (3 * (s : ℤ) ^ 2 + 4 * (s : ℤ) + 4))]

theorem kohonen_envelope_bound_rat (s v : ℕ) :
    (kohonenM s v : ℚ) / (kohonenL s v : ℚ) ^ 2 ≤
      (2 * ((s : ℚ) + 1) ^ 2) / (7 * (s : ℚ) ^ 2 + 13 * (s : ℚ) + 9) := by
  have hL : (0 : ℚ) < (kohonenL s v : ℚ) ^ 2 := by
    have : (0 : ℚ) < (kohonenL s v : ℚ) := by exact_mod_cast kohonenL_pos s v
    positivity
  have hD : (0 : ℚ) < 7 * (s : ℚ) ^ 2 + 13 * (s : ℚ) + 9 := by positivity
  rw [div_le_div_iff₀ hL hD]
  have hnat := kohonen_envelope_bound s v
  have hrat :
      (7 * (s : ℚ) ^ 2 + 13 * (s : ℚ) + 9) * (kohonenM s v : ℚ) ≤
        2 * ((s : ℚ) + 1) ^ 2 * (kohonenL s v : ℚ) ^ 2 := by
    exact_mod_cast hnat
  linarith

/-- **Continuous Envelope Maximum at `s = 5`:** For all `s ∈ ℕ`,
`83 * (2(s + 1)^2) ≤ 24 * (7s^2 + 13s + 9)`, witnessed by `2 * (s - 5)^2 ≥ 0`. -/
theorem kohonen_envelope_max_s5 (s : ℕ) :
    83 * (2 * (s + 1) ^ 2) ≤ 24 * (7 * s ^ 2 + 13 * s + 9) := by
  zify
  have hsos :
      24 * (7 * (s : ℤ) ^ 2 + 13 * (s : ℤ) + 9) - 83 * (2 * ((s : ℤ) + 1) ^ 2) =
      2 * ((s : ℤ) - 5) ^ 2 := by
    ring
  nlinarith [sq_nonneg ((s : ℤ) - 5)]

/-- **Unique Attainment of Envelope Maximum at `s = 5`:**
`83 * (2(s + 1)^2) = 24 * (7s^2 + 13s + 9)` holds if and only if `s = 5`. -/
theorem kohonen_envelope_eq_iff_s5 (s : ℕ) :
    83 * (2 * (s + 1) ^ 2) = 24 * (7 * s ^ 2 + 13 * s + 9) ↔ s = 5 := by
  constructor
  · intro h
    have hz :
        24 * (7 * (s : ℤ) ^ 2 + 13 * (s : ℤ) + 9) - 83 * (2 * ((s : ℤ) + 1) ^ 2) = 0 := by
      have hc : (83 * (2 * ((s : ℤ) + 1) ^ 2)) = 24 * (7 * (s : ℤ) ^ 2 + 13 * (s : ℤ) + 9) := by
        exact_mod_cast h
      linarith
    have hsos :
        24 * (7 * (s : ℤ) ^ 2 + 13 * (s : ℤ) + 9) - 83 * (2 * ((s : ℤ) + 1) ^ 2) =
        2 * ((s : ℤ) - 5) ^ 2 := by
      ring
    rw [hsos] at hz
    have hsub : (s : ℤ) - 5 = 0 := by nlinarith
    omega
  · rintro rfl
    norm_num

theorem kohonen_envelope_max_s5_rat (s : ℕ) :
    (2 * ((s : ℚ) + 1) ^ 2) / (7 * (s : ℚ) ^ 2 + 13 * (s : ℚ) + 9) ≤ 24 / 83 ∧
    ((2 * ((s : ℚ) + 1) ^ 2) / (7 * (s : ℚ) ^ 2 + 13 * (s : ℚ) + 9) = 24 / 83 ↔ s = 5) := by
  have hD : (0 : ℚ) < 7 * (s : ℚ) ^ 2 + 13 * (s : ℚ) + 9 := by positivity
  constructor
  · rw [div_le_div_iff₀ hD (by norm_num : (0 : ℚ) < 83)]
    have hrat :
        83 * (2 * ((s : ℚ) + 1) ^ 2) ≤ 24 * (7 * (s : ℚ) ^ 2 + 13 * (s : ℚ) + 9) := by
      exact_mod_cast kohonen_envelope_max_s5 s
    linarith
  · rw [div_eq_div_iff hD.ne' (by norm_num : (83 : ℚ) ≠ 0)]
    constructor
    · intro h
      have hnat : 83 * (2 * (s + 1) ^ 2) = 24 * (7 * s ^ 2 + 13 * s + 9) := by
        have h' : (83 : ℚ) * (2 * ((s : ℚ) + 1) ^ 2) =
            24 * (7 * (s : ℚ) ^ 2 + 13 * (s : ℚ) + 9) := by linarith
        exact_mod_cast h'
      exact (kohonen_envelope_eq_iff_s5 s).mp hnat
    · rintro rfl
      norm_num

/-- **Discrete Global Maximum Across All `(s, v) ∈ ℕ × ℕ`:**
For every `(s, v) ∈ ℕ × ℕ`, `294 * kohonenM s v ≤ 85 * (kohonenL s v) ^ 2`. -/
theorem kohonen_discrete_global_max (s v : ℕ) :
    294 * kohonenM s v ≤ 85 * (kohonenL s v) ^ 2 := by
  by_cases hs5 : s = 5
  · subst hs5
    unfold kohonenL kohonenM
    zify
    have hfac :
        85 * (4 * (5 : ℤ) + (v : ℤ) + 5) ^ 2 -
          294 * (4 * (v : ℤ) * ((5 : ℤ) + 1) + 2 * (5 : ℤ) ^ 2 + 10 * (5 : ℤ) + 2) =
        ((v : ℤ) - 17) * (85 * (v : ℤ) - 1361) := by
      ring
    rcases le_or_gt v 16 with hv16 | hv17
    · have hvZ : (v : ℤ) ≤ 16 := by exact_mod_cast hv16
      nlinarith
    · have hvZ : (17 : ℤ) ≤ (v : ℤ) := by omega
      nlinarith
  · have hgap : 294 * (2 * (s + 1) ^ 2) < 85 * (7 * s ^ 2 + 13 * s + 9) := by
      zify
      rcases lt_or_gt_of_ne hs5 with hslt | hsgt
      · have hs4 : (s : ℤ) ≤ 4 := by omega
        have hid :
            85 * (7 * (s : ℤ) ^ 2 + 13 * (s : ℤ) + 9) - 294 * (2 * ((s : ℤ) + 1) ^ 2) =
            (4 - (s : ℤ)) * (43 - 7 * (s : ℤ)) + 5 := by
          ring
        nlinarith
      · have hs6 : (6 : ℤ) ≤ (s : ℤ) := by omega
        have hid :
            85 * (7 * (s : ℤ) ^ 2 + 13 * (s : ℤ) + 9) - 294 * (2 * ((s : ℤ) + 1) ^ 2) =
            ((s : ℤ) - 6) * (7 * (s : ℤ) - 29) + 3 := by
          ring
        nlinarith
    have henv := kohonen_envelope_bound s v
    have hD_pos : 0 < 7 * s ^ 2 + 13 * s + 9 := by positivity
    have hmul :
        (7 * s ^ 2 + 13 * s + 9) * (294 * kohonenM s v) ≤
          (7 * s ^ 2 + 13 * s + 9) * (85 * (kohonenL s v) ^ 2) := by
      calc
        (7 * s ^ 2 + 13 * s + 9) * (294 * kohonenM s v)
            = 294 * ((7 * s ^ 2 + 13 * s + 9) * kohonenM s v) := by ring
        _ ≤ 294 * (2 * (s + 1) ^ 2 * (kohonenL s v) ^ 2) := Nat.mul_le_mul_left 294 henv
        _ = (294 * (2 * (s + 1) ^ 2)) * (kohonenL s v) ^ 2 := by ring
        _ ≤ (85 * (7 * s ^ 2 + 13 * s + 9)) * (kohonenL s v) ^ 2 :=
              Nat.mul_le_mul_right _ hgap.le
        _ = (7 * s ^ 2 + 13 * s + 9) * (85 * (kohonenL s v) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hD_pos

/-- **Unique Attainment of the Discrete Global Maximum at `(s, v) = (5, 17)`:**
`294 * kohonenM s v = 85 * (kohonenL s v) ^ 2` holds if and only if `s = 5 ∧ v = 17`,
where `kohonenL 5 17 = 42` and `kohonenM 5 17 = 510`. -/
theorem kohonen_discrete_eq_iff_s5_v17 (s v : ℕ) :
    294 * kohonenM s v = 85 * (kohonenL s v) ^ 2 ↔ s = 5 ∧ v = 17 := by
  constructor
  · intro heq
    by_cases hs5 : s = 5
    · refine ⟨hs5, ?_⟩
      subst hs5
      unfold kohonenL kohonenM at heq
      have hz :
          85 * (4 * (5 : ℤ) + (v : ℤ) + 5) ^ 2 -
            294 * (4 * (v : ℤ) * ((5 : ℤ) + 1) + 2 * (5 : ℤ) ^ 2 + 10 * (5 : ℤ) + 2) = 0 := by
        have hc :
            294 * (4 * (v : ℤ) * ((5 : ℤ) + 1) + 2 * (5 : ℤ) ^ 2 + 10 * (5 : ℤ) + 2) =
              85 * (4 * (5 : ℤ) + (v : ℤ) + 5) ^ 2 := by
          exact_mod_cast heq
        linarith
      have hfac :
          85 * (4 * (5 : ℤ) + (v : ℤ) + 5) ^ 2 -
            294 * (4 * (v : ℤ) * ((5 : ℤ) + 1) + 2 * (5 : ℤ) ^ 2 + 10 * (5 : ℤ) + 2) =
          ((v : ℤ) - 17) * (85 * (v : ℤ) - 1361) := by
        ring
      rw [hfac] at hz
      rcases mul_eq_zero.mp hz with hv17 | hvbad
      · omega
      · omega
    · exfalso
      have hgap : 294 * (2 * (s + 1) ^ 2) < 85 * (7 * s ^ 2 + 13 * s + 9) := by
        zify
        rcases lt_or_gt_of_ne hs5 with hslt | hsgt
        · have hs4 : (s : ℤ) ≤ 4 := by omega
          have hid :
              85 * (7 * (s : ℤ) ^ 2 + 13 * (s : ℤ) + 9) - 294 * (2 * ((s : ℤ) + 1) ^ 2) =
              (4 - (s : ℤ)) * (43 - 7 * (s : ℤ)) + 5 := by
            ring
          nlinarith
        · have hs6 : (6 : ℤ) ≤ (s : ℤ) := by omega
          have hid :
              85 * (7 * (s : ℤ) ^ 2 + 13 * (s : ℤ) + 9) - 294 * (2 * ((s : ℤ) + 1) ^ 2) =
              ((s : ℤ) - 6) * (7 * (s : ℤ) - 29) + 3 := by
            ring
          nlinarith
      have henv := kohonen_envelope_bound s v
      have hL_pos : 0 < (kohonenL s v) ^ 2 := Nat.pow_pos (kohonenL_pos s v)
      have hstrict :
          (7 * s ^ 2 + 13 * s + 9) * (294 * kohonenM s v) <
            (7 * s ^ 2 + 13 * s + 9) * (85 * (kohonenL s v) ^ 2) := by
        calc
          (7 * s ^ 2 + 13 * s + 9) * (294 * kohonenM s v)
              = 294 * ((7 * s ^ 2 + 13 * s + 9) * kohonenM s v) := by ring
          _ ≤ 294 * (2 * (s + 1) ^ 2 * (kohonenL s v) ^ 2) := Nat.mul_le_mul_left 294 henv
          _ = (294 * (2 * (s + 1) ^ 2)) * (kohonenL s v) ^ 2 := by ring
          _ < (85 * (7 * s ^ 2 + 13 * s + 9)) * (kohonenL s v) ^ 2 :=
                Nat.mul_lt_mul_of_pos_right hgap hL_pos
          _ = (7 * s ^ 2 + 13 * s + 9) * (85 * (kohonenL s v) ^ 2) := by ring
      rw [heq] at hstrict
      exact Nat.lt_irrefl _ hstrict
  · rintro ⟨rfl, rfl⟩
    rfl

theorem kohonen_s5_v17_values :
    kohonenL 5 17 = 42 ∧ kohonenM 5 17 = 510 ∧
    (kohonenM 5 17 : ℚ) / (kohonenL 5 17 : ℚ) ^ 2 = 85 / 294 := by
  refine ⟨rfl, rfl, ?_⟩
  norm_num [kohonenL, kohonenM]

theorem kohonen_discrete_global_max_rat (s v : ℕ) :
    (kohonenM s v : ℚ) / (kohonenL s v : ℚ) ^ 2 ≤ 85 / 294 ∧
    ((kohonenM s v : ℚ) / (kohonenL s v : ℚ) ^ 2 = 85 / 294 ↔ s = 5 ∧ v = 17) := by
  have hL : (0 : ℚ) < (kohonenL s v : ℚ) ^ 2 := by
    have : (0 : ℚ) < (kohonenL s v : ℚ) := by exact_mod_cast kohonenL_pos s v
    positivity
  constructor
  · rw [div_le_div_iff₀ hL (by norm_num : (0 : ℚ) < 294)]
    have hrat : 294 * (kohonenM s v : ℚ) ≤ 85 * (kohonenL s v : ℚ) ^ 2 := by
      exact_mod_cast kohonen_discrete_global_max s v
    linarith
  · rw [div_eq_div_iff hL.ne' (by norm_num : (294 : ℚ) ≠ 0)]
    constructor
    · intro h
      have hnat : 294 * kohonenM s v = 85 * (kohonenL s v) ^ 2 := by
        have h' : (294 : ℚ) * (kohonenM s v : ℚ) = 85 * (kohonenL s v : ℚ) ^ 2 := by linarith
        exact_mod_cast h'
      exact (kohonen_discrete_eq_iff_s5_v17 s v).mp hnat
    · rintro ⟨rfl, rfl⟩
      norm_num [kohonenL, kohonenM]

theorem kohonen_discrete_global_max_real (s v : ℕ) :
    (kohonenM s v : ℝ) / (kohonenL s v : ℝ) ^ 2 ≤ 85 / 294 ∧
    ((kohonenM s v : ℝ) / (kohonenL s v : ℝ) ^ 2 = 85 / 294 ↔ s = 5 ∧ v = 17) := by
  have hL : (0 : ℝ) < (kohonenL s v : ℝ) ^ 2 := by
    have : (0 : ℝ) < (kohonenL s v : ℝ) := by exact_mod_cast kohonenL_pos s v
    positivity
  constructor
  · rw [div_le_div_iff₀ hL (by norm_num : (0 : ℝ) < 294)]
    have hreal : 294 * (kohonenM s v : ℝ) ≤ 85 * (kohonenL s v : ℝ) ^ 2 := by
      exact_mod_cast kohonen_discrete_global_max s v
    linarith
  · rw [div_eq_div_iff hL.ne' (by norm_num : (294 : ℝ) ≠ 0)]
    constructor
    · intro h
      have hnat : 294 * kohonenM s v = 85 * (kohonenL s v) ^ 2 := by
        have h' : (294 : ℝ) * (kohonenM s v : ℝ) = 85 * (kohonenL s v : ℝ) ^ 2 := by linarith
        exact_mod_cast h'
      exact (kohonen_discrete_eq_iff_s5_v17 s v).mp hnat
    · rintro ⟨rfl, rfl⟩
      norm_num [kohonenL, kohonenM]

end KohonenOptimality

/-! ### Section 5: Finite Multi-Segment CRT Analysis & Frobenius Overflow (`r = 8, 9`) -/

section FiniteCRTAndFrobeniusOverflow

/-- Arithmetic progression segment `{0, d, 2d, ..., (L - 1)d}` of length `L` and stride `d`. -/
def strideSeg (L d : ℕ) : Finset ℕ :=
  (Finset.range L).image (fun i => i * d)

private lemma coprime_of_bezout_nat {p q u v : ℕ} (h : p * u = q * v + 1) :
    Nat.Coprime p q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have hp : Nat.gcd p q ∣ p * u := dvd_mul_of_dvd_left (Nat.gcd_dvd_left p q) u
  have hq : Nat.gcd p q ∣ q * v := dvd_mul_of_dvd_left (Nat.gcd_dvd_right p q) v
  rw [h] at hp
  exact (Nat.dvd_add_right hq).mp hp

private lemma bezout_param_sol {p q u v i j i0 j0 y : ℤ}
    (hbez : p * u - q * v = 1)
    (hp0 : i0 * p + j0 * q = y)
    (hij : i * p + j * q = y) :
    ∃ k : ℤ, i = i0 + q * k ∧ j = j0 - p * k := by
  refine ⟨(j0 - j) * u - (i - i0) * v, ?_, ?_⟩
  · linear_combination -(i - i0) * hbez + u * hij - u * hp0
  · linear_combination -(j - j0) * hbez - v * hij + v * hp0

/-- **Frobenius Overflow Counterexample for `r = 8` (`t = 44018`):**
For `t = 44018`, `U = t * (t - 1) = 1937540306`, coprime strides `p = 43961`, `q = 43963`
with finite segment lengths `Lp = 44176`, `Lq = 44174`, the Frobenius number
`y = p * q - p - q = 1932569519` satisfies `y < U`, yet neither `y` nor `y + U` can be
represented as `i * p + j * q` with `i < Lp` and `j < Lq`. -/
theorem frobenius_overflow_r8 :
    let t := 44018
    let U := t * (t - 1)
    let p := 43961
    let q := 43963
    let Lp := 44176
    let Lq := 44174
    let y := p * q - p - q
    Nat.Coprime p q ∧
    y < U ∧
    (∀ i < Lp, ∀ j < Lq, i * p + j * q ≠ y) ∧
    (∀ i < Lp, ∀ j < Lq, i * p + j * q ≠ y + U) := by
  dsimp only
  refine ⟨coprime_of_bezout_nat (u := 21981) (v := 21980) (by norm_num), by norm_num, ?_, ?_⟩
  · intro i _ j _ heq
    have hz : (i : ℤ) * 43961 + (j : ℤ) * 43963 = 1932569519 := by exact_mod_cast heq
    rcases bezout_param_sol (u := 21981) (v := 21980) (i0 := 43962) (j0 := -1)
      (by norm_num) (by norm_num) hz with ⟨k, hi, hj⟩
    clear heq hz
    omega
  · intro i hi_lt j hj_lt heq
    have hz : (i : ℤ) * 43961 + (j : ℤ) * 43963 = 3870109825 := by exact_mod_cast heq
    rcases bezout_param_sol (u := 21981) (v := 21980) (i0 := 42477) (j0 := 45556)
      (by norm_num) (by norm_num) hz with ⟨k, hi, hj⟩
    clear heq hz
    omega

/-- **Frobenius Overflow Counterexample for `r = 9` (`t = 30344`):**
For `t = 30344`, `U = t * (t - 1) = 920727992`, coprime strides `p = 30279`, `q = 30289`
with finite segment lengths `Lp = 30510`, `Lq = 30500`, the Frobenius number
`y = p * q - p - q = 917060063` satisfies `y < U`, yet neither `y` nor `y + U` can be
represented as `i * p + j * q` with `i < Lp` and `j < Lq`. -/
theorem frobenius_overflow_r9 :
    let t := 30344
    let U := t * (t - 1)
    let p := 30279
    let q := 30289
    let Lp := 30510
    let Lq := 30500
    let y := p * q - p - q
    Nat.Coprime p q ∧
    y < U ∧
    (∀ i < Lp, ∀ j < Lq, i * p + j * q ≠ y) ∧
    (∀ i < Lp, ∀ j < Lq, i * p + j * q ≠ y + U) := by
  dsimp only
  refine ⟨coprime_of_bezout_nat (u := 27260) (v := 27251) (by norm_num), by norm_num, ?_, ?_⟩
  · intro i _ j _ heq
    have hz : (i : ℤ) * 30279 + (j : ℤ) * 30289 = 917060063 := by exact_mod_cast heq
    rcases bezout_param_sol (u := 27260) (v := 27251) (i0 := 30288) (j0 := -1)
      (by norm_num) (by norm_num) hz with ⟨k, hi, hj⟩
    clear heq hz
    omega
  · intro i hi_lt j hj_lt heq
    have hz : (i : ℤ) * 30279 + (j : ℤ) * 30289 = 1837788055 := by exact_mod_cast heq
    rcases bezout_param_sol (u := 27260) (v := 27251) (i0 := 29991) (j0 := 30694)
      (by norm_num) (by norm_num) hz with ⟨k, hi, hj⟩
    clear heq hz
    omega

private lemma bezout_mod_rep {p q : ℕ} (hcop : Nat.Coprime p q) (hq : 1 ≤ q) (z : ℕ) :
    ∃ i < q, ∃ k : ℤ, (z : ℤ) - (i : ℤ) * (p : ℤ) = (q : ℤ) * k := by
  have hgcd : (Nat.gcd p q : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q :=
    Nat.gcd_eq_gcd_ab p q
  rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
  let a : ℤ := Nat.gcdA p q
  let b : ℤ := Nat.gcdB p q
  have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
  let rem : ℤ := ((z : ℤ) * a) % (q : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (by omega)
  have hrem_lt : rem < (q : ℤ) := Int.emod_lt_of_pos _ hq_pos
  let i : ℕ := rem.toNat
  have hi_cast : (i : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
  have hi_lt : i < q := by omega
  have hdiv : (q : ℤ) * (((z : ℤ) * a) / (q : ℤ)) + rem = (z : ℤ) * a :=
    Int.mul_ediv_add_emod ((z : ℤ) * a) (q : ℤ)
  refine ⟨i, hi_lt, (p : ℤ) * (((z : ℤ) * a) / (q : ℤ)) + (z : ℤ) * b, ?_⟩
  rw [hi_cast]
  linear_combination (z : ℤ) * hgcd - (p : ℤ) * hdiv

/-- **Positive Finite-Segment CRT Block Coverage Theorem (`coprime_segments_cover_block`):**
For coprime strides `p, q ≥ 1` and block size `U ≥ (p - 1) * (q - 1)` (the Frobenius conductor),
if the segment lengths satisfy `q ≤ Lp` and `p + U / q + 1 ≤ Lq`, then every offset `r < U`
admits indices `i < Lp` and `j < Lq` such that `i * p + j * q = r` or `i * p + j * q = U + r`. -/
theorem coprime_segments_cover_block {p q U Lp Lq : ℕ}
    (hcop : Nat.Coprime p q) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hU : (p - 1) * (q - 1) ≤ U) (hLp : q ≤ Lp) (hLq : p + U / q + 1 ≤ Lq) :
    ∀ r < U, ∃ i < Lp, ∃ j < Lq, i * p + j * q = r ∨ i * p + j * q = U + r := by
  intro r hr
  have hU_div : U < (U / q + 1) * q := by
    have hdm := Nat.div_add_mod U q
    have hmod := Nat.mod_lt U (by omega : 0 < q)
    have hmul : q * (U / q) + q = (U / q + 1) * q := by ring
    omega
  rcases bezout_mod_rep hcop hq r with ⟨i, hi_lt, k, hk⟩
  by_cases hk_nn : 0 ≤ k
  · let j : ℕ := k.toNat
    have hj_cast : (j : ℤ) = k := Int.toNat_of_nonneg hk_nn
    have heq : i * p + j * q = r := by
      have hz : (i : ℤ) * (p : ℤ) + (j : ℤ) * (q : ℤ) = (r : ℤ) := by
        rw [hj_cast]; linarith
      exact_mod_cast hz
    have hj_lt : j < Lq := by
      have hjq : j * q < (U / q + 1) * q := by nlinarith
      have h1 : j < U / q + 1 := Nat.lt_of_mul_lt_mul_right hjq
      omega
    exact ⟨i, hi_lt.trans_le hLp, j, hj_lt, Or.inl heq⟩
  · have hr_lt_qp : (r : ℤ) < ((q : ℤ) - 1) * (p : ℤ) := by
      have hk_neg : k ≤ -1 := by omega
      have hqk : (q : ℤ) * k < 0 := by nlinarith
      have hi_le : (i : ℤ) ≤ (q : ℤ) - 1 := by omega
      have hip_le : (i : ℤ) * (p : ℤ) ≤ ((q : ℤ) - 1) * (p : ℤ) :=
        mul_le_mul_of_nonneg_right hi_le (by positivity)
      linarith
    rcases bezout_mod_rep hcop hq (U + r) with ⟨i', hi'_lt, k', hk'⟩
    have hk'_nn : 0 ≤ k' := by
      by_contra hneg
      have hk'_le : k' ≤ -1 := by omega
      have hqk' : (q : ℤ) * k' ≤ -(q : ℤ) := by nlinarith
      have hi'_le : (i' : ℤ) ≤ (q : ℤ) - 1 := by omega
      have hip'_le : (i' : ℤ) * (p : ℤ) ≤ ((q : ℤ) - 1) * (p : ℤ) :=
        mul_le_mul_of_nonneg_right hi'_le (by positivity)
      have hU_cond : ((p : ℤ) - 1) * ((q : ℤ) - 1) ≤ (U : ℤ) := by
        zify [hp, hq] at hU
        exact hU
      have hk'_push : (U : ℤ) + (r : ℤ) - (i' : ℤ) * (p : ℤ) = (q : ℤ) * k' := by
        simpa using hk'
      have hcomb : ((q : ℤ) - 1) * (p : ℤ) - (q : ℤ) = ((p : ℤ) - 1) * ((q : ℤ) - 1) - 1 := by
        ring
      have hr_nn : (0 : ℤ) ≤ (r : ℤ) := by positivity
      linarith
    let j' : ℕ := k'.toNat
    have hj'_cast : (j' : ℤ) = k' := Int.toNat_of_nonneg hk'_nn
    have heq' : i' * p + j' * q = U + r := by
      have hz : (i' : ℤ) * (p : ℤ) + (j' : ℤ) * (q : ℤ) = ((U + r : ℕ) : ℤ) := by
        rw [hj'_cast]; linarith
      exact_mod_cast hz
    have hj'_lt : j' < Lq := by
      have hj'q_z : ((j' * q : ℕ) : ℤ) < (((p + U / q + 1) * q : ℕ) : ℤ) := by
        have h1 : (j' : ℤ) * (q : ℤ) ≤ (U : ℤ) + (r : ℤ) := by
          have : (0 : ℤ) ≤ (i' : ℤ) * (p : ℤ) := by positivity
          have hk'_push : (U : ℤ) + (r : ℤ) - (i' : ℤ) * (p : ℤ) = (q : ℤ) * k' := by
            simpa using hk'
          rw [← hj'_cast] at hk'_push
          linarith
        have h2 : (U : ℤ) < ((U / q : ℕ) + 1 : ℤ) * (q : ℤ) := by exact_mod_cast hU_div
        push_cast
        linarith
      have hj'q : j' * q < (p + U / q + 1) * q := by exact_mod_cast hj'q_z
      exact (Nat.lt_of_mul_lt_mul_right hj'q).trans_le hLq
    exact ⟨i', hi'_lt.trans_le hLp, j', hj'_lt, Or.inr heq'⟩

/-- Explicit `Finset` sumset formulation of `coprime_segments_cover_block`: under the same
hypotheses, every `r < U` satisfies `U + r ∈ {0, U} + (strideSeg Lp p + strideSeg Lq q)`. -/
theorem coprime_segments_cover_block_sumset {p q U Lp Lq : ℕ}
    (hcop : Nat.Coprime p q) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hU : (p - 1) * (q - 1) ≤ U) (hLp : q ≤ Lp) (hLq : p + U / q + 1 ≤ Lq) :
    ∀ r < U, U + r ∈ sumset ({0, U} : Finset ℕ) (sumset (strideSeg Lp p) (strideSeg Lq q)) := by
  intro r hr
  rcases coprime_segments_cover_block hcop hp hq hU hLp hLq r hr with
    ⟨i, hi, j, hj, heq | heq⟩
  · rw [mem_sumset]
    refine ⟨U, by simp, i * p + j * q, ?_, by omega⟩
    rw [mem_sumset]
    exact ⟨i * p, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩,
      j * q, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, rfl⟩
  · rw [mem_sumset]
    refine ⟨0, by simp, i * p + j * q, ?_, by omega⟩
    rw [mem_sumset]
    exact ⟨i * p, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩,
      j * q, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, rfl⟩

end FiniteCRTAndFrobeniusOverflow

end Erdos791
