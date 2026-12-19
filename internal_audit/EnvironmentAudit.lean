import Lean
import Erdos791

open Lean Meta Elab Command

def isErdosMod (m : Name) : Bool :=
  m == `Erdos791 || m.getRoot == `Erdos791

def forbiddenConstNames : List Name :=
  [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

def allowedAxiomNames : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

def exprForbiddenHits (e : Expr) : List Name :=
  e.foldConsts [] fun c acc =>
    if forbiddenConstNames.contains c && !acc.contains c then c :: acc else acc

run_meta do
  let env <- getEnv
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let mut erdosModCount : Nat := 0
  let mut totalConstCount : Nat := 0
  let mut thmCount : Nat := 0
  let mut customAxioms : List Name := []
  let mut opaqueDecls : List Name := []
  let mut unsafeDecls : List Name := []
  let mut forbiddenRefDecls : List (Name × List Name) := []
  let mut externDecls : List Name := []
  let mut implByDecls : List Name := []
  let mut nonStdAxiomThms : List (Name × List Name) := []
  let mut erdosConstSet : NameSet := {}
  for idx in [:modNames.size] do
    let mName := modNames[idx]!
    if isErdosMod mName then
      erdosModCount := erdosModCount + 1
      let md := modData[idx]!
      for ci in md.constants do
        let nm := ci.name
        erdosConstSet := erdosConstSet.insert nm
        totalConstCount := totalConstCount + 1
        if ci.isUnsafe then
          unsafeDecls := nm :: unsafeDecls
        if Lean.isExtern env nm then
          externDecls := nm :: externDecls
        if (Lean.Compiler.getImplementedBy? env nm).isSome then
          implByDecls := nm :: implByDecls
        let mut hits := exprForbiddenHits ci.type
        if let some v := ci.value? (allowOpaque := true) then
          for h in exprForbiddenHits v do
            if !hits.contains h then hits := h :: hits
        if !hits.isEmpty then
          forbiddenRefDecls := (nm, hits) :: forbiddenRefDecls
        match ci with
        | .axiomInfo _ => customAxioms := nm :: customAxioms
        | .opaqueInfo _ => opaqueDecls := nm :: opaqueDecls
        | .thmInfo _ =>
          thmCount := thmCount + 1
          let axs <- Lean.collectAxioms nm
          let bad := axs.toList.filter fun a => !allowedAxiomNames.contains a
          if !bad.isEmpty then
            nonStdAxiomThms := (nm, bad) :: nonStdAxiomThms
        | _ => pure ()
  let csimpState := Lean.Compiler.CSimp.ext.getState env
  let mut csimpHits : List Name := []
  for (src, entry) in csimpState.map.toList do
    if erdosConstSet.contains src || erdosConstSet.contains entry.toDeclName then
      csimpHits := src :: csimpHits
  let totalModCount := modNames.size
  let upstreamModCount := totalModCount - erdosModCount
  IO.println s!"ENV_META_SUMMARY: totalMods={totalModCount} upstreamMods={upstreamModCount} erdosMods={erdosModCount} totalConsts={totalConstCount} thms={thmCount} customAxioms={customAxioms.length} opaques={opaqueDecls.length} unsafes={unsafeDecls.length} forbiddenRefs={forbiddenRefDecls.length} externs={externDecls.length} implBys={implByDecls.length} csimps={csimpHits.length} nonStdAxiomThms={nonStdAxiomThms.length}"
  if !opaqueDecls.isEmpty then IO.println s!"OPAQUES_DETAIL: {opaqueDecls}"
  if !unsafeDecls.isEmpty then IO.println s!"UNSAFES_DETAIL: {unsafeDecls}"
  if !implByDecls.isEmpty then IO.println s!"IMPLBYS_DETAIL: {implByDecls}"
  if !externDecls.isEmpty then IO.println s!"EXTERNS_DETAIL: {externDecls}"
  if !csimpHits.isEmpty then IO.println s!"CSIMPS_DETAIL: {csimpHits}"
  if !customAxioms.isEmpty then IO.println s!"AXIOMS_DETAIL: {customAxioms}"
  if !forbiddenRefDecls.isEmpty then IO.println s!"FORBIDDEN_DETAIL: {forbiddenRefDecls}"
  if !nonStdAxiomThms.isEmpty then IO.println s!"NONSTD_AXIOM_THMS: {nonStdAxiomThms}"

#print Erdos791.isAdd2Basis
#print Erdos791.g
#print Erdos791.n2Flat
#print Erdos791.lambdaStar
#print Erdos791.gammaStar

#print axioms Erdos791.isAdd2Basis_restrict
#print axioms Erdos791.isAdd2Basis_range
#print axioms Erdos791.isAdd2Basis_mono
#print axioms Erdos791.exists_isAdd2Basis_card
#print axioms Erdos791.g_spec
#print axioms Erdos791.g_le_of_isAdd2Basis
#print axioms Erdos791.g_le_succ
#print axioms Erdos791.g_mono
#print axioms Erdos791.two_mul_succ_le_card_mul_succ
#print axioms Erdos791.g_sq_add_g_ge
#print axioms Erdos791.g_pos
#print axioms Erdos791.g_lower_elementary
#print axioms Erdos791.n2Flat_bddAbove
#print axioms Erdos791.n2Flat_nonempty
#print axioms Erdos791.n2Flat_spec
#print axioms Erdos791.le_n2Flat
#print axioms Erdos791.n2Flat_le_triangular
#print axioms Erdos791.n_le_n2Flat_g
#print axioms Erdos791.g_le_of_le_n2Flat
#print axioms Erdos791.twoSegBasis_card
#print axioms Erdos791.twoSegBasis_isAdd2Basis
#print axioms Erdos791.n2Flat_ge_twoSeg
#print axioms Erdos791.g_le_two_ceil_sqrt
#print axioms Erdos791.n2Flat_ratio_eventually_le
#print axioms Erdos791.n2Flat_ratio_eventually_ge
#print axioms Erdos791.lambdaStar_bounds
#print axioms Erdos791.g_ratio_eventually_ge
#print axioms Erdos791.g_ratio_eventually_le
#print axioms Erdos791.gammaStar_bounds
#print axioms Erdos791.gammaStar_mul_lambdaStar_eq_one
#print axioms Erdos791.gammaStar_eq_inv_lambdaStar
#print axioms Erdos791.shiftSet_card_le
#print axioms Erdos791.fourSegBasis_card_le
#print axioms Erdos791.mem_shiftSet_of_mem
#print axioms Erdos791.fourSegBasis_covers
#print axioms Erdos791.c_new_lt_043233
#print axioms Erdos791.d_large_lt_ten
#print axioms Erdos791.d_unif_le_242
#print axioms Erdos791.basis_upper_large_n
#print axioms Erdos791.basis_upper_large_n_real
#print axioms Erdos791.n2Flat_upper_large_n
#print axioms Erdos791.n2Flat_upper_large_n_real
#print axioms Erdos791.basis_upper_intermediate
#print axioms Erdos791.basis_upper_intermediate_real
#print axioms Erdos791.n2Flat_upper_intermediate
#print axioms Erdos791.n2Flat_upper_intermediate_real
#print axioms Erdos791.basis_upper_uniform
#print axioms Erdos791.basis_card_upper_all_k
#print axioms Erdos791.n2Flat_upper_all_k
#print axioms Erdos791.n2Flat_upper_real
#print axioms Erdos791.g_lower_quadratic_all_n
#print axioms Erdos791.g_lower_quadratic_large_n
#print axioms Erdos791.g_lower_quadratic_intermediate_all_n
#print axioms Erdos791.g_lower_completed_square_sq_all_n
#print axioms Erdos791.g_lower_completed_square_all_n
#print axioms Erdos791.g_lower_ceil_exact_all_n
#print axioms Erdos791.g_lower_completed_square_sq_large_n
#print axioms Erdos791.g_lower_completed_square_large_n
#print axioms Erdos791.g_lower_ceil_exact_large_n
#print axioms Erdos791.g_lower_strict_root_all_n
#print axioms Erdos791.g_lower_strict_root_large_n
#print axioms Erdos791.K0_threshold_pos
#print axioms Erdos791.n2Flat_explicit_threshold
#print axioms Erdos791.n2Flat_div_explicit_threshold
#print axioms Erdos791.N0_threshold_pos
#print axioms Erdos791.g_sq_div_explicit_threshold
#print axioms Erdos791.g_explicit_threshold
#print axioms Erdos791.basis_pure_043233_above_threshold
#print axioms Erdos791.n2Flat_pure_043233_above_threshold
#print axioms Erdos791.g_pure_043233_above_threshold
#print axioms Erdos791.limsup_n2Flat_div_k_sq_le
#print axioms Erdos791.lambdaStar_le
#print axioms Erdos791.gammaStar_ge
#print axioms Erdos791.liminf_g_sq_div_n_ge
#print axioms Erdos791.g_zero_eq_one
#print axioms Erdos791.n2Flat_zero_eq_zero
#print axioms Erdos791.n2Flat_one_eq_zero
#print axioms Erdos791.g_le_iff_le_n2Flat
#print axioms Erdos791.g_lower_decimal_all_n
#print axioms Erdos791.g_lower_decimal_large_n
#print axioms Erdos791.gammaStar_gt_decimal
#print axioms Erdos791.fourSegBasis_isAdd2Basis_trunc
#print axioms Erdos791.placement26_195_params
#print axioms Erdos791.placement26_195_samePairCover
#print axioms Erdos791.placement26_195_isAdd2Basis_trunc
#print axioms Erdos791.placement26_195_le_n2Flat
#print axioms Erdos791.placement42_510_params
#print axioms Erdos791.placement42_510_samePairCover
#print axioms Erdos791.placement42_510_isAdd2Basis_trunc
#print axioms Erdos791.placement42_510_le_n2Flat
#print axioms Erdos791.mem_sumset
#print axioms Erdos791.union_premise_holds_t4_m4
#print axioms Erdos791.same_pair_premise_fails_t4_m4
#print axioms Erdos791.union_conclusion_fails_misses_40_43
#print axioms Erdos791.union_counterexample_misses_40_and_43
#print axioms Erdos791.mixed_tile_local
#print axioms Erdos791.fourSegBasis_covers_extended
#print axioms Erdos791.fourSegBasis_extended_isAdd2Basis_trunc
#print axioms Erdos791.mixed_tile_strict_separation_witness
#print axioms Erdos791.kohonenL_pos
#print axioms Erdos791.kohonen_envelope_bound
#print axioms Erdos791.kohonen_envelope_bound_rat
#print axioms Erdos791.kohonen_envelope_max_s5
#print axioms Erdos791.kohonen_envelope_eq_iff_s5
#print axioms Erdos791.kohonen_envelope_max_s5_rat
#print axioms Erdos791.kohonen_discrete_global_max
#print axioms Erdos791.kohonen_discrete_eq_iff_s5_v17
#print axioms Erdos791.kohonen_s5_v17_values
#print axioms Erdos791.kohonen_discrete_global_max_rat
#print axioms Erdos791.kohonen_discrete_global_max_real
#print axioms Erdos791.frobenius_overflow_r8
#print axioms Erdos791.frobenius_overflow_r9
#print axioms Erdos791.coprime_segments_cover_block
#print axioms Erdos791.coprime_segments_cover_block_sumset
#print axioms Erdos791.checkCertAux_true
#print axioms Erdos791.checkBridgeF_true
#print axioms Erdos791.checkBridgeG_true
#print axioms Erdos791.int_add_eq
#print axioms Erdos791.int_sub_eq
#print axioms Erdos791.int_mul_eq
#print axioms Erdos791.int_neg_eq
#print axioms Erdos791.nat_add_eq
#print axioms Erdos791.nat_mul_eq
#print axioms Erdos791.nat_pow_eq
#print axioms Erdos791.iBle_iff
#print axioms Erdos791.iBlt_iff
#print axioms Erdos791.iMin_eq
#print axioms Erdos791.iMax_eq
#print axioms Erdos791.fDiv_bounds
#print axioms Erdos791.cDiv_ge
#print axioms Erdos791.natFact_eq
#print axioms Erdos791.intPow_cast
#print axioms Erdos791.rotPairStrict_eq
#print axioms Erdos791.vecNorm_nonneg
#print axioms Erdos791.vecNorm_sq
#print axioms Erdos791.vecNorm_zero
#print axioms Erdos791.vecNorm_neg
#print axioms Erdos791.abs_le_vecNorm_left
#print axioms Erdos791.abs_le_vecNorm_right
#print axioms Erdos791.dot_le_mul_vecNorm
#print axioms Erdos791.abs_dot_le_mul_vecNorm
#print axioms Erdos791.vecNorm_add_le
#print axioms Erdos791.vecNorm_sub_vecNorm_le
#print axioms Erdos791.vecNorm_smul
#print axioms Erdos791.vecNorm_sum_le
#print axioms Erdos791.vecNorm_complex_mul
#print axioms Erdos791.vecNorm_complex_sq
#print axioms Erdos791.vecNorm_cos_sin
#print axioms Erdos791.abs_le_of_deriv_le_pow
#print axioms Erdos791.sinPoly_zero
#print axioms Erdos791.cosPoly_succ_zero
#print axioms Erdos791.hasDerivAt_sinPoly
#print axioms Erdos791.hasDerivAt_cosPoly_succ
#print axioms Erdos791.cos_sin_taylor_bounds
#print axioms Erdos791.abs_sin_sub_le_cube_div_six
#print axioms Erdos791.abs_cos_sub_cos_le
#print axioms Erdos791.abs_sin_sub_sin_le
#print axioms Erdos791.sumTerms_cosPoly_bounds
#print axioms Erdos791.sumTerms_sinPoly_bounds
#print axioms Erdos791.pi_S15_bounds
#print axioms Erdos791.pi_lt_22_div_7
#print axioms Erdos791.S15_pos_real
#print axioms Erdos791.S15_pos_int
#print axioms Erdos791.trigIV15_mem
#print axioms Erdos791.quotientIV15_mem
#print axioms Erdos791.uniformIV15_mem
#print axioms Erdos791.mixIV15_mem
#print axioms Erdos791.isqrtCert_sound
#print axioms Erdos791.Gs_one_eq
#print axioms Erdos791.F0_neg
#print axioms Erdos791.exp_chord_vecNorm_le
#print axioms Erdos791.mkPrecompList_sound
#print axioms Erdos791.W2_lt_cap
#print axioms Erdos791.stateValid_mem
#print axioms Erdos791.initStates_valid
#print axioms Erdos791.stepStatesAtLevel_sound
#print axioms Erdos791.evalFLowerStep_sound
#print axioms Erdos791.evalGtUpperStep_sound
#print axioms Erdos791.evalG1Upper_sound
#print axioms Erdos791.PhiList_convex_valid
#print axioms Erdos791.PhiList_lipschitz
#print axioms Erdos791.bridgeFreqs_valid_props
#print axioms Erdos791.F0_pos_on_Icc
#print axioms Erdos791.Gt_neg_and_G1_bound
#print axioms Erdos791.Gs_lt_slope
#print axioms Erdos791.vecNorm_smul_abs
#print axioms Erdos791.midVec_vecNorm_le_one
#print axioms Erdos791.midpoint_uniform_vecNorm_le
#print axioms Erdos791.PhiList_smul
#print axioms Erdos791.PhiList_finset_avg_le
#print axioms Erdos791.empirical_F0_pos_and_le_Phi
#print axioms Erdos791.sum_orderedPairs_two_mul
#print axioms Erdos791.orderedPairs_two_mul_card
#print axioms Erdos791.W1_eq
#print axioms Erdos791.basis_intermediate_bound_lt
#print axioms Erdos791.basis_intermediate_bound
#print axioms Erdos791.basis_intermediate_bound_real
#print axioms Erdos791.basis_intermediate_bound_eriksson
#print axioms Erdos791.n2Flat_intermediate_bound_lt
#print axioms Erdos791.n2Flat_intermediate_bound
#print axioms Erdos791.n2Flat_intermediate_bound_real
#print axioms Erdos791.basis_uniform_bridge_of_large_n
#print axioms Erdos791.n2Flat_uniform_bridge_of_large_n
#print axioms Erdos791.LaplaceSdp.masterTree_shape
#print axioms Erdos791.LaplaceSdp.masterTree_valid
#print axioms Erdos791.LaplaceSdp.basis_laplace_sdp_large_n
#print axioms Erdos791.basis_laplace_sdp_large_n
