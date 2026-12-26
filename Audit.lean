module

public import Results

@[expose] public section

/-!
# Comprehensive Kernel & Axiom Audit (`Audit.lean`)

Type-checks (`#check`) and prints kernel axiom dependencies (`#print axioms`) for every
top-level theorem across `Solution`, `VdWLowerBounds`, `Results`, and `VdWTheory`.
Every declaration MUST depend exclusively on a subset of `[propext, Classical.choice, Quot.sound]`
with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- =============================================================================
-- Part I: World-Record Off-Diagonal van der Waerden Lower Bounds (Palomar Track)
-- =============================================================================
#check @Green14.W_3_46_gt_1683
#check @Green14.W_3_47_gt_1725
#check @Green14.W_3_48_gt_1761
#check @Green14.W_3_49_gt_1801
#check @Green14.W_3_50_gt_1843
#check @MixedVdWResults.world_records_W_3_46_to_50

#print axioms Green14.W_3_46_gt_1683
#print axioms Green14.W_3_47_gt_1725
#print axioms Green14.W_3_48_gt_1761
#print axioms Green14.W_3_49_gt_1801
#print axioms Green14.W_3_50_gt_1843
#print axioms MixedVdWResults.world_records_W_3_46_to_50

-- Equivalences & Zero-Loophole Avoiding-Colouring / `good` Refutations
#check @VdWLowerBounds.good_iff_isVanDerWaerdenForcing
#check @VdWLowerBounds.not_isVanDerWaerdenForcing_iff_existsAvoidColoring
#check @VdWLowerBounds.mem_mixedMonoAPGuaranteeSet_iff_isVanDerWaerdenForcing
#check @VdWLowerBounds.mixedMonoAPGuaranteeSet_nonempty
#check @VdWLowerBounds.W_gt_of_bitmask
#check @VdWLowerBounds.existsAvoidColoring_3_46_1683
#check @VdWLowerBounds.existsAvoidColoring_3_47_1725
#check @VdWLowerBounds.existsAvoidColoring_3_48_1761
#check @VdWLowerBounds.existsAvoidColoring_3_49_1801
#check @VdWLowerBounds.existsAvoidColoring_3_50_1843
#check @VdWLowerBounds.not_good_3_46_1683
#check @VdWLowerBounds.not_good_3_47_1725
#check @VdWLowerBounds.not_good_3_48_1761
#check @VdWLowerBounds.not_good_3_49_1801
#check @VdWLowerBounds.not_good_3_50_1843

#print axioms VdWLowerBounds.good_iff_isVanDerWaerdenForcing
#print axioms VdWLowerBounds.not_isVanDerWaerdenForcing_iff_existsAvoidColoring
#print axioms VdWLowerBounds.mem_mixedMonoAPGuaranteeSet_iff_isVanDerWaerdenForcing
#print axioms VdWLowerBounds.mixedMonoAPGuaranteeSet_nonempty
#print axioms VdWLowerBounds.W_gt_of_bitmask
#print axioms VdWLowerBounds.existsAvoidColoring_3_46_1683
#print axioms VdWLowerBounds.existsAvoidColoring_3_47_1725
#print axioms VdWLowerBounds.existsAvoidColoring_3_48_1761
#print axioms VdWLowerBounds.existsAvoidColoring_3_49_1801
#print axioms VdWLowerBounds.existsAvoidColoring_3_50_1843
#print axioms VdWLowerBounds.not_good_3_46_1683
#print axioms VdWLowerBounds.not_good_3_47_1725
#print axioms VdWLowerBounds.not_good_3_48_1761
#print axioms VdWLowerBounds.not_good_3_49_1801
#print axioms VdWLowerBounds.not_good_3_50_1843

-- =============================================================================
-- Part II: Reusable Audited Structural Theory Modules (53 Public Theorems)
-- =============================================================================

-- Module 1: DirichletHittingGap (Theorem T3, 11 theorems)
#check @DirichletHittingGap.fourierSum_eq_real_freq
#check @DirichletHittingGap.residue_count_ge_Icc
#check @DirichletHittingGap.residue_count_ge_range
#check @DirichletHittingGap.geom_orthogonality
#check @DirichletHittingGap.fourierSum_norm_le_of_residue_lower_bound
#check @DirichletHittingGap.card_ge_mul_div_Icc
#check @DirichletHittingGap.card_ge_mul_div_range
#check @DirichletHittingGap.dirichlet_hitting_spectral_gap_Icc
#check @DirichletHittingGap.dirichlet_hitting_spectral_gap_range
#check @DirichletHittingGap.dirichlet_hitting_spectral_gap_of_no_blue_AP
#check @DirichletHittingGap.dirichlet_hitting_spectral_gap_sharp_example

#print axioms DirichletHittingGap.fourierSum_eq_real_freq
#print axioms DirichletHittingGap.residue_count_ge_Icc
#print axioms DirichletHittingGap.residue_count_ge_range
#print axioms DirichletHittingGap.geom_orthogonality
#print axioms DirichletHittingGap.fourierSum_norm_le_of_residue_lower_bound
#print axioms DirichletHittingGap.card_ge_mul_div_Icc
#print axioms DirichletHittingGap.card_ge_mul_div_range
#print axioms DirichletHittingGap.dirichlet_hitting_spectral_gap_Icc
#print axioms DirichletHittingGap.dirichlet_hitting_spectral_gap_range
#print axioms DirichletHittingGap.dirichlet_hitting_spectral_gap_of_no_blue_AP
#print axioms DirichletHittingGap.dirichlet_hitting_spectral_gap_sharp_example

-- Module 2: TwistedFiberProduct (Theorem T4 Part 2a, 10 theorems)
#check @TwistedFiberProduct.coprime_three_iff_not_dvd
#check @TwistedFiberProduct.zmod3_avoid_one_ap3_free
#check @TwistedFiberProduct.twistedFiberProduct_cyclicAP3Free
#check @TwistedFiberProduct.twistedFiberProduct_card
#check @TwistedFiberProduct.cyclicAP3Free_iff_periodic_lift
#check @TwistedFiberProduct.twistedFiberProduct_periodic_lift_no_ap3
#check @TwistedFiberProduct.twistedFiberProduct_periodic_lift_no_ap3_in_window
#check @TwistedFiberProduct.A0_mod37_card
#check @TwistedFiberProduct.A0_mod37_cyclicAP3Free
#check @TwistedFiberProduct.mod37_twistedFiberProduct_spec

#print axioms TwistedFiberProduct.coprime_three_iff_not_dvd
#print axioms TwistedFiberProduct.zmod3_avoid_one_ap3_free
#print axioms TwistedFiberProduct.twistedFiberProduct_cyclicAP3Free
#print axioms TwistedFiberProduct.twistedFiberProduct_card
#print axioms TwistedFiberProduct.cyclicAP3Free_iff_periodic_lift
#print axioms TwistedFiberProduct.twistedFiberProduct_periodic_lift_no_ap3
#print axioms TwistedFiberProduct.twistedFiberProduct_periodic_lift_no_ap3_in_window
#print axioms TwistedFiberProduct.A0_mod37_card
#print axioms TwistedFiberProduct.A0_mod37_cyclicAP3Free
#print axioms TwistedFiberProduct.mod37_twistedFiberProduct_spec

-- Module 3: BernoulliBarrier (Theorem T2, 14 theorems)
#check @BernoulliBarrier.bernoulliMomentMatrix_isHermitian
#check @BernoulliBarrier.bernoulli_quadForm_eq
#check @BernoulliBarrier.bernoulliMomentMatrix_posDef
#check @BernoulliBarrier.bernoulliX_sum_fin
#check @BernoulliBarrier.bernoulliX_hitting_eq
#check @BernoulliBarrier.bernoulliX_ap3_le
#check @BernoulliBarrier.bernoulli_rlt_feasible
#check @BernoulliBarrier.bernoulli_sa2_ap3_feasible
#check @BernoulliBarrier.sa2_offDiag_pos_bernoulli
#check @BernoulliBarrier.sa2_offDiag_neg_bernoulli
#check @BernoulliBarrier.sa2_diag_pos_bernoulli
#check @BernoulliBarrier.sa2DiagNegCut_nonneg_of_binary
#check @BernoulliBarrier.sa2DiagNegCut_bernoulli
#check @BernoulliBarrier.sa2DiagNegCut_bernoulli_neg

#print axioms BernoulliBarrier.bernoulliMomentMatrix_isHermitian
#print axioms BernoulliBarrier.bernoulli_quadForm_eq
#print axioms BernoulliBarrier.bernoulliMomentMatrix_posDef
#print axioms BernoulliBarrier.bernoulliX_sum_fin
#print axioms BernoulliBarrier.bernoulliX_hitting_eq
#print axioms BernoulliBarrier.bernoulliX_ap3_le
#print axioms BernoulliBarrier.bernoulli_rlt_feasible
#print axioms BernoulliBarrier.bernoulli_sa2_ap3_feasible
#print axioms BernoulliBarrier.sa2_offDiag_pos_bernoulli
#print axioms BernoulliBarrier.sa2_offDiag_neg_bernoulli
#print axioms BernoulliBarrier.sa2_diag_pos_bernoulli
#print axioms BernoulliBarrier.sa2DiagNegCut_nonneg_of_binary
#print axioms BernoulliBarrier.sa2DiagNegCut_bernoulli
#print axioms BernoulliBarrier.sa2DiagNegCut_bernoulli_neg

-- Module 4: SA2PSDBarrier (Theorem T2-EXT, 18 theorems)
#check @SA2PSDBarrier.uniformMomentMatrix_isHermitian
#check @SA2PSDBarrier.uniform_quadForm_eq
#check @SA2PSDBarrier.sa2_objective_fin
#check @SA2PSDBarrier.sa2_rlt_feasible
#check @SA2PSDBarrier.sa2_kAP_all_feasible
#check @SA2PSDBarrier.sa2_ap3_all_feasible
#check @SA2PSDBarrier.sa2_packing_feasible
#check @SA2PSDBarrier.sa2psd_objective_fin
#check @SA2PSDBarrier.sa2psd_p_sub_q
#check @SA2PSDBarrier.sa2psd_schur_zero
#check @SA2PSDBarrier.sa2psd_one_sub_p
#check @SA2PSDBarrier.sa2psd_quadForm_eq
#check @SA2PSDBarrier.sa2psd_momentMatrix_posSemidef
#check @SA2PSDBarrier.sa2psd_momentMatrix_nullvec
#check @SA2PSDBarrier.sa2psd_rlt_feasible
#check @SA2PSDBarrier.sa2psd_kAP_all_feasible
#print axioms SA2PSDBarrier.uniformMomentMatrix_isHermitian
#print axioms SA2PSDBarrier.uniform_quadForm_eq
#print axioms SA2PSDBarrier.sa2_objective_fin
#print axioms SA2PSDBarrier.sa2_rlt_feasible
#print axioms SA2PSDBarrier.sa2_kAP_all_feasible
#print axioms SA2PSDBarrier.sa2_ap3_all_feasible
#print axioms SA2PSDBarrier.sa2_packing_feasible
#print axioms SA2PSDBarrier.sa2psd_objective_fin
#print axioms SA2PSDBarrier.sa2psd_p_sub_q
#print axioms SA2PSDBarrier.sa2psd_schur_zero
#print axioms SA2PSDBarrier.sa2psd_one_sub_p
#print axioms SA2PSDBarrier.sa2psd_quadForm_eq
#print axioms SA2PSDBarrier.sa2psd_momentMatrix_posSemidef
#print axioms SA2PSDBarrier.sa2psd_momentMatrix_nullvec
#print axioms SA2PSDBarrier.sa2psd_rlt_feasible
#print axioms SA2PSDBarrier.sa2psd_kAP_all_feasible
#check @SA2PSDBarrier.sa2psd_ap3_all_feasible
#check @SA2PSDBarrier.sa2psd_packing_feasible
#print axioms SA2PSDBarrier.sa2psd_ap3_all_feasible
#print axioms SA2PSDBarrier.sa2psd_packing_feasible
