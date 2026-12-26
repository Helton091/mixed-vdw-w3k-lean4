module

public import VdWLowerBounds

public section

/-!
# Proved Solution (`0 sorry`, `decide +kernel`, Standard Axioms Only)

Exports the kernel-verified proofs of the five world-record lower bounds `W(3, 46..50)`
matching the exact definitions and statements in `Challenge.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem Green14.W_3_46_gt_1683 : Green14.W 3 46 > 1683 := Green14.W_3_46_gt_1683_aux
theorem Green14.W_3_47_gt_1725 : Green14.W 3 47 > 1725 := Green14.W_3_47_gt_1725_aux
theorem Green14.W_3_48_gt_1761 : Green14.W 3 48 > 1761 := Green14.W_3_48_gt_1761_aux
theorem Green14.W_3_49_gt_1801 : Green14.W 3 49 > 1801 := Green14.W_3_49_gt_1801_aux
theorem Green14.W_3_50_gt_1843 : Green14.W 3 50 > 1843 := Green14.W_3_50_gt_1843_aux
