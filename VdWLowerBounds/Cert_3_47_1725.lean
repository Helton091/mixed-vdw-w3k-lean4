module

public import VdWLowerBounds.BitmaskEngine

@[expose] public section

/-!
# Kernel-Verified Lower-Bound Certificate: `W(3, 47) > 1725` (`W(3, 47) >= 1726`)

Establishes the first-ever published lower bound W(3, 47) >= 1726 via an explicit
2-colouring of `{1, ..., 1725}` with `|R| = 112` red elements (`WITNESS_47_1725.txt`,
SHA-256 `e1066758760c1b75530aee4592cddac3718b68b988d2f27bd10ca52c1aa27626`). Verified purely inside the Lean 4.36.0 kernel using `decide +kernel`
(zero `sorry`, zero `native_decide`, standard axioms only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace VdWLowerBounds

/-- Red bitmask on `{1, ..., 1725}` (`|R| = 112`) witnessing `W(3, 47) > 1725`.
Bit `i` is `1` iff integer `i + 1` is coloured red (`0`). -/
def red_47_1725 : ℕ := 0x10401200000180000001000000080000000000404200004000002012000020000080000005800008000400004000400000010a000010800000001840000000020000000400300000080001000040280000400040000400800000200000100010000200008010140000000020020084000019402020000800000004100008000008080000004080800020061000001010800200040000000004080000010140000002100020001040000000400008000000002000300000080082001100000400400000020040000000020010001840000000200000000800

/-- Kernel verification: `red_47_1725` contains no 3-term arithmetic progression in `{1, ..., 1725}`. -/
theorem noRed_3_47_1725 : noRedAP3 red_47_1725 1725 = true := by
  decide +kernel

/-- Kernel verification: the blue complement of `red_47_1725` contains no 47-term arithmetic
progression in `{1, ..., 1725}`. -/
theorem noBlue_3_47_1725 : noBlueAPK (blueMask red_47_1725 1725) 1725 47 = true := by
  decide +kernel

/-- Zero-loophole avoiding colouring theorem on `{1, ..., 1725}` for `(3, 47)`. -/
theorem existsAvoidColoring_3_47_1725 : ExistsAvoidColoring 1725 47 :=
  existsAvoidColoring_of_bitmask red_47_1725 1725 47 (by decide) noRed_3_47_1725 noBlue_3_47_1725

/-- Refutation of the `good 1725 47` forcing predicate. -/
theorem not_good_3_47_1725 : ¬ good 1725 47 :=
  not_good_of_bitmask red_47_1725 1725 47 (by decide) noRed_3_47_1725 noBlue_3_47_1725

end VdWLowerBounds

namespace Green14

/-- World-record lower bound `W(3, 47) > 1725` (`W(3, 47) >= 1726`). -/
theorem W_3_47_gt_1725_aux : W 3 47 > 1725 :=
  VdWLowerBounds.W_gt_of_bitmask VdWLowerBounds.red_47_1725 1725 47 (by decide)
    VdWLowerBounds.noRed_3_47_1725 VdWLowerBounds.noBlue_3_47_1725

end Green14
