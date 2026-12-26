module

public import VdWLowerBounds.BitmaskEngine

@[expose] public section

/-!
# Kernel-Verified Lower-Bound Certificate: `W(3, 49) > 1801` (`W(3, 49) >= 1802`)

Establishes the first-ever published lower bound W(3, 49) >= 1802 via an explicit
2-colouring of `{1, ..., 1801}` with `|R| = 120` red elements (`WITNESS_49_1801.txt`,
SHA-256 `cddc3c0482c2685f52aac6bde59c4b8d75905b445d78ef0d5bab3877169b2fb0`). Verified purely inside the Lean 4.36.0 kernel using `decide +kernel`
(zero `sorry`, zero `native_decide`, standard axioms only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace VdWLowerBounds

/-- Red bitmask on `{1, ..., 1801}` (`|R| = 120`) witnessing `W(3, 49) > 1801`.
Bit `i` is `1` iff integer `i + 1` is coloured red (`0`). -/
def red_49_1801 : ℕ := 0x20014000002040100002000400210080000000840000004800000040002000000100000000804000000402420008000000000010a00002000001001100000000402000400040030a000000004000040080000c0000000005000020020004010019000000000821000002010000000080004001000240000000100000210000800000808400000400000000006000000100080000801000010000c08004001200002000200000080004000100042000422000000000010000000000200014008060002000040004000000002001000000002008000d028000000000d00000030001

/-- Kernel verification: `red_49_1801` contains no 3-term arithmetic progression in `{1, ..., 1801}`. -/
theorem noRed_3_49_1801 : noRedAP3 red_49_1801 1801 = true := by
  decide +kernel

/-- Kernel verification: the blue complement of `red_49_1801` contains no 49-term arithmetic
progression in `{1, ..., 1801}`. -/
theorem noBlue_3_49_1801 : noBlueAPK (blueMask red_49_1801 1801) 1801 49 = true := by
  decide +kernel

/-- Zero-loophole avoiding colouring theorem on `{1, ..., 1801}` for `(3, 49)`. -/
theorem existsAvoidColoring_3_49_1801 : ExistsAvoidColoring 1801 49 :=
  existsAvoidColoring_of_bitmask red_49_1801 1801 49 (by decide) noRed_3_49_1801 noBlue_3_49_1801

/-- Refutation of the `good 1801 49` forcing predicate. -/
theorem not_good_3_49_1801 : ¬ good 1801 49 :=
  not_good_of_bitmask red_49_1801 1801 49 (by decide) noRed_3_49_1801 noBlue_3_49_1801

end VdWLowerBounds

namespace Green14

/-- World-record lower bound `W(3, 49) > 1801` (`W(3, 49) >= 1802`). -/
theorem W_3_49_gt_1801_aux : W 3 49 > 1801 :=
  VdWLowerBounds.W_gt_of_bitmask VdWLowerBounds.red_49_1801 1801 49 (by decide)
    VdWLowerBounds.noRed_3_49_1801 VdWLowerBounds.noBlue_3_49_1801

end Green14
