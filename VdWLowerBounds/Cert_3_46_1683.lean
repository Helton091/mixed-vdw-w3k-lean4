module

public import VdWLowerBounds.BitmaskEngine

@[expose] public section

/-!
# Kernel-Verified Lower-Bound Certificate: `W(3, 46) > 1683` (`W(3, 46) >= 1684`)

Establishes the first-ever published lower bound W(3, 46) >= 1684 via an explicit
2-colouring of `{1, ..., 1683}` with `|R| = 108` red elements (`WITNESS_46_1683.txt`,
SHA-256 `3a4de6ca76010b9b4f203275df78406ba94361eb25ee8f43673fee56a12b081d`). Verified purely inside the Lean 4.36.0 kernel using `decide +kernel`
(zero `sorry`, zero `native_decide`, standard axioms only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace VdWLowerBounds

/-- Red bitmask on `{1, ..., 1683}` (`|R| = 108`) witnessing `W(3, 46) > 1683`.
Bit `i` is `1` iff integer `i + 1` is coloured red (`0`). -/
def red_46_1683 : ℕ := 0x800000000018000004208000000020000082100000000001000000010200004040002c000000002000020102000000005a00008400000000c0100000001000000028018000000000200002014000020002000000040000018040008004000010000420808000080000001000000000ca010000005000000020000040000000408000020400000100b0a0000000800010000000000800604000010c0a0000081000000000020004000210004400000001000180000000040000800100200010000210000800000080000000c200000000000

/-- Kernel verification: `red_46_1683` contains no 3-term arithmetic progression in `{1, ..., 1683}`. -/
theorem noRed_3_46_1683 : noRedAP3 red_46_1683 1683 = true := by
  decide +kernel

/-- Kernel verification: the blue complement of `red_46_1683` contains no 46-term arithmetic
progression in `{1, ..., 1683}`. -/
theorem noBlue_3_46_1683 : noBlueAPK (blueMask red_46_1683 1683) 1683 46 = true := by
  decide +kernel

/-- Zero-loophole avoiding colouring theorem on `{1, ..., 1683}` for `(3, 46)`. -/
theorem existsAvoidColoring_3_46_1683 : ExistsAvoidColoring 1683 46 :=
  existsAvoidColoring_of_bitmask red_46_1683 1683 46 (by decide) noRed_3_46_1683 noBlue_3_46_1683

/-- Refutation of the `good 1683 46` forcing predicate. -/
theorem not_good_3_46_1683 : ¬ good 1683 46 :=
  not_good_of_bitmask red_46_1683 1683 46 (by decide) noRed_3_46_1683 noBlue_3_46_1683

end VdWLowerBounds

namespace Green14

/-- World-record lower bound `W(3, 46) > 1683` (`W(3, 46) >= 1684`). -/
theorem W_3_46_gt_1683_aux : W 3 46 > 1683 :=
  VdWLowerBounds.W_gt_of_bitmask VdWLowerBounds.red_46_1683 1683 46 (by decide)
    VdWLowerBounds.noRed_3_46_1683 VdWLowerBounds.noBlue_3_46_1683

end Green14
