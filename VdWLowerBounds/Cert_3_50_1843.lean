module

public import VdWLowerBounds.BitmaskEngine

@[expose] public section

/-!
# Kernel-Verified Lower-Bound Certificate: `W(3, 50) > 1843` (`W(3, 50) >= 1844`)

Establishes the first-ever published lower bound W(3, 50) >= 1844 via an explicit
2-colouring of `{1, ..., 1843}` with `|R| = 120` red elements (`WITNESS_50_1843.txt`,
SHA-256 `0350da92f3d1b0e459cd5c886b360281b75ddb9a00ce645a119208b38ea9cfae`). Verified purely inside the Lean 4.36.0 kernel using `decide +kernel`
(zero `sorry`, zero `native_decide`, standard axioms only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace VdWLowerBounds

/-- Red bitmask on `{1, ..., 1843}` (`|R| = 120`) witnessing `W(3, 50) > 1843`.
Bit `i` is `1` iff integer `i + 1` is coloured red (`0`). -/
def red_50_1843 : ℕ := 0x41200800200000000085000080000000010000002200000821400000000108000000204001000200000480000000001100000120000400014004000080000000005009000020000000010042000000000404000000208000008081001000000000c201000000000818000080101000000002020000000400200020000128010400000000200042210000000000020000084000000040800000000400000400100003200000001800000000002000008450000000320000500000005000002000000000003000000804800010000000008001004000080000002000000019808000000140c00

/-- Kernel verification: `red_50_1843` contains no 3-term arithmetic progression in `{1, ..., 1843}`. -/
theorem noRed_3_50_1843 : noRedAP3 red_50_1843 1843 = true := by
  decide +kernel

/-- Kernel verification: the blue complement of `red_50_1843` contains no 50-term arithmetic
progression in `{1, ..., 1843}`. -/
theorem noBlue_3_50_1843 : noBlueAPK (blueMask red_50_1843 1843) 1843 50 = true := by
  decide +kernel

/-- Zero-loophole avoiding colouring theorem on `{1, ..., 1843}` for `(3, 50)`. -/
theorem existsAvoidColoring_3_50_1843 : ExistsAvoidColoring 1843 50 :=
  existsAvoidColoring_of_bitmask red_50_1843 1843 50 (by decide) noRed_3_50_1843 noBlue_3_50_1843

/-- Refutation of the `good 1843 50` forcing predicate. -/
theorem not_good_3_50_1843 : ¬ good 1843 50 :=
  not_good_of_bitmask red_50_1843 1843 50 (by decide) noRed_3_50_1843 noBlue_3_50_1843

end VdWLowerBounds

namespace Green14

/-- World-record lower bound `W(3, 50) > 1843` (`W(3, 50) >= 1844`). -/
theorem W_3_50_gt_1843_aux : W 3 50 > 1843 :=
  VdWLowerBounds.W_gt_of_bitmask VdWLowerBounds.red_50_1843 1843 50 (by decide)
    VdWLowerBounds.noRed_3_50_1843 VdWLowerBounds.noBlue_3_50_1843

end Green14
