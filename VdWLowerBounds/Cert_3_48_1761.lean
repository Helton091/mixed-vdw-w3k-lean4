module

public import VdWLowerBounds.BitmaskEngine

@[expose] public section

/-!
# Kernel-Verified Lower-Bound Certificate: `W(3, 48) > 1761` (`W(3, 48) >= 1762`)

Establishes the first-ever published lower bound W(3, 48) >= 1762 via an explicit
2-colouring of `{1, ..., 1761}` with `|R| = 118` red elements (`WITNESS_48_1761.txt`,
SHA-256 `9e5277cefa8f3b8504f6e5b587ca02f032c3725b1530187ff1da6b15f978e97d`). Verified purely inside the Lean 4.36.0 kernel using `decide +kernel`
(zero `sorry`, zero `native_decide`, standard axioms only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace VdWLowerBounds

/-- Red bitmask on `{1, ..., 1761}` (`|R| = 118`) witnessing `W(3, 48) > 1761`.
Bit `i` is `1` iff integer `i + 1` is coloured red (`0`). -/
def red_48_1761 : ℕ := 0x20000000028080102100001020000020000400010008000000012000000000020000805010000000800000000200004410900003080001000800240800000040000410000a0010080000000000c20000000610000100000000008000000940000000002000000601080800220010000000400000080000040000000020010004000000400008008000000002100900002080100000000040802000021000040000a0000001010008000020004020404004400000000008002000100000001400060020000010800200000000010000000000242408000000c1210

/-- Kernel verification: `red_48_1761` contains no 3-term arithmetic progression in `{1, ..., 1761}`. -/
theorem noRed_3_48_1761 : noRedAP3 red_48_1761 1761 = true := by
  decide +kernel

/-- Kernel verification: the blue complement of `red_48_1761` contains no 48-term arithmetic
progression in `{1, ..., 1761}`. -/
theorem noBlue_3_48_1761 : noBlueAPK (blueMask red_48_1761 1761) 1761 48 = true := by
  decide +kernel

/-- Zero-loophole avoiding colouring theorem on `{1, ..., 1761}` for `(3, 48)`. -/
theorem existsAvoidColoring_3_48_1761 : ExistsAvoidColoring 1761 48 :=
  existsAvoidColoring_of_bitmask red_48_1761 1761 48 (by decide) noRed_3_48_1761 noBlue_3_48_1761

/-- Refutation of the `good 1761 48` forcing predicate. -/
theorem not_good_3_48_1761 : ¬ good 1761 48 :=
  not_good_of_bitmask red_48_1761 1761 48 (by decide) noRed_3_48_1761 noBlue_3_48_1761

end VdWLowerBounds

namespace Green14

/-- World-record lower bound `W(3, 48) > 1761` (`W(3, 48) >= 1762`). -/
theorem W_3_48_gt_1761_aux : W 3 48 > 1761 :=
  VdWLowerBounds.W_gt_of_bitmask VdWLowerBounds.red_48_1761 1761 48 (by decide)
    VdWLowerBounds.noRed_3_48_1761 VdWLowerBounds.noBlue_3_48_1761

end Green14
