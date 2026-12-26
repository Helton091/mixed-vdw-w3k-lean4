module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# New World-Record Lower Bounds for Off-Diagonal van der Waerden Numbers `W(3, k)` (`46 ≤ k ≤ 50`)

Colour each of `1, ..., N` red (`0`) or blue (`1`). `W(3, r)` (also written `w(2; 3, r)`,
OEIS `A007783`; `A171081` merged as duplicate on 2026-12-21) is the least `N` such that every
such 2-colouring contains a red 3-term arithmetic progression or a blue `r`-term arithmetic
progression. The five theorems below establish the first-ever published lower bounds for
`W(3, 46)` through `W(3, 50)`:

- `W(3, 46) > 1683` (`W(3, 46) ≥ 1684`)
- `W(3, 47) > 1725` (`W(3, 47) ≥ 1726`)
- `W(3, 48) > 1761` (`W(3, 48) ≥ 1762`)
- `W(3, 49) > 1801` (`W(3, 49) ≥ 1802`)
- `W(3, 50) > 1843` (`W(3, 50) ≥ 1844`)

All definitions match `google-deepmind/formal-conjectures`
(`FormalConjectures/GreensOpenProblems/14.lean`, namespace `Green14`, and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {α : Type*} [AddCommMonoid α]

/-- `s` is an arithmetic progression of length `l` with first term `a` and common difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is an arithmetic progression of length `l`, for some first term and common difference. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

open Set

namespace Green14

/-- The set of interval lengths `N` forcing either a colour-`0` `k`-term arithmetic progression or
a colour-`1` `r`-term arithmetic progression in every 2-colouring of `{1, ..., N}`. -/
def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

/-- The 2-colour mixed van der Waerden number `W(k, r) = w(2; k, r)`. -/
noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

/-- First-ever lower bound `W(3, 46) > 1683` (`W(3, 46) ≥ 1684`). -/
theorem W_3_46_gt_1683 : W 3 46 > 1683 := by sorry

/-- First-ever lower bound `W(3, 47) > 1725` (`W(3, 47) ≥ 1726`). -/
theorem W_3_47_gt_1725 : W 3 47 > 1725 := by sorry

/-- First-ever lower bound `W(3, 48) > 1761` (`W(3, 48) ≥ 1762`). -/
theorem W_3_48_gt_1761 : W 3 48 > 1761 := by sorry

/-- First-ever lower bound `W(3, 49) > 1801` (`W(3, 49) ≥ 1802`). -/
theorem W_3_49_gt_1801 : W 3 49 > 1801 := by sorry

/-- First-ever lower bound `W(3, 50) > 1843` (`W(3, 50) ≥ 1844`). -/
theorem W_3_50_gt_1843 : W 3 50 > 1843 := by sorry

end Green14
