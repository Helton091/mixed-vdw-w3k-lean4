module

public import Solution
public import VdWTheory

@[expose] public section

/-!
# Top-Level Theorem Index (`Results.lean`)

Single-entry index per `OurGoldbachProofs/math-repository-standard`, exposing:

## Part I — World-Record Off-Diagonal van der Waerden Lower Bounds (`Solution` / `VdWLowerBounds`)
- `Green14.W_3_46_gt_1683` : `Green14.W 3 46 > 1683` (`W(3, 46) ≥ 1684`, `|R| = 108`)
- `Green14.W_3_47_gt_1725` : `Green14.W 3 47 > 1725` (`W(3, 47) ≥ 1726`, `|R| = 112`)
- `Green14.W_3_48_gt_1761` : `Green14.W 3 48 > 1761` (`W(3, 48) ≥ 1762`, `|R| = 118`)
- `Green14.W_3_49_gt_1801` : `Green14.W 3 49 > 1801` (`W(3, 49) ≥ 1802`, `|R| = 120`)
- `Green14.W_3_50_gt_1843` : `Green14.W 3 50 > 1843` (`W(3, 50) ≥ 1844`, `|R| = 120`)

Plus explicit zero-loophole avoiding-colouring theorems `VdWLowerBounds.existsAvoidColoring_3_*`,
`VdWLowerBounds.not_good_3_*`, and equivalence theorems bridging `Green14.W`,
`VdWLowerBounds.IsVanDerWaerdenForcing`, `VdWLowerBounds.good`, and
`VdWLowerBounds.ExistsAvoidColoring`.

## Part II — Audited Reusable Structural & Barrier Theory (`VdWTheory`, 53 Public Theorems)
- `VdWTheory.DirichletHittingGap` (`T3`: 11 theorems)
- `VdWTheory.TwistedFiberProduct` (`T4` Part 2a: 10 theorems)
- `VdWTheory.BernoulliBarrier` (`T2`: 14 theorems)
- `VdWTheory.SA2PSDBarrier` (`T2-EXT`: 18 theorems)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MixedVdWResults

/-- Summary conjunction of all five first-ever world-record lower bounds `W(3, 46..50)`. -/
theorem world_records_W_3_46_to_50 :
    Green14.W 3 46 ≥ 1684 ∧
    Green14.W 3 47 ≥ 1726 ∧
    Green14.W 3 48 ≥ 1762 ∧
    Green14.W 3 49 ≥ 1802 ∧
    Green14.W 3 50 ≥ 1844 :=
  ⟨Green14.W_3_46_gt_1683,
   Green14.W_3_47_gt_1725,
   Green14.W_3_48_gt_1761,
   Green14.W_3_49_gt_1801,
   Green14.W_3_50_gt_1843⟩

end MixedVdWResults
