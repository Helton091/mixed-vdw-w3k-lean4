module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem T2 (Corrected): Level-1 Lasserre Bernoulli PSD Barrier + Exact SA2 Diagonal Violation

This module formalizes BOTH halves of the audited & corrected Theorem `T2`:

1. **Level-1 Lasserre / Fourier-PSD Bernoulli Barrier**:
   For any finite index type `ι` and real `k > 1`, consider the Bernoulli`(1/k)` moment point
   `x_i = 1 / k`, `Y_{ii} = 1 / k`, `Y_{ij} = 1 / k²` (`i ≠ j`), with Level-1 moment matrix
   `M₁ : Matrix (Option ι) (Option ι) ℝ`:
     `M₁ none none = 1`, `M₁ none (some j) = 1 / k`, `M₁ (some i) none = 1 / k`,
     `M₁ (some i) (some j) = if i = j then 1 / k else 1 / k²`.
   We prove:
   - Exact quadratic form identity (`bernoulli_quadForm_eq`):
     `u ⬝ᵥ (M₁ *ᵥ u) = (u none + (1 / k) * ∑ i, u (some i)) ^ 2 + ((k - 1) / k ^ 2) * ∑ i, (u (some i)) ^ 2`.
   - Strict positive definiteness (`bernoulliMomentMatrix_posDef`): `M₁.PosDef` for all `1 < k`.
   - Feasibility for all degree-1 `k`-AP hitting constraints (`∑ i ∈ P, x_i = 1`), all degree-1
     3-AP exclusion constraints (`∑ i ∈ T, x_i ≤ 2` for `k ≥ 2`), all RLT box inequalities,
     all off-diagonal (`j ∉ P`) Level-2 `k`-AP cuts, and all positive-diagonal (`j ∈ P`, `× x_j`)
     Level-2 `k`-AP cuts, with objective value `∑ i : Fin N, x_i = N / k`.

2. **Exact Level-2 Sherali–Adams Diagonal Negative Violation `(k - 1) / k² > 0`**:
   For any `k`-element set `P : Finset ι` (`P.card = k`, `k ≥ 2`) and any `j ∈ P`, the standard
   Level-2 Sherali–Adams diagonal negative cut `(1 - x_j)(∑_{i ∈ P} x_i - 1) ≥ 0` linearizes
   (using idempotency `Y_{jj} = x_j`) to
     `sa2DiagNegCut x Y P j := (∑ i ∈ P, (x i - Y i j)) - (1 - x j) ≥ 0`.
   We prove:
   - `sa2DiagNegCut_nonneg_of_binary`: this cut is valid (`≥ 0`) for EVERY 0–1 hitting point.
   - `sa2DiagNegCut_bernoulli`: at the Bernoulli`(1/k)` point,
     `sa2DiagNegCut (bernoulliX k) (bernoulliY k) P j = -((k - 1 : ℝ) / (k : ℝ) ^ 2) < 0`
     (exact violation `(k - 1) / k² > 0` for all `k ≥ 2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BernoulliBarrier

open Finset Matrix

/-- First-order Bernoulli`(1/k)` point `x_i = 1 / k`. -/
noncomputable def bernoulliX (ι : Type*) (k : ℝ) : ι → ℝ :=
  fun _ => 1 / k

/-- Second-order Bernoulli`(1/k)` moment matrix `Y_{ii} = 1 / k`, `Y_{ij} = 1 / k²` (`i ≠ j`). -/
noncomputable def bernoulliY {ι : Type*} [DecidableEq ι] (k : ℝ) : ι → ι → ℝ :=
  fun i j => if i = j then 1 / k else 1 / k ^ 2

/-- Level-1 Lasserre moment matrix `M₁ = [[1, xᵀ], [x, Y]]` indexed by `Option ι`. -/
noncomputable def bernoulliMomentMatrix {ι : Type*} [DecidableEq ι] (k : ℝ) :
    Matrix (Option ι) (Option ι) ℝ
  | none, none => 1
  | none, some _ => 1 / k
  | some _, none => 1 / k
  | some i, some j => bernoulliY k i j

/-- `M₁` is symmetric / Hermitian. -/
theorem bernoulliMomentMatrix_isHermitian {ι : Type*} [DecidableEq ι] (k : ℝ) :
    (bernoulliMomentMatrix (ι := ι) k).IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [bernoulliMomentMatrix, bernoulliY, eq_comm]

/-- **Exact Quadratic Form Identity for `M₁`**:
For every `k ≠ 0` and every vector `u : Option ι → ℝ`,
`u ⬝ᵥ (M₁ *ᵥ u) = (u none + (1 / k) * ∑ i, u (some i)) ^ 2 + ((k - 1) / k ^ 2) * ∑ i, (u (some i)) ^ 2`. -/
theorem bernoulli_quadForm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℝ} (hk : k ≠ 0) (u : Option ι → ℝ) :
    u ⬝ᵥ (bernoulliMomentMatrix k *ᵥ u) =
      (u none + (1 / k) * ∑ i : ι, u (some i)) ^ 2 +
        ((k - 1) / k ^ 2) * ∑ i : ι, (u (some i)) ^ 2 := by
  let u₀ : ℝ := u none
  let w : ι → ℝ := fun i => u (some i)
  have hquad :
      u ⬝ᵥ (bernoulliMomentMatrix k *ᵥ u) =
        u₀ ^ 2 + 2 * u₀ * ((1 / k) * ∑ i : ι, w i) +
          ∑ i : ι, w i * ∑ j : ι, bernoulliY k i j * w j := by
    simp only [dotProduct, mulVec, Fintype.sum_option, bernoulliMomentMatrix, u₀, w]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hY :
      ∑ i : ι, w i * ∑ j : ι, bernoulliY k i j * w j =
        (1 / k ^ 2) * (∑ i : ι, w i) ^ 2 + ((k - 1) / k ^ 2) * ∑ i : ι, (w i) ^ 2 := by
    have hinner : ∀ i : ι,
        ∑ j : ι, bernoulliY k i j * w j =
          (1 / k ^ 2) * (∑ j : ι, w j) + ((k - 1) / k ^ 2) * w i := by
      intro i
      have hterm : ∀ j : ι,
          bernoulliY k i j * w j =
            (1 / k ^ 2) * w j + (if i = j then ((k - 1) / k ^ 2) * w j else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp only [bernoulliY, ite_true]
          field_simp [hk]
          ring
        · simp [bernoulliY, hij]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq Finset.univ i]
      simp
    simp_rw [hinner, mul_add]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i : ι, w i * ((1 / k ^ 2) * ∑ j : ι, w j) =
        (1 / k ^ 2) * (∑ i : ι, w i) ^ 2 := by
      rw [← Finset.sum_mul]
      ring
    have h2 : ∑ i : ι, w i * (((k - 1) / k ^ 2) * w i) =
        ((k - 1) / k ^ 2) * ∑ i : ι, (w i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, h2]
  rw [hquad, hY]
  ring

/-- **Theorem T2 Part (i) — Strict Positive Definiteness of Level-1 Lasserre Moment Matrix**:
For every real `k > 1`, the Bernoulli`(1/k)` moment matrix `M₁` is strictly positive definite
(`Matrix.PosDef`) on all of `ℝ^(Option ι)`. -/
theorem bernoulliMomentMatrix_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℝ} (hk : 1 < k) :
    (bernoulliMomentMatrix (ι := ι) k).PosDef := by
  have hk0 : k ≠ 0 := by linarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (bernoulliMomentMatrix_isHermitian k) ?_
  intro u hu
  change 0 < u ⬝ᵥ (bernoulliMomentMatrix k *ᵥ u)
  rw [bernoulli_quadForm_eq hk0 u]
  have hc : 0 < (k - 1) / k ^ 2 := div_pos (by linarith) (sq_pos_of_ne_zero hk0)
  by_cases hw : ∃ i : ι, u (some i) ≠ 0
  · rcases hw with ⟨i₀, hi₀⟩
    have hsum_pos : 0 < ∑ i : ι, (u (some i)) ^ 2 := by
      refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    have h1 : 0 ≤ (u none + (1 / k) * ∑ i : ι, u (some i)) ^ 2 := sq_nonneg _
    have h2 : 0 < ((k - 1) / k ^ 2) * ∑ i : ι, (u (some i)) ^ 2 := mul_pos hc hsum_pos
    linarith
  · push Not at hw
    have hu0 : u none ≠ 0 := by
      intro h0
      apply hu
      funext a
      cases a with
      | none => exact h0
      | some i => exact hw i
    have hsum0 : ∑ i : ι, u (some i) = 0 := Finset.sum_eq_zero fun i _ => hw i
    have hsq0 : ∑ i : ι, (u (some i)) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [hw i]
    rw [hsum0, hsq0]
    simp only [mul_zero, add_zero]
    exact sq_pos_of_ne_zero hu0

/-- Objective value of the Bernoulli`(1/k)` point on `Fin N` is `N / k`. -/
theorem bernoulliX_sum_fin (N : ℕ) (k : ℝ) :
    ∑ i : Fin N, bernoulliX (Fin N) k i = (N : ℝ) / k := by
  simp [bernoulliX, div_eq_mul_inv]

/-- Degree-1 `k`-AP hitting constraint holds with exact equality at `x_i = 1 / k`. -/
theorem bernoulliX_hitting_eq {ι : Type*} {k : ℕ} (hk : 1 ≤ k) (P : Finset ι) (hP : P.card = k) :
    ∑ i ∈ P, bernoulliX ι (k : ℝ) i = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [bernoulliX, hP, hk0]

/-- Degree-1 3-AP exclusion constraint `∑_{i ∈ T} x_i ≤ 2` holds at `x_i = 1 / k` for all `k ≥ 2`. -/
theorem bernoulliX_ap3_le {ι : Type*} {k : ℕ} (hk : 2 ≤ k) (T : Finset ι) (hT : T.card = 3) :
    ∑ i ∈ T, bernoulliX ι (k : ℝ) i ≤ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  simp only [bernoulliX, Finset.sum_const, hT, nsmul_eq_mul]
  rw [mul_one_div, div_le_iff₀ hk_pos]
  norm_num
  linarith

/-- All RLT box inequalities `0 ≤ Y_{ij} ≤ x_i` and `x_i + x_j - Y_{ij} ≤ 1` hold at the
Bernoulli`(1/k)` point for all `k ≥ 1`. -/
theorem bernoulli_rlt_feasible {ι : Type*} [DecidableEq ι] {k : ℝ} (hk : 1 ≤ k) (i j : ι) :
    0 ≤ bernoulliY k i j ∧
      bernoulliY k i j ≤ bernoulliX ι k i ∧
      bernoulliX ι k i + bernoulliX ι k j - bernoulliY k i j ≤ 1 := by
  have hk_pos : 0 < k := by linarith
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_pos hk_pos
  by_cases hij : i = j
  · subst hij
    simp only [bernoulliY, bernoulliX, ite_true]
    refine ⟨div_nonneg zero_le_one hk_pos.le, le_rfl, ?_⟩
    have h1 : 1 / k ≤ 1 := (div_le_one hk_pos).mpr hk
    linarith
  · simp only [bernoulliY, bernoulliX, hij, ite_false]
    refine ⟨div_nonneg zero_le_one hk2_pos.le, ?_, ?_⟩
    · rw [div_le_div_iff₀ hk2_pos hk_pos]
      nlinarith
    · have hsub : 1 - (1 / k + 1 / k - 1 / k ^ 2) = (k - 1) ^ 2 / k ^ 2 := by
        field_simp [hk_pos.ne']
        ring
      have hnonneg : 0 ≤ (k - 1) ^ 2 / k ^ 2 := div_nonneg (sq_nonneg _) hk2_pos.le
      linarith

/-- All Level-2 Sherali–Adams 3-AP exclusion cuts (`× x_j` and `× (1 - x_j)`, for BOTH `j ∈ T`
and `j ∉ T`) hold at the Bernoulli`(1/k)` point for all `k ≥ 2`. -/
theorem bernoulli_sa2_ap3_feasible {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 2 ≤ k)
    (T : Finset ι) (hT : T.card = 3) (j : ι) :
    0 ≤ 2 * bernoulliX ι (k : ℝ) j - ∑ i ∈ T, bernoulliY (k : ℝ) i j ∧
      0 ≤ 2 * (1 - bernoulliX ι (k : ℝ) j) -
        ∑ i ∈ T, (bernoulliX ι (k : ℝ) i - bernoulliY (k : ℝ) i j) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsumX : ∑ i ∈ T, bernoulliX ι (k : ℝ) i = 3 / (k : ℝ) := by
    simp only [bernoulliX, Finset.sum_const, hT, nsmul_eq_mul]
    push_cast
    ring
  by_cases hj : j ∈ T
  · have hsumY : ∑ i ∈ T, bernoulliY (k : ℝ) i j = 1 / (k : ℝ) + 2 / (k : ℝ) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ hj]
      have hterm : ∀ i ∈ T.erase j, bernoulliY (k : ℝ) i j = 1 / (k : ℝ) ^ 2 := by
        intro i hi
        simp [bernoulliY, (Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hj, hT, nsmul_eq_mul]
      simp only [bernoulliY, ite_true]
      norm_num
      ring
    constructor
    · rw [hsumY]
      simp only [bernoulliX]
      have h : 2 * (1 / (k : ℝ)) - (1 / (k : ℝ) + 2 / (k : ℝ) ^ 2) =
          ((k : ℝ) - 2) / (k : ℝ) ^ 2 := by
        field_simp [hk_pos.ne']
        ring
      rw [h]
      exact div_nonneg (by linarith) hk2_pos.le
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [bernoulliX]
      have h : 2 * (1 - 1 / (k : ℝ)) - (3 / (k : ℝ) - (1 / (k : ℝ) + 2 / (k : ℝ) ^ 2)) =
          2 * ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2 := by
        field_simp [hk_pos.ne']
        ring
      rw [h]
      exact div_nonneg (by nlinarith) hk2_pos.le
  · have hsumY : ∑ i ∈ T, bernoulliY (k : ℝ) i j = 3 / (k : ℝ) ^ 2 := by
      have hterm : ∀ i ∈ T, bernoulliY (k : ℝ) i j = 1 / (k : ℝ) ^ 2 := by
        intro i hi
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [bernoulliY, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hT, nsmul_eq_mul]
      push_cast
      ring
    constructor
    · rw [hsumY]
      simp only [bernoulliX]
      have h : 2 * (1 / (k : ℝ)) - 3 / (k : ℝ) ^ 2 = (2 * (k : ℝ) - 3) / (k : ℝ) ^ 2 := by
        field_simp [hk_pos.ne']
      rw [h]
      exact div_nonneg (by linarith) hk2_pos.le
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [bernoulliX]
      have h : 2 * (1 - 1 / (k : ℝ)) - (3 / (k : ℝ) - 3 / (k : ℝ) ^ 2) =
          ((k : ℝ) - 1) * (2 * (k : ℝ) - 3) / (k : ℝ) ^ 2 := by
        field_simp [hk_pos.ne']
      rw [h]
      exact div_nonneg (by nlinarith) hk2_pos.le

/-- Off-diagonal (`j ∉ P`) Level-2 Sherali–Adams positive hitting cut `∑_{i ∈ P} Y_{ij} - x_j`
vanishes identically (`= 0 ≥ 0`) at the Bernoulli`(1/k)` point. -/
theorem sa2_offDiag_pos_bernoulli {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (P : Finset ι) (hP : P.card = k) {j : ι} (hj : j ∉ P) :
    (∑ i ∈ P, bernoulliY (k : ℝ) i j) - bernoulliX ι (k : ℝ) j = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i ∈ P, bernoulliY (k : ℝ) i j = 1 / (k : ℝ) ^ 2 := by
    intro i hi
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [bernoulliY, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hP, nsmul_eq_mul]
  simp only [bernoulliX]
  field_simp [hk0]
  ring

/-- Off-diagonal (`j ∉ P`) Level-2 Sherali–Adams negative hitting cut
`∑_{i ∈ P} (x_i - Y_{ij}) - (1 - x_j)` vanishes identically (`= 0 ≥ 0`) at Bernoulli`(1/k)`. -/
theorem sa2_offDiag_neg_bernoulli {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (P : Finset ι) (hP : P.card = k) {j : ι} (hj : j ∉ P) :
    (∑ i ∈ P, (bernoulliX ι (k : ℝ) i - bernoulliY (k : ℝ) i j)) -
      (1 - bernoulliX ι (k : ℝ) j) = 0 := by
  rw [Finset.sum_sub_distrib, bernoulliX_hitting_eq hk P hP]
  have hoff := sa2_offDiag_pos_bernoulli hk P hP hj
  linarith

/-- Positive-diagonal (`j ∈ P`, multiplied by `x_j`) Level-2 hitting cut
`∑_{i ∈ P} Y_{ij} - x_j` equals `(k - 1) / k² > 0` at Bernoulli`(1/k)`. -/
theorem sa2_diag_pos_bernoulli {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (P : Finset ι) (hP : P.card = k) {j : ι} (hj : j ∈ P) :
    (∑ i ∈ P, bernoulliY (k : ℝ) i j) - bernoulliX ι (k : ℝ) j =
      ((k : ℝ) - 1) / (k : ℝ) ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hj]
  have hterm : ∀ i ∈ P.erase j, bernoulliY (k : ℝ) i j = 1 / (k : ℝ) ^ 2 := by
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [bernoulliY, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hj, hP, nsmul_eq_mul]
  simp only [bernoulliY, bernoulliX, ite_true]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
  rw [hcast]
  field_simp [hk0]
  ring

/-- Linearized Level-2 Sherali–Adams diagonal negative hitting cut for `j ∈ P`:
`(1 - x_j)(∑_{i ∈ P} x_i - 1) = ∑_{i ∈ P} (x_i - Y_{ij}) - (1 - x_j) ≥ 0`. -/
def sa2DiagNegCut {ι : Type*} (x : ι → ℝ) (Y : ι → ι → ℝ) (P : Finset ι) (j : ι) : ℝ :=
  (∑ i ∈ P, (x i - Y i j)) - (1 - x j)

/-- Soundness of `sa2DiagNegCut`: for EVERY 0–1 integer hitting vector `x` with `Y i j = x i * x j`
and `1 ≤ ∑ i ∈ P, x i`, we have `0 ≤ sa2DiagNegCut x Y P j`. -/
theorem sa2DiagNegCut_nonneg_of_binary {ι : Type*} (x : ι → ℝ) (Y : ι → ι → ℝ)
    (P : Finset ι) (j : ι)
    (hbin : x j = 0 ∨ x j = 1)
    (hY : ∀ i ∈ P, Y i j = x i * x j)
    (hHit : 1 ≤ ∑ i ∈ P, x i) :
    0 ≤ sa2DiagNegCut x Y P j := by
  have hfactor : sa2DiagNegCut x Y P j = (1 - x j) * ((∑ i ∈ P, x i) - 1) := by
    unfold sa2DiagNegCut
    have hterm : ∀ i ∈ P, x i - Y i j = (1 - x j) * x i := by
      intro i hi
      rw [hY i hi]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  rw [hfactor]
  rcases hbin with h0 | h1
  · rw [h0]; linarith
  · rw [h1]; norm_num

/-- **Theorem T2 Part (ii) — Exact Diagonal Negative SA2 Violation Identity**:
At the Bernoulli`(1/k)` point, for any `k`-element set `P` (`k ≥ 1`) and any `j ∈ P`,
the diagonal negative Level-2 Sherali–Adams cut evaluates to exactly `-((k - 1) / k²)`. -/
theorem sa2DiagNegCut_bernoulli {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (P : Finset ι) (hP : P.card = k) {j : ι} (hj : j ∈ P) :
    sa2DiagNegCut (bernoulliX ι (k : ℝ)) (bernoulliY (k : ℝ)) P j =
      -(((k : ℝ) - 1) / (k : ℝ) ^ 2) := by
  unfold sa2DiagNegCut
  rw [Finset.sum_sub_distrib, bernoulliX_hitting_eq hk P hP]
  have hpos := sa2_diag_pos_bernoulli hk P hP hj
  linarith

/-- **Strict Violation Corollary**:
For every `k ≥ 2`, `P.card = k`, and `j ∈ P`, the Bernoulli`(1/k)` point strictly violates
the valid Level-2 Sherali–Adams diagonal negative cut by exact deficit `(k - 1) / k² > 0`. -/
theorem sa2DiagNegCut_bernoulli_neg {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 2 ≤ k)
    (P : Finset ι) (hP : P.card = k) {j : ι} (hj : j ∈ P) :
    sa2DiagNegCut (bernoulliX ι (k : ℝ)) (bernoulliY (k : ℝ)) P j < 0 := by
  rw [sa2DiagNegCut_bernoulli (by omega) P hP hj]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hpos : 0 < ((k : ℝ) - 1) / (k : ℝ) ^ 2 :=
    div_pos (by linarith) (sq_pos_of_pos hk_pos)
  linarith

end BernoulliBarrier
