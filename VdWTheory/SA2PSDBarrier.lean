module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem T2-EXT: Exact Closed-Form Barrier for TRUE SA2 and TRUE SA2 + Lasserre-1 PSD

This module formalizes the closed-form barrier theorem **`T2-EXT`** (extending `BernoulliBarrier.lean`):
while TRUE Level-2 Sherali–Adams (including diagonal negative cuts `(1 - x_j)(∑_{i ∈ P} x_i - 1) ≥ 0`)
breaks the `N / k` Bernoulli barrier, it STILL admits exact uniform feasible solutions capping
`min |R|` even when fortified with Lasserre-1 PSD (`M₁ ⪰ 0`) and Level-1/Level-2 `r_3(L)` packing cuts:

1. **TRUE Level-2 Sherali–Adams Point** (`k ≥ 3`, `N ≥ k`):
   `p_k = k / (k² - k + 1)`, `q_k = 1 / (k² - k + 1)` satisfies ALL RLT inequalities,
   ALL Level-1 & Level-2 `k`-AP hitting cuts (including the diagonal negative cuts `j ∈ P` with
   exact equality `0`), ALL Level-1 & Level-2 3-AP exclusion cuts, and ALL Level-1 & Level-2
   packing cuts `∑_{i ∈ Q} x_i ≤ r` (under exact explicit threshold hypotheses on `(|Q|, r)`),
   with total mass `∑_{i : Fin N} x_i = k * N / (k² - k + 1)`.

2. **TRUE Level-2 SA2 + Lasserre-1 PSD Point** (`k ≥ 3`, `N ≥ k² - k + 1`):
   `p = (N - 1) / ((k - 1) * N)`, `q = (N - k) / ((k - 1)² * N)` satisfies ALL of the above
   constraints **AND** exact positive semidefiniteness `M₁.PosSemidef` via the centered-variance
   identity
     `u ⬝ᵥ (M₁ *ᵥ u) = (u none + p * S)² + (p - q) * ∑ i, (u (some i) - S / N)² ≥ 0`
   (with exact nonzero null vector `λ₁ = 0` at `u none = -(N - 1)/(k - 1), u (some i) = 1`),
   capping `min |R| ≤ (N - 1) / (k - 1)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SA2PSDBarrier

open Finset Matrix

/-- Uniform first-order moment vector `x_i = p`. -/
def uniformX (ι : Type*) (p : ℝ) : ι → ℝ :=
  fun _ => p

/-- Uniform second-order moment matrix `Y_{ii} = p`, `Y_{ij} = q` (`i ≠ j`). -/
def uniformY {ι : Type*} [DecidableEq ι] (p q : ℝ) : ι → ι → ℝ :=
  fun i j => if i = j then p else q

/-- Level-1 Lasserre moment matrix `M₁(p, q) = [[1, p·1ᵀ], [p·1, Y(p, q)]]` indexed by `Option ι`. -/
def uniformMomentMatrix {ι : Type*} [DecidableEq ι] (p q : ℝ) :
    Matrix (Option ι) (Option ι) ℝ
  | none, none => 1
  | none, some _ => p
  | some _, none => p
  | some i, some j => uniformY p q i j

/-- `M₁(p, q)` is symmetric / Hermitian. -/
theorem uniformMomentMatrix_isHermitian {ι : Type*} [DecidableEq ι] (p q : ℝ) :
    (uniformMomentMatrix (ι := ι) p q).IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [uniformMomentMatrix, uniformY, eq_comm]

/-- **General Quadratic Form Identity for `M₁(p, q)`**:
`u ⬝ᵥ (M₁(p, q) *ᵥ u) = (u none + p * S)² + (p - q) * ∑ w_i² + (q - p²) * S²`,
where `S = ∑ i, u (some i)`. -/
theorem uniform_quadForm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ℝ) (u : Option ι → ℝ) :
    u ⬝ᵥ (uniformMomentMatrix p q *ᵥ u) =
      (u none + p * ∑ i : ι, u (some i)) ^ 2 +
        (p - q) * (∑ i : ι, (u (some i)) ^ 2) +
        (q - p ^ 2) * (∑ i : ι, u (some i)) ^ 2 := by
  let u₀ : ℝ := u none
  let w : ι → ℝ := fun i => u (some i)
  have hquad :
      u ⬝ᵥ (uniformMomentMatrix p q *ᵥ u) =
        u₀ ^ 2 + 2 * u₀ * (p * ∑ i : ι, w i) +
          ∑ i : ι, w i * ∑ j : ι, uniformY p q i j * w j := by
    simp only [dotProduct, mulVec, Fintype.sum_option, uniformMomentMatrix, u₀, w]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hY :
      ∑ i : ι, w i * ∑ j : ι, uniformY p q i j * w j =
        q * (∑ i : ι, w i) ^ 2 + (p - q) * ∑ i : ι, (w i) ^ 2 := by
    have hinner : ∀ i : ι,
        ∑ j : ι, uniformY p q i j * w j = q * (∑ j : ι, w j) + (p - q) * w i := by
      intro i
      have hterm : ∀ j : ι,
          uniformY p q i j * w j = q * w j + (if i = j then (p - q) * w j else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp only [uniformY, ite_true]
          ring
        · simp [uniformY, hij]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq Finset.univ i]
      simp
    simp_rw [hinner, mul_add]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i : ι, w i * (q * ∑ j : ι, w j) = q * (∑ i : ι, w i) ^ 2 := by
      rw [← Finset.sum_mul]
      ring
    have h2 : ∑ i : ι, w i * ((p - q) * w i) = (p - q) * ∑ i : ι, (w i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, h2]
  rw [hquad, hY]
  ring

/-- Centered sum-of-squares identity on any nonempty finite index set of size `N`. -/
private theorem sum_centered_sq {ι : Type*} [Fintype ι] {N : ℕ}
    (hcard : Fintype.card ι = N) (hN : 1 ≤ N) (w : ι → ℝ) :
    ∑ i : ι, (w i - (∑ j : ι, w j) / (N : ℝ)) ^ 2 =
      (∑ i : ι, (w i) ^ 2) - (∑ i : ι, w i) ^ 2 / (N : ℝ) := by
  set S : ℝ := ∑ j : ι, w j
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i : ι,
      (w i - S / (N : ℝ)) ^ 2 = (w i) ^ 2 - 2 * (S / (N : ℝ)) * w i + (S / (N : ℝ)) ^ 2 := by
    intro i; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, hcard, nsmul_eq_mul]
  change (∑ i : ι, (w i) ^ 2) - 2 * (S / (N : ℝ)) * S + (N : ℝ) * (S / (N : ℝ)) ^ 2 =
    (∑ i : ι, (w i) ^ 2) - S ^ 2 / (N : ℝ)
  field_simp [hN0]
  ring

/-! ### Part 1: Closed-Form TRUE SA2 Barrier Point `(p_k, q_k)` -/

/-- Closed-form TRUE SA2 first-order coordinate `p_k = k / (k² - k + 1)`. -/
noncomputable def sa2P (k : ℕ) : ℝ :=
  (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)

/-- Closed-form TRUE SA2 off-diagonal second-order coordinate `q_k = 1 / (k² - k + 1)`. -/
noncomputable def sa2Q (k : ℕ) : ℝ :=
  1 / ((k : ℝ) ^ 2 - (k : ℝ) + 1)

private lemma denom_pos {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < (k : ℝ) ^ 2 - (k : ℝ) + 1 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- Objective value of the TRUE SA2 point on `Fin N` is `k * N / (k² - k + 1)`. -/
theorem sa2_objective_fin (N k : ℕ) :
    ∑ i : Fin N, uniformX (Fin N) (sa2P k) i =
      (k : ℝ) * (N : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
  simp [uniformX, sa2P]
  ring

/-- All RLT box inequalities hold at `(p_k, q_k)` for all `k ≥ 2`. -/
theorem sa2_rlt_feasible {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 2 ≤ k) (i j : ι) :
    0 ≤ uniformY (sa2P k) (sa2Q k) i j ∧
      uniformY (sa2P k) (sa2Q k) i j ≤ uniformX ι (sa2P k) i ∧
      uniformX ι (sa2P k) i + uniformX ι (sa2P k) j - uniformY (sa2P k) (sa2Q k) i j ≤ 1 := by
  have hD : (0 : ℝ) < (k : ℝ) ^ 2 - (k : ℝ) + 1 := denom_pos (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases hij : i = j
  · subst hij
    simp only [uniformY, uniformX, ite_true, sa2P]
    refine ⟨div_nonneg (by linarith) hD.le, le_rfl, ?_⟩
    have h1 : (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) ≤ 1 := (div_le_one hD).mpr (by nlinarith)
    linarith
  · simp only [uniformY, uniformX, hij, ite_false, sa2P, sa2Q]
    refine ⟨div_nonneg zero_le_one hD.le, ?_, ?_⟩
    · exact div_le_div_of_nonneg_right (by linarith) hD.le
    · have hsub :
          1 - ((k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) +
            (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) -
            1 / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) =
            ((k : ℝ) - 1) * ((k : ℝ) - 2) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
        rw [eq_div_iff hD.ne', sub_mul, sub_mul, add_mul,
          div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne']
        ring
      have hnn : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) :=
        div_nonneg (by nlinarith) hD.le
      linarith

/-- **Theorem T2-EXT Part 1a — ALL Level-1 & Level-2 `k`-AP Hitting Cuts at `(p_k, q_k)`**:
For every `k ≥ 1`, every `k`-element set `P`, and every `j : ι`:
(1) L1 hitting `∑_{i ∈ P} x_i ≥ 1`,
(2) L2 positive `∑_{i ∈ P} Y_{ij} - x_j ≥ 0` (exact `= 0` when `j ∉ P`),
(3) L2 negative `∑_{i ∈ P} (x_i - Y_{ij}) - (1 - x_j) ≥ 0` (exact `= 0` when `j ∈ P`!). -/
theorem sa2_kAP_all_feasible {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (P : Finset ι) (hP : P.card = k) (j : ι) :
    1 ≤ ∑ i ∈ P, uniformX ι (sa2P k) i ∧
      0 ≤ (∑ i ∈ P, uniformY (sa2P k) (sa2Q k) i j) - uniformX ι (sa2P k) j ∧
      0 ≤ (∑ i ∈ P, (uniformX ι (sa2P k) i - uniformY (sa2P k) (sa2Q k) i j)) -
        (1 - uniformX ι (sa2P k) j) := by
  have hD : (0 : ℝ) < (k : ℝ) ^ 2 - (k : ℝ) + 1 := denom_pos hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsumX : ∑ i ∈ P, uniformX ι (sa2P k) i = (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
    simp only [uniformX, Finset.sum_const, hP, nsmul_eq_mul, sa2P]
    ring
  have hL1 : 1 ≤ ∑ i ∈ P, uniformX ι (sa2P k) i := by
    rw [hsumX, one_le_div hD]
    linarith
  refine ⟨hL1, ?_⟩
  by_cases hj : j ∈ P
  · have hsumY :
        ∑ i ∈ P, uniformY (sa2P k) (sa2Q k) i j =
          ((k : ℝ) + ((k : ℝ) - 1)) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
      rw [← Finset.add_sum_erase _ _ hj]
      have hterm : ∀ i ∈ P.erase j, uniformY (sa2P k) (sa2Q k) i j = sa2Q k := by
        intro i hi
        simp [uniformY, (Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hj, hP,
        nsmul_eq_mul, Nat.cast_sub hk]
      simp only [uniformY, ite_true, sa2P, sa2Q]
      push_cast
      ring
    constructor
    · rw [hsumY]
      simp only [uniformX, sa2P]
      have h : ((k : ℝ) + ((k : ℝ) - 1)) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) -
          (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) =
          ((k : ℝ) - 1) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by ring
      rw [h]
      exact div_nonneg (by linarith) hD.le
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [uniformX, sa2P]
      have h : (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - (k : ℝ) + 1) -
          ((k : ℝ) + ((k : ℝ) - 1)) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) -
          (1 - (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) = 0 := by
        field_simp [hD.ne']
        ring
      linarith
  · have hsumY : ∑ i ∈ P, uniformY (sa2P k) (sa2Q k) i j =
        (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
      have hterm : ∀ i ∈ P, uniformY (sa2P k) (sa2Q k) i j = sa2Q k := by
        intro i hi
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [uniformY, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hP, nsmul_eq_mul, sa2Q]
      ring
    constructor
    · rw [hsumY]
      simp only [uniformX, sa2P, sub_self, le_refl]
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [uniformX, sa2P]
      have h : (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - (k : ℝ) + 1) -
          (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) -
          (1 - (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) =
          ((k : ℝ) - 1) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
        field_simp [hD.ne']
        ring
      rw [h]
      exact div_nonneg (by linarith) hD.le

/-- **Theorem T2-EXT Part 1b — ALL Level-1 & Level-2 3-AP Exclusion Cuts at `(p_k, q_k)`**:
Holds for every `k ≥ 3`, every 3-element set `T`, and every `j : ι`. -/
theorem sa2_ap3_all_feasible {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 3 ≤ k)
    (T : Finset ι) (hT : T.card = 3) (j : ι) :
    ∑ i ∈ T, uniformX ι (sa2P k) i ≤ 2 ∧
      0 ≤ 2 * uniformX ι (sa2P k) j - ∑ i ∈ T, uniformY (sa2P k) (sa2Q k) i j ∧
      0 ≤ 2 * (1 - uniformX ι (sa2P k) j) -
        ∑ i ∈ T, (uniformX ι (sa2P k) i - uniformY (sa2P k) (sa2Q k) i j) := by
  have hD : (0 : ℝ) < (k : ℝ) ^ 2 - (k : ℝ) + 1 := denom_pos (by omega)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsumX : ∑ i ∈ T, uniformX ι (sa2P k) i = 3 * (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
    simp only [uniformX, Finset.sum_const, hT, nsmul_eq_mul, sa2P]
    push_cast
    ring
  have hL1 : ∑ i ∈ T, uniformX ι (sa2P k) i ≤ 2 := by
    rw [hsumX, div_le_iff₀ hD]
    nlinarith
  refine ⟨hL1, ?_⟩
  by_cases hj : j ∈ T
  · have hsumY : ∑ i ∈ T, uniformY (sa2P k) (sa2Q k) i j =
        ((k : ℝ) + 2) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
      rw [← Finset.add_sum_erase _ _ hj]
      have hterm : ∀ i ∈ T.erase j, uniformY (sa2P k) (sa2Q k) i j = sa2Q k := by
        intro i hi
        simp [uniformY, (Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hj, hT, nsmul_eq_mul]
      simp only [uniformY, ite_true, sa2P, sa2Q]
      norm_num
      ring
    constructor
    · rw [hsumY]
      simp only [uniformX, sa2P]
      have h : 2 * ((k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) -
          ((k : ℝ) + 2) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) =
          ((k : ℝ) - 2) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by ring
      rw [h]
      exact div_nonneg (by linarith) hD.le
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [uniformX, sa2P]
      have h : 2 * (1 - (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) -
          (3 * (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) -
            ((k : ℝ) + 2) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) =
          2 * ((k : ℝ) - 1) * ((k : ℝ) - 2) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
        rw [eq_div_iff hD.ne', sub_mul, mul_assoc, sub_mul, sub_mul,
          div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne']
        ring
      rw [h]
      exact div_nonneg (by nlinarith) hD.le
  · have hsumY : ∑ i ∈ T, uniformY (sa2P k) (sa2Q k) i j =
        3 / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
      have hterm : ∀ i ∈ T, uniformY (sa2P k) (sa2Q k) i j = sa2Q k := by
        intro i hi
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [uniformY, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hT, nsmul_eq_mul, sa2Q]
      push_cast
      ring
    constructor
    · rw [hsumY]
      simp only [uniformX, sa2P]
      have h : 2 * ((k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) -
          3 / ((k : ℝ) ^ 2 - (k : ℝ) + 1) =
          (2 * (k : ℝ) - 3) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by ring
      rw [h]
      exact div_nonneg (by linarith) hD.le
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [uniformX, sa2P]
      have h : 2 * (1 - (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) -
          (3 * (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) -
            3 / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) =
          ((k : ℝ) - 1) * (2 * (k : ℝ) - 5) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
        rw [eq_div_iff hD.ne', sub_mul, mul_assoc, sub_mul, sub_mul,
          div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne']
        ring
      rw [h]
      exact div_nonneg (by nlinarith) hD.le

/-- **Theorem T2-EXT Part 1c — Level-1 & Level-2 Packing (`r_3(L)`) Cuts at `(p_k, q_k)`**:
For any subset `Q` of size `L` and packing cap `r : ℝ`:
- L1 holds iff `L * p_k ≤ r`,
- In-interval L2 (`j ∈ Q`, both `× x_j` and `× (1 - x_j)`) holds iff `L - 1 ≤ k * (r - 1)` and
  `L - 1 ≤ r * (k - 1)`,
- Off-interval L2 (`j ∉ Q`, both `× x_j` and `× (1 - x_j)`) holds whenever `L ≤ r * (k - 1)`
  (and `0 ≤ r`). -/
theorem sa2_packing_feasible {ι : Type*} [DecidableEq ι] {k L : ℕ} {r : ℝ}
    (hk : 1 ≤ k) (Q : Finset ι) (hQ : Q.card = L) (j : ι)
    (hL1 : (L : ℝ) * sa2P k ≤ r)
    (hin_pos : (L : ℝ) - 1 ≤ (k : ℝ) * (r - 1))
    (hoff : (L : ℝ) ≤ r * ((k : ℝ) - 1)) (hr0 : 0 ≤ r) :
    ∑ i ∈ Q, uniformX ι (sa2P k) i ≤ r ∧
      0 ≤ r * uniformX ι (sa2P k) j - ∑ i ∈ Q, uniformY (sa2P k) (sa2Q k) i j ∧
      0 ≤ r * (1 - uniformX ι (sa2P k) j) -
        ∑ i ∈ Q, (uniformX ι (sa2P k) i - uniformY (sa2P k) (sa2Q k) i j) := by
  have hD : (0 : ℝ) < (k : ℝ) ^ 2 - (k : ℝ) + 1 := denom_pos hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsumX : ∑ i ∈ Q, uniformX ι (sa2P k) i = (L : ℝ) * sa2P k := by
    simp [uniformX, hQ]
  refine ⟨by rwa [hsumX], ?_⟩
  by_cases hj : j ∈ Q
  · have hL_pos : 1 ≤ L := by
      have hne : Q.Nonempty := ⟨j, hj⟩
      have := hne.card_pos
      omega
    have hsumY : ∑ i ∈ Q, uniformY (sa2P k) (sa2Q k) i j =
        sa2P k + ((L : ℝ) - 1) * sa2Q k := by
      rw [← Finset.add_sum_erase _ _ hj]
      have hterm : ∀ i ∈ Q.erase j, uniformY (sa2P k) (sa2Q k) i j = sa2Q k := by
        intro i hi
        simp [uniformY, (Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hj, hQ,
        nsmul_eq_mul, Nat.cast_sub hL_pos]
      simp only [uniformY, ite_true]
      push_cast
      ring
    constructor
    · rw [hsumY]
      simp only [uniformX, sa2P, sa2Q]
      have h : r * ((k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) -
          ((k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) +
            ((L : ℝ) - 1) * (1 / ((k : ℝ) ^ 2 - (k : ℝ) + 1))) =
          ((k : ℝ) * (r - 1) - ((L : ℝ) - 1)) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by ring
      rw [h]
      exact div_nonneg (by linarith) hD.le
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [uniformX, sa2P, sa2Q]
      have h : r * (1 - (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) -
          ((L : ℝ) * ((k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) -
            ((k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) +
              ((L : ℝ) - 1) * (1 / ((k : ℝ) ^ 2 - (k : ℝ) + 1)))) =
          ((k : ℝ) - 1) * (r * ((k : ℝ) - 1) - ((L : ℝ) - 1)) /
            ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
        field_simp [hD.ne']
        ring
      rw [h]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hD.le
  · have hsumY : ∑ i ∈ Q, uniformY (sa2P k) (sa2Q k) i j = (L : ℝ) * sa2Q k := by
      have hterm : ∀ i ∈ Q, uniformY (sa2P k) (sa2Q k) i j = sa2Q k := by
        intro i hi
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [uniformY, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hQ, nsmul_eq_mul]
    constructor
    · rw [hsumY]
      simp only [uniformX, sa2P, sa2Q]
      have h : r * ((k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) -
          (L : ℝ) * (1 / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) =
          (r * (k : ℝ) - (L : ℝ)) / ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by ring
      rw [h]
      exact div_nonneg (by nlinarith) hD.le
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [uniformX, sa2P, sa2Q]
      have h : r * (1 - (k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) -
          ((L : ℝ) * ((k : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ) + 1)) -
            (L : ℝ) * (1 / ((k : ℝ) ^ 2 - (k : ℝ) + 1))) =
          ((k : ℝ) - 1) * (r * ((k : ℝ) - 1) - (L : ℝ)) /
            ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by
        field_simp [hD.ne']
        ring
      rw [h]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hD.le

/-! ### Part 2: Closed-Form TRUE SA2 + Lasserre-1 PSD Barrier Point `(p, q)` -/

/-- Closed-form TRUE SA2 + PSD first-order coordinate `p = (N - 1) / ((k - 1) * N)`. -/
noncomputable def sa2psdP (N k : ℕ) : ℝ :=
  ((N : ℝ) - 1) / (((k : ℝ) - 1) * (N : ℝ))

/-- Closed-form TRUE SA2 + PSD off-diagonal coordinate `q = (N - k) / ((k - 1)² * N)`. -/
noncomputable def sa2psdQ (N k : ℕ) : ℝ :=
  ((N : ℝ) - (k : ℝ)) / (((k : ℝ) - 1) ^ 2 * (N : ℝ))

/-- Objective value of the TRUE SA2 + PSD point on `Fin N` is `(N - 1) / (k - 1)`. -/
theorem sa2psd_objective_fin {N k : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin N, uniformX (Fin N) (sa2psdP N k) i = ((N : ℝ) - 1) / ((k : ℝ) - 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [uniformX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sa2psdP]
  field_simp [hN0]

/-- Key algebraic identity: `p - q = ((k - 2) * N + 1) / ((k - 1)² * N)`. -/
theorem sa2psd_p_sub_q {N k : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    sa2psdP N k - sa2psdQ N k =
      (((k : ℝ) - 2) * (N : ℝ) + 1) / (((k : ℝ) - 1) ^ 2 * (N : ℝ)) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold sa2psdP sa2psdQ
  field_simp [hk1, hN0]
  ring

/-- Key Schur-complement identity: `q - p² = -(p - q) / N` (exact zero eigenvalue `λ₁ ≡ 0`). -/
theorem sa2psd_schur_zero {N k : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    sa2psdQ N k - (sa2psdP N k) ^ 2 = -(sa2psdP N k - sa2psdQ N k) / (N : ℝ) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold sa2psdP sa2psdQ
  field_simp [hk1, hN0]
  ring

/-- Key diagonal-negative identity: `1 - p = (k - 1) * (p - q)`. -/
theorem sa2psd_one_sub_p {N k : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    1 - sa2psdP N k = ((k : ℝ) - 1) * (sa2psdP N k - sa2psdQ N k) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold sa2psdP sa2psdQ
  field_simp [hk1, hN0]
  ring

/-- **Exact Centered-Variance Quadratic Form Identity for `M₁(sa2psdP, sa2psdQ)`**:
`u ⬝ᵥ (M₁ *ᵥ u) = (u none + p * S)² + (p - q) * ∑ i, (u (some i) - S / N)²`. -/
theorem sa2psd_quadForm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N k : ℕ} (hcard : Fintype.card ι = N) (hk : 2 ≤ k) (hN : 1 ≤ N) (u : Option ι → ℝ) :
    u ⬝ᵥ (uniformMomentMatrix (sa2psdP N k) (sa2psdQ N k) *ᵥ u) =
      (u none + sa2psdP N k * ∑ i : ι, u (some i)) ^ 2 +
        (sa2psdP N k - sa2psdQ N k) *
          ∑ i : ι, (u (some i) - (∑ j : ι, u (some j)) / (N : ℝ)) ^ 2 := by
  rw [uniform_quadForm_eq, sa2psd_schur_zero hk hN, sum_centered_sq hcard hN]
  ring

/-- **Theorem T2-EXT Part 2a — Exact Positive Semidefiniteness (`Matrix.PosSemidef`)**:
For every `k ≥ 2` and `N = Fintype.card ι ≥ 1`, `M₁(sa2psdP N k, sa2psdQ N k)` is positive
semidefinite on all of `ℝ^(Option ι)`. -/
theorem sa2psd_momentMatrix_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N k : ℕ} (hcard : Fintype.card ι = N) (hk : 2 ≤ k) (hN : 1 ≤ N) :
    (uniformMomentMatrix (ι := ι) (sa2psdP N k) (sa2psdQ N k)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (uniformMomentMatrix_isHermitian _ _) ?_
  intro u
  change 0 ≤ u ⬝ᵥ (uniformMomentMatrix (sa2psdP N k) (sa2psdQ N k) *ᵥ u)
  rw [sa2psd_quadForm_eq hcard hk hN u]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpq : 0 ≤ sa2psdP N k - sa2psdQ N k := by
    rw [sa2psd_p_sub_q hk hN]
    exact div_nonneg (by nlinarith) (mul_nonneg (sq_nonneg _) hNpos.le)
  have hsq1 : 0 ≤ (u none + sa2psdP N k * ∑ i : ι, u (some i)) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ∑ i : ι, (u (some i) - (∑ j : ι, u (some j)) / (N : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact add_nonneg hsq1 (mul_nonneg hpq hsq2)

/-- **Exact Rank-Deficiency Witness (`λ₁ = 0`)**:
The nonzero vector `u_null` (`none ↦ -((N - 1)/(k - 1))`, `some _ ↦ 1`) lies in the null space
of `M₁(sa2psdP N k, sa2psdQ N k)` (`u_null ⬝ᵥ (M₁ *ᵥ u_null) = 0`). -/
theorem sa2psd_momentMatrix_nullvec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N k : ℕ} (hcard : Fintype.card ι = N) (hk : 2 ≤ k) (hN : 1 ≤ N) :
    let u_null : Option ι → ℝ := fun a => match a with
      | none => -(((N : ℝ) - 1) / ((k : ℝ) - 1))
      | some _ => 1
    u_null ≠ 0 ∧ u_null ⬝ᵥ (uniformMomentMatrix (sa2psdP N k) (sa2psdQ N k) *ᵥ u_null) = 0 := by
  intro u_null
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : u_null ≠ 0 := by
    have hnonempty : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    rcases hnonempty with ⟨i₀⟩
    intro h0
    have := congrFun h0 (some i₀)
    norm_num [u_null] at this
  refine ⟨hne, ?_⟩
  rw [sa2psd_quadForm_eq hcard hk hN u_null]
  have hsum : ∑ _i : ι, u_null (some _i) = (N : ℝ) := by
    simp [u_null, hcard]
  have h1 : u_null none + sa2psdP N k * ∑ i : ι, u_null (some i) = 0 := by
    rw [hsum]
    simp only [u_null, sa2psdP]
    field_simp [hN0]
    ring
  have h2 : ∑ i : ι, (u_null (some i) - (∑ j : ι, u_null (some j)) / (N : ℝ)) ^ 2 = 0 := by
    rw [hsum, div_self hN0]
    simp [u_null]
  rw [h1, h2]
  norm_num

/-- All RLT box inequalities hold at `(sa2psdP N k, sa2psdQ N k)` for `k ≥ 2, N ≥ k`. -/
theorem sa2psd_rlt_feasible {ι : Type*} [DecidableEq ι] {N k : ℕ}
    (hk : 2 ≤ k) (hNk : k ≤ N) (i j : ι) :
    0 ≤ uniformY (sa2psdP N k) (sa2psdQ N k) i j ∧
      uniformY (sa2psdP N k) (sa2psdQ N k) i j ≤ uniformX ι (sa2psdP N k) i ∧
      uniformX ι (sa2psdP N k) i + uniformX ι (sa2psdP N k) j -
        uniformY (sa2psdP N k) (sa2psdQ N k) i j ≤ 1 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hNkR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNk
  have hpq : 0 ≤ sa2psdP N k - sa2psdQ N k := by
    rw [sa2psd_p_sub_q hk hN1]
    exact div_nonneg (by nlinarith) (mul_nonneg (sq_nonneg _) hNpos.le)
  have h1p : 1 - sa2psdP N k = ((k : ℝ) - 1) * (sa2psdP N k - sa2psdQ N k) :=
    sa2psd_one_sub_p hk hN1
  have hq0 : 0 ≤ sa2psdQ N k := by
    unfold sa2psdQ
    exact div_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hNpos.le)
  by_cases hij : i = j
  · subst hij
    simp only [uniformY, uniformX, ite_true]
    refine ⟨by linarith, le_rfl, ?_⟩
    nlinarith
  · simp only [uniformY, uniformX, hij, ite_false]
    refine ⟨hq0, by linarith, ?_⟩
    nlinarith

/-- **Theorem T2-EXT Part 2b — ALL Level-1 & Level-2 `k`-AP Hitting Cuts at `(sa2psdP, sa2psdQ)`**:
Holds for every `k ≥ 2`, `N ≥ k² - k + 1`, every `k`-element set `P`, and every `j : ι`
(including diagonal negative `= 0` identically and off-diagonal positive `≥ 0`!). -/
theorem sa2psd_kAP_all_feasible {ι : Type*} [DecidableEq ι] {N k : ℕ}
    (hk : 2 ≤ k) (hN : k ^ 2 - k + 1 ≤ N) (P : Finset ι) (hP : P.card = k) (j : ι) :
    1 ≤ ∑ i ∈ P, uniformX ι (sa2psdP N k) i ∧
      0 ≤ (∑ i ∈ P, uniformY (sa2psdP N k) (sa2psdQ N k) i j) - uniformX ι (sa2psdP N k) j ∧
      0 ≤ (∑ i ∈ P, (uniformX ι (sa2psdP N k) i - uniformY (sa2psdP N k) (sa2psdQ N k) i j)) -
        (1 - uniformX ι (sa2psdP N k) j) := by
  have hk_le_sq : k ≤ k ^ 2 := by nlinarith
  have hNk : k ≤ N := by
    have : 2 * k ≤ k ^ 2 := by nlinarith
    omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hNR : (k : ℝ) ^ 2 - (k : ℝ) + 1 ≤ (N : ℝ) := by
    have h1 : ((k ^ 2 - k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [Nat.cast_add, Nat.cast_sub hk_le_sq] at h1
    push_cast at h1
    exact h1
  have hpq : 0 ≤ sa2psdP N k - sa2psdQ N k := by
    rw [sa2psd_p_sub_q hk hN1]
    exact div_nonneg (by nlinarith) (mul_nonneg (sq_nonneg _) hNpos.le)
  have h1p : 1 - sa2psdP N k = ((k : ℝ) - 1) * (sa2psdP N k - sa2psdQ N k) :=
    sa2psd_one_sub_p hk hN1
  have hq0 : 0 ≤ sa2psdQ N k := by
    unfold sa2psdQ
    exact div_nonneg (by nlinarith) (mul_nonneg (sq_nonneg _) hNpos.le)
  have hsumX : ∑ i ∈ P, uniformX ι (sa2psdP N k) i = (k : ℝ) * sa2psdP N k := by
    simp [uniformX, hP]
  have hL1 : 1 ≤ ∑ i ∈ P, uniformX ι (sa2psdP N k) i := by
    rw [hsumX]
    unfold sa2psdP
    have hden : 0 < ((k : ℝ) - 1) * (N : ℝ) := mul_pos (by linarith) hNpos
    have h : (k : ℝ) * (((N : ℝ) - 1) / (((k : ℝ) - 1) * (N : ℝ))) - 1 =
        ((N : ℝ) - (k : ℝ)) / (((k : ℝ) - 1) * (N : ℝ)) := by
      have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
      have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
      field_simp
      ring
    have hnn : 0 ≤ ((N : ℝ) - (k : ℝ)) / (((k : ℝ) - 1) * (N : ℝ)) :=
      div_nonneg (by nlinarith) hden.le
    linarith
  refine ⟨hL1, ?_⟩
  by_cases hj : j ∈ P
  · have hsumY : ∑ i ∈ P, uniformY (sa2psdP N k) (sa2psdQ N k) i j =
        sa2psdP N k + ((k : ℝ) - 1) * sa2psdQ N k := by
      rw [← Finset.add_sum_erase _ _ hj]
      have hterm : ∀ i ∈ P.erase j, uniformY (sa2psdP N k) (sa2psdQ N k) i j = sa2psdQ N k := by
        intro i hi
        simp [uniformY, (Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hj, hP,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k)]
      simp only [uniformY, ite_true]
      push_cast
      ring
    constructor
    · rw [hsumY]
      simp only [uniformX]
      nlinarith
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [uniformX]
      linarith
  · have hsumY : ∑ i ∈ P, uniformY (sa2psdP N k) (sa2psdQ N k) i j =
        (k : ℝ) * sa2psdQ N k := by
      have hterm : ∀ i ∈ P, uniformY (sa2psdP N k) (sa2psdQ N k) i j = sa2psdQ N k := by
        intro i hi
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [uniformY, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hP, nsmul_eq_mul]
    constructor
    · rw [hsumY]
      simp only [uniformX]
      unfold sa2psdP sa2psdQ
      have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
      have h : (k : ℝ) * (((N : ℝ) - (k : ℝ)) / (((k : ℝ) - 1) ^ 2 * (N : ℝ))) -
          ((N : ℝ) - 1) / (((k : ℝ) - 1) * (N : ℝ)) =
          ((N : ℝ) - ((k : ℝ) ^ 2 - (k : ℝ) + 1)) / (((k : ℝ) - 1) ^ 2 * (N : ℝ)) := by
        field_simp [hk1, hNpos.ne']
        ring
      rw [h]
      exact div_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hNpos.le)
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [uniformX]
      linarith

/-- **Theorem T2-EXT Part 2c — ALL Level-1 & Level-2 3-AP Exclusion Cuts at `(sa2psdP, sa2psdQ)`**:
Holds for every `k ≥ 3`, `N ≥ k² - k + 1`, every 3-element set `T`, and every `j : ι`. -/
theorem sa2psd_ap3_all_feasible {ι : Type*} [DecidableEq ι] {N k : ℕ}
    (hk : 3 ≤ k) (hN : k ^ 2 - k + 1 ≤ N) (T : Finset ι) (hT : T.card = 3) (j : ι) :
    ∑ i ∈ T, uniformX ι (sa2psdP N k) i ≤ 2 ∧
      0 ≤ 2 * uniformX ι (sa2psdP N k) j - ∑ i ∈ T, uniformY (sa2psdP N k) (sa2psdQ N k) i j ∧
      0 ≤ 2 * (1 - uniformX ι (sa2psdP N k) j) -
        ∑ i ∈ T, (uniformX ι (sa2psdP N k) i - uniformY (sa2psdP N k) (sa2psdQ N k) i j) := by
  have hk_le_sq : k ≤ k ^ 2 := by nlinarith
  have hN1 : 1 ≤ N := by nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hpq : 0 ≤ sa2psdP N k - sa2psdQ N k := by
    rw [sa2psd_p_sub_q (by omega) hN1]
    exact div_nonneg (by nlinarith) (mul_nonneg (sq_nonneg _) hNpos.le)
  have h1p : 1 - sa2psdP N k = ((k : ℝ) - 1) * (sa2psdP N k - sa2psdQ N k) :=
    sa2psd_one_sub_p (by omega) hN1
  have hsumX : ∑ i ∈ T, uniformX ι (sa2psdP N k) i = 3 * sa2psdP N k := by
    simp [uniformX, hT]
  have hL1 : ∑ i ∈ T, uniformX ι (sa2psdP N k) i ≤ 2 := by
    rw [hsumX]
    unfold sa2psdP
    have hden : 0 < ((k : ℝ) - 1) * (N : ℝ) := mul_pos (by linarith) hNpos
    have h : 2 - 3 * (((N : ℝ) - 1) / (((k : ℝ) - 1) * (N : ℝ))) =
        ((2 * (k : ℝ) - 5) * (N : ℝ) + 3) / (((k : ℝ) - 1) * (N : ℝ)) := by
      field_simp [hden.ne']
      ring
    have hnn : 0 ≤ ((2 * (k : ℝ) - 5) * (N : ℝ) + 3) / (((k : ℝ) - 1) * (N : ℝ)) :=
      div_nonneg (by nlinarith) hden.le
    linarith
  refine ⟨hL1, ?_⟩
  by_cases hj : j ∈ T
  · have hsumY : ∑ i ∈ T, uniformY (sa2psdP N k) (sa2psdQ N k) i j =
        sa2psdP N k + 2 * sa2psdQ N k := by
      rw [← Finset.add_sum_erase _ _ hj]
      have hterm : ∀ i ∈ T.erase j, uniformY (sa2psdP N k) (sa2psdQ N k) i j = sa2psdQ N k := by
        intro i hi
        simp [uniformY, (Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hj, hT, nsmul_eq_mul]
      simp only [uniformY, ite_true]
      norm_num
    constructor
    · rw [hsumY]
      simp only [uniformX]
      unfold sa2psdP sa2psdQ
      have h : 2 * (((N : ℝ) - 1) / (((k : ℝ) - 1) * (N : ℝ))) -
          (((N : ℝ) - 1) / (((k : ℝ) - 1) * (N : ℝ)) +
            2 * (((N : ℝ) - (k : ℝ)) / (((k : ℝ) - 1) ^ 2 * (N : ℝ)))) =
          (((k : ℝ) - 3) * (N : ℝ) + ((k : ℝ) + 1)) / (((k : ℝ) - 1) ^ 2 * (N : ℝ)) := by
        field_simp [hk1, hNpos.ne']
        ring
      rw [h]
      exact div_nonneg (by nlinarith) (mul_nonneg (sq_nonneg _) hNpos.le)
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [uniformX]
      nlinarith
  · have hsumY : ∑ i ∈ T, uniformY (sa2psdP N k) (sa2psdQ N k) i j = 3 * sa2psdQ N k := by
      have hterm : ∀ i ∈ T, uniformY (sa2psdP N k) (sa2psdQ N k) i j = sa2psdQ N k := by
        intro i hi
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [uniformY, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hT, nsmul_eq_mul]
      norm_num
    constructor
    · rw [hsumY]
      simp only [uniformX]
      unfold sa2psdP sa2psdQ
      have h : 2 * (((N : ℝ) - 1) / (((k : ℝ) - 1) * (N : ℝ))) -
          3 * (((N : ℝ) - (k : ℝ)) / (((k : ℝ) - 1) ^ 2 * (N : ℝ))) =
          ((2 * (k : ℝ) - 5) * (N : ℝ) + ((k : ℝ) + 2)) / (((k : ℝ) - 1) ^ 2 * (N : ℝ)) := by
        field_simp [hk1, hNpos.ne']
        ring
      rw [h]
      exact div_nonneg (by nlinarith) (mul_nonneg (sq_nonneg _) hNpos.le)
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [uniformX]
      nlinarith

/-- **Theorem T2-EXT Part 2d — Level-1 & Level-2 Packing (`r_3(L)`) Cuts at `(sa2psdP, sa2psdQ)`**:
For `k ≥ 2`, `N ≥ k`, any `L`-element set `Q`, and packing cap `r : ℝ`:
holds under the exact necessary & sufficient conditions `L * p ≤ r`,
`(L - 1) * (N - k) ≤ (r - 1) * (k - 1) * (N - 1)` (preserving the `(N - k)/(N - 1) < 1` factor),
and `L ≤ r * (k - 1)`. -/
theorem sa2psd_packing_feasible {ι : Type*} [DecidableEq ι] {N k L : ℕ} {r : ℝ}
    (hk : 2 ≤ k) (hNk : k ≤ N) (Q : Finset ι) (hQ : Q.card = L) (j : ι)
    (hL1 : (L : ℝ) * sa2psdP N k ≤ r)
    (hin_pos : ((L : ℝ) - 1) * ((N : ℝ) - (k : ℝ)) ≤ (r - 1) * ((k : ℝ) - 1) * ((N : ℝ) - 1))
    (hoff : (L : ℝ) ≤ r * ((k : ℝ) - 1)) :
    ∑ i ∈ Q, uniformX ι (sa2psdP N k) i ≤ r ∧
      0 ≤ r * uniformX ι (sa2psdP N k) j - ∑ i ∈ Q, uniformY (sa2psdP N k) (sa2psdQ N k) i j ∧
      0 ≤ r * (1 - uniformX ι (sa2psdP N k) j) -
        ∑ i ∈ Q, (uniformX ι (sa2psdP N k) i - uniformY (sa2psdP N k) (sa2psdQ N k) i j) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hNkR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hpq : 0 ≤ sa2psdP N k - sa2psdQ N k := by
    rw [sa2psd_p_sub_q hk hN1]
    exact div_nonneg (by nlinarith) (mul_nonneg (sq_nonneg _) hNpos.le)
  have h1p : 1 - sa2psdP N k = ((k : ℝ) - 1) * (sa2psdP N k - sa2psdQ N k) :=
    sa2psd_one_sub_p hk hN1
  have hq_le : sa2psdQ N k ≤ sa2psdP N k / ((k : ℝ) - 1) := by
    unfold sa2psdP sa2psdQ
    have h : (((N : ℝ) - 1) / (((k : ℝ) - 1) * (N : ℝ))) / ((k : ℝ) - 1) -
        ((N : ℝ) - (k : ℝ)) / (((k : ℝ) - 1) ^ 2 * (N : ℝ)) =
        ((k : ℝ) - 1) / (((k : ℝ) - 1) ^ 2 * (N : ℝ)) := by
      field_simp [hk1, hNpos.ne']
      ring
    have hnn : 0 ≤ ((k : ℝ) - 1) / (((k : ℝ) - 1) ^ 2 * (N : ℝ)) :=
      div_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hNpos.le)
    linarith
  have hsumX : ∑ i ∈ Q, uniformX ι (sa2psdP N k) i = (L : ℝ) * sa2psdP N k := by
    simp [uniformX, hQ]
  refine ⟨by rwa [hsumX], ?_⟩
  by_cases hj : j ∈ Q
  · have hL_pos : 1 ≤ L := by
      have hne : Q.Nonempty := ⟨j, hj⟩
      have := hne.card_pos
      omega
    have hsumY : ∑ i ∈ Q, uniformY (sa2psdP N k) (sa2psdQ N k) i j =
        sa2psdP N k + ((L : ℝ) - 1) * sa2psdQ N k := by
      rw [← Finset.add_sum_erase _ _ hj]
      have hterm : ∀ i ∈ Q.erase j, uniformY (sa2psdP N k) (sa2psdQ N k) i j = sa2psdQ N k := by
        intro i hi
        simp [uniformY, (Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hj, hQ,
        nsmul_eq_mul, Nat.cast_sub hL_pos]
      simp only [uniformY, ite_true]
      push_cast
      ring
    constructor
    · rw [hsumY]
      simp only [uniformX]
      unfold sa2psdP sa2psdQ
      have h : r * (((N : ℝ) - 1) / (((k : ℝ) - 1) * (N : ℝ))) -
          (((N : ℝ) - 1) / (((k : ℝ) - 1) * (N : ℝ)) +
            ((L : ℝ) - 1) * (((N : ℝ) - (k : ℝ)) / (((k : ℝ) - 1) ^ 2 * (N : ℝ)))) =
          ((r - 1) * ((k : ℝ) - 1) * ((N : ℝ) - 1) - ((L : ℝ) - 1) * ((N : ℝ) - (k : ℝ))) /
            (((k : ℝ) - 1) ^ 2 * (N : ℝ)) := by
        field_simp [hk1, hNpos.ne']
        ring
      rw [h]
      exact div_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hNpos.le)
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [uniformX]
      have hfactor :
          r * (1 - sa2psdP N k) -
            ((L : ℝ) * sa2psdP N k - (sa2psdP N k + ((L : ℝ) - 1) * sa2psdQ N k)) =
            (r * ((k : ℝ) - 1) - ((L : ℝ) - 1)) * (sa2psdP N k - sa2psdQ N k) := by
        rw [h1p]
        ring
      rw [hfactor]
      exact mul_nonneg (by linarith) hpq
  · have hsumY : ∑ i ∈ Q, uniformY (sa2psdP N k) (sa2psdQ N k) i j = (L : ℝ) * sa2psdQ N k := by
      have hterm : ∀ i ∈ Q, uniformY (sa2psdP N k) (sa2psdQ N k) i j = sa2psdQ N k := by
        intro i hi
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [uniformY, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hQ, nsmul_eq_mul]
    constructor
    · rw [hsumY]
      simp only [uniformX]
      have h1 : (L : ℝ) * sa2psdQ N k ≤ (L : ℝ) * (sa2psdP N k / ((k : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg L)
      have hp0 : 0 ≤ sa2psdP N k := by
        unfold sa2psdP
        exact div_nonneg (by linarith) (mul_nonneg (by linarith) hNpos.le)
      have h2 : (L : ℝ) * (sa2psdP N k / ((k : ℝ) - 1)) ≤ r * sa2psdP N k := by
        have hdiv : (L : ℝ) / ((k : ℝ) - 1) ≤ r :=
          (div_le_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) - 1)).mpr hoff
        calc
          (L : ℝ) * (sa2psdP N k / ((k : ℝ) - 1))
              = ((L : ℝ) / ((k : ℝ) - 1)) * sa2psdP N k := by ring
          _ ≤ r * sa2psdP N k := mul_le_mul_of_nonneg_right hdiv hp0
      linarith
    · rw [Finset.sum_sub_distrib, hsumX, hsumY]
      simp only [uniformX]
      have hfactor :
          r * (1 - sa2psdP N k) - ((L : ℝ) * sa2psdP N k - (L : ℝ) * sa2psdQ N k) =
            (r * ((k : ℝ) - 1) - (L : ℝ)) * (sa2psdP N k - sa2psdQ N k) := by
        rw [h1p]
        ring
      rw [hfactor]
      exact mul_nonneg (by linarith) hpq

end SA2PSDBarrier
