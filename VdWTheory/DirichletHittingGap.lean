module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem T3: Corrected Dirichlet–Hitting Spectral Gap

This module formalizes the audited & corrected Dirichlet–Hitting Spectral Gap Theorem (`T3`):
if a finite set `R : Finset ℕ` hits every `k`-term arithmetic progression (`k ≥ 1`) in `[1, N]`
(or in `[0, N - 1]`), then for every integer `q ≥ 2` and every integer `a` not divisible by `q`
(`¬ (q : ℤ) ∣ a`), the exponential sum satisfies

  `‖∑ x ∈ R, exp(-2πi a x / q)‖ ≤ (R.card : ℝ) - (q : ℝ) * ((N / (q * k) : ℕ) : ℝ)`.

We also prove:
1. Residue-class count lower bound: `N / (q * k) ≤ (R.filter (fun x => x % q = r)).card`.
2. Geometric-sum orthogonality: `∑ r ∈ Finset.range q, exp(-2πi a r / q) = 0` for `¬ (q : ℤ) ∣ a`.
3. Both `[1, N]` (`Finset.Icc 1 N`) and `[0, N - 1]` (`Finset.range N`) versions.
4. Direct coloring corollary matching the `good` predicate of `L-ben-green-mixed-three-27`.
5. Exact sharpness witness at `N = 12, k = 3, q = 2, a = 1` achieving equality `4 = 8 - 2 * 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DirichletHittingGap

open Finset

/-- Exponential sum `∑ x ∈ R, exp(-2πi a x / q)` (Fourier transform `1̂_R(a/q)`). -/
noncomputable def fourierSum (R : Finset ℕ) (a : ℤ) (q : ℕ) : ℂ :=
  ∑ x ∈ R, Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (x : ℂ) / (q : ℂ))

/-- Equivalence with the real-frequency indicator Fourier transform `∑ x ∈ R, exp(-2π i (a/q) x)`. -/
theorem fourierSum_eq_real_freq (R : Finset ℕ) (a : ℤ) (q : ℕ) :
    fourierSum R a q =
      ∑ x ∈ R, Complex.exp (-(2 * Real.pi * ((a : ℝ) / (q : ℝ)) * (x : ℝ)) * Complex.I) := by
  unfold fourierSum
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  push_cast
  ring

/-- `R` hits every `k`-term arithmetic progression with step `d > 0` contained in `[1, N]`. -/
def HitsAllAPsIcc (R : Finset ℕ) (N k : ℕ) : Prop :=
  ∀ x d : ℕ, 1 ≤ x → 0 < d → (∀ i : ℕ, i < k → x + i * d ≤ N) →
    ∃ i : ℕ, i < k ∧ x + i * d ∈ R

/-- `R` hits every `k`-term arithmetic progression with step `d > 0` contained in `[0, N - 1]`. -/
def HitsAllAPsRange (R : Finset ℕ) (N k : ℕ) : Prop :=
  ∀ x d : ℕ, 0 < d → (∀ i : ℕ, i < k → x + i * d < N) →
    ∃ i : ℕ, i < k ∧ x + i * d ∈ R

/-- Helper lemma (a1): residue-class count lower bound on `[1, N]`.
Every residue class `r mod q` contains at least `N / (q * k)` disjoint step-`q` `k`-APs in
`[1, N]`, so any `k`-AP-hitting set `R` has at least `N / (q * k)` elements congruent to `r mod q`. -/
theorem residue_count_ge_Icc {R : Finset ℕ} {N k q r : ℕ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r < q) (hHit : HitsAllAPsIcc R N k) :
    N / (q * k) ≤ (R.filter (fun x => x % q = r)).card := by
  let r₀ : ℕ := if r = 0 then q else r
  have hr₀_pos : 1 ≤ r₀ := by
    dsimp [r₀]
    split_ifs <;> omega
  have hr₀_le : r₀ ≤ q := by
    dsimp [r₀]
    split_ifs <;> omega
  have hr₀_mod : r₀ % q = r := by
    dsimp [r₀]
    split_ifs with h0
    · subst h0; exact Nat.mod_self q
    · exact Nat.mod_eq_of_lt hr
  have hmk_le : N / (q * k) * k ≤ N / q := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self (N / q) k
  have hblock : ∀ j : ℕ, j < N / (q * k) →
      ∃ i : ℕ, i < k ∧ r₀ + (j * k + i) * q ∈ R := by
    intro j hj
    have hap := hHit (r₀ + j * k * q) q (by omega) (by omega) (by
      intro i hi
      have hidx : j * k + i + 1 ≤ N / (q * k) * k := by
        have hj1 : (j + 1) * k ≤ N / (q * k) * k := Nat.mul_le_mul_right k hj
        have : j * k + i + 1 ≤ (j + 1) * k := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        exact le_trans this hj1
      have hidx2 : j * k + i + 1 ≤ N / q := le_trans hidx hmk_le
      have hmul : (j * k + i + 1) * q ≤ N :=
        le_trans (Nat.mul_le_mul_right q hidx2) (Nat.div_mul_le_self N q)
      have hrew : r₀ + j * k * q + i * q = r₀ + (j * k + i) * q := by ring
      rw [hrew]
      have hstep : r₀ + (j * k + i) * q ≤ (j * k + i + 1) * q := by
        calc
          r₀ + (j * k + i) * q ≤ q + (j * k + i) * q := Nat.add_le_add_right hr₀_le _
          _ = (j * k + i + 1) * q := by ring
      exact le_trans hstep hmul)
    rcases hap with ⟨i, hi, hmem⟩
    refine ⟨i, hi, ?_⟩
    rwa [show r₀ + j * k * q + i * q = r₀ + (j * k + i) * q by ring] at hmem
  classical
  let pick : ℕ → ℕ := fun j =>
    if h : j < N / (q * k) then r₀ + (j * k + Classical.choose (hblock j h)) * q else 0
  have hmaps : ∀ j ∈ Finset.range (N / (q * k)), pick j ∈ R.filter (fun x => x % q = r) := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [pick, hj, ↓reduceDIte, Finset.mem_filter]
    refine ⟨(Classical.choose_spec (hblock j hj)).2, ?_⟩
    rw [Nat.add_mul_mod_self_right, hr₀_mod]
  have hinj : Set.InjOn pick (Finset.range (N / (q * k)) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    simp only [pick, hj₁, hj₂, ↓reduceDIte] at heq
    set i₁ : ℕ := Classical.choose (hblock j₁ hj₁)
    set i₂ : ℕ := Classical.choose (hblock j₂ hj₂)
    have hi₁ : i₁ < k := (Classical.choose_spec (hblock j₁ hj₁)).1
    have hi₂ : i₂ < k := (Classical.choose_spec (hblock j₂ hj₂)).1
    have hmul_eq : (j₁ * k + i₁) * q = (j₂ * k + i₂) * q := by omega
    have hlin : j₁ * k + i₁ = j₂ * k + i₂ :=
      Nat.eq_of_mul_eq_mul_right (by omega) hmul_eq
    have hdiv₁ : (j₁ * k + i₁) / k = j₁ := by
      rw [Nat.mul_comm j₁ k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi₁, Nat.add_zero]
    have hdiv₂ : (j₂ * k + i₂) / k = j₂ := by
      rw [Nat.mul_comm j₂ k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi₂, Nat.add_zero]
    rw [← hdiv₁, ← hdiv₂, hlin]
  calc
    N / (q * k) = (Finset.range (N / (q * k))).card := (Finset.card_range _).symm
    _ ≤ (R.filter (fun x => x % q = r)).card :=
      Finset.card_le_card_of_injOn pick hmaps hinj

/-- Helper lemma (a2): residue-class count lower bound on `[0, N - 1]`. -/
theorem residue_count_ge_range {R : Finset ℕ} {N k q r : ℕ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r < q) (hHit : HitsAllAPsRange R N k) :
    N / (q * k) ≤ (R.filter (fun x => x % q = r)).card := by
  have hmk_le : N / (q * k) * k ≤ N / q := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self (N / q) k
  have hblock : ∀ j : ℕ, j < N / (q * k) →
      ∃ i : ℕ, i < k ∧ r + (j * k + i) * q ∈ R := by
    intro j hj
    have hap := hHit (r + j * k * q) q (by omega) (by
      intro i hi
      have hidx : j * k + i + 1 ≤ N / (q * k) * k := by
        have hj1 : (j + 1) * k ≤ N / (q * k) * k := Nat.mul_le_mul_right k hj
        have : j * k + i + 1 ≤ (j + 1) * k := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        exact le_trans this hj1
      have hidx2 : j * k + i + 1 ≤ N / q := le_trans hidx hmk_le
      have hmul : (j * k + i + 1) * q ≤ N :=
        le_trans (Nat.mul_le_mul_right q hidx2) (Nat.div_mul_le_self N q)
      have hrew : r + j * k * q + i * q = r + (j * k + i) * q := by ring
      rw [hrew]
      have hstep : r + (j * k + i) * q < (j * k + i + 1) * q := by
        calc
          r + (j * k + i) * q < q + (j * k + i) * q := Nat.add_lt_add_right hr _
          _ = (j * k + i + 1) * q := by ring
      exact lt_of_lt_of_le hstep hmul)
    rcases hap with ⟨i, hi, hmem⟩
    refine ⟨i, hi, ?_⟩
    rwa [show r + j * k * q + i * q = r + (j * k + i) * q by ring] at hmem
  classical
  let pick : ℕ → ℕ := fun j =>
    if h : j < N / (q * k) then r + (j * k + Classical.choose (hblock j h)) * q else 0
  have hmaps : ∀ j ∈ Finset.range (N / (q * k)), pick j ∈ R.filter (fun x => x % q = r) := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [pick, hj, ↓reduceDIte, Finset.mem_filter]
    refine ⟨(Classical.choose_spec (hblock j hj)).2, ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hinj : Set.InjOn pick (Finset.range (N / (q * k)) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    simp only [pick, hj₁, hj₂, ↓reduceDIte] at heq
    set i₁ : ℕ := Classical.choose (hblock j₁ hj₁)
    set i₂ : ℕ := Classical.choose (hblock j₂ hj₂)
    have hi₁ : i₁ < k := (Classical.choose_spec (hblock j₁ hj₁)).1
    have hi₂ : i₂ < k := (Classical.choose_spec (hblock j₂ hj₂)).1
    have hmul_eq : (j₁ * k + i₁) * q = (j₂ * k + i₂) * q := by omega
    have hlin : j₁ * k + i₁ = j₂ * k + i₂ :=
      Nat.eq_of_mul_eq_mul_right (by omega) hmul_eq
    have hdiv₁ : (j₁ * k + i₁) / k = j₁ := by
      rw [Nat.mul_comm j₁ k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi₁, Nat.add_zero]
    have hdiv₂ : (j₂ * k + i₂) / k = j₂ := by
      rw [Nat.mul_comm j₂ k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi₂, Nat.add_zero]
    rw [← hdiv₁, ← hdiv₂, hlin]
  calc
    N / (q * k) = (Finset.range (N / (q * k))).card := (Finset.card_range _).symm
    _ ≤ (R.filter (fun x => x % q = r)).card :=
      Finset.card_le_card_of_injOn pick hmaps hinj

/-- Helper lemma (b): geometric-sum orthogonality of `q`-th roots of unity.
For `q ≥ 1` and any integer `a` with `¬ (q : ℤ) ∣ a`,
`∑ r ∈ Finset.range q, exp(-2πi a r / q) = 0`. -/
theorem geom_orthogonality (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hndiv : ¬ ((q : ℤ) ∣ a)) :
    ∑ r ∈ Finset.range q,
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (r : ℂ) / (q : ℂ)) = 0 := by
  set ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ))
  have hpow : ∀ r : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (r : ℂ) / (q : ℂ)) = ζ ^ r := by
    intro r
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζq : ζ ^ q = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (q : ℂ) * (-2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ)) =
        ((-a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hq0]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (-a)
  have hζne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmul : -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := by
      have := congrArg (· * (q : ℂ)) hn
      simpa [div_mul_cancel₀ _ hq0] using this
    have hrew : (2 * (Real.pi : ℂ) * Complex.I) * (-(a : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (q : ℂ)) := by
      calc
        (2 * (Real.pi : ℂ) * Complex.I) * (-(a : ℂ))
            = -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := hmul
        _ = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (q : ℂ)) := by ring
    have hceq : -(a : ℂ) = (n : ℂ) * (q : ℂ) := mul_left_cancel₀ h2piI hrew
    have hzeq : -a = n * (q : ℤ) := by
      exact_mod_cast hceq
    exact hndiv ⟨-n, by linarith⟩
  have hgeom := geom_sum_mul ζ q
  rw [hζq, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne1)

/-- Periodicity of the additive character modulo `q`. -/
private theorem exp_mod_eq (q x : ℕ) (a : ℤ) (hq : 1 ≤ q) :
    Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (x : ℂ) / (q : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * ((x % q : ℕ) : ℂ) / (q : ℂ)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set m : ℕ := x / q
  have hdiv : (x : ℂ) = (q : ℂ) * (m : ℂ) + ((x % q : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod x q).symm
  have harg :
      -2 * Real.pi * Complex.I * (a : ℂ) * (x : ℂ) / (q : ℂ) =
        ((-(a * (m : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          -2 * Real.pi * Complex.I * (a : ℂ) * ((x % q : ℕ) : ℂ) / (q : ℂ) := by
    rw [hdiv]
    push_cast
    field_simp [hq0]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Unit norm of the additive character. -/
private theorem norm_exp_char (q r : ℕ) (a : ℤ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (r : ℂ) / (q : ℂ))‖ = 1 := by
  have harg :
      -2 * Real.pi * Complex.I * (a : ℂ) * (r : ℂ) / (q : ℂ) =
        ((-2 * Real.pi * (a : ℝ) * (r : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Partition of `R` into residue classes modulo `q`. -/
private theorem sum_card_mod_fibers (R : Finset ℕ) (q : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.range q, (R.filter (fun x => x % q = r)).card = R.card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter R (Finset.range q) (· % q)
  have hfilter : R.filter (fun x => x % q ∈ Finset.range q) = R := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro _
    exact Nat.mod_lt x (by omega)
  rwa [hfilter] at h

/-- Helper lemma (c): abstract spectral gap from a uniform residue-class lower bound `m`. -/
theorem fourierSum_norm_le_of_residue_lower_bound (R : Finset ℕ) (a : ℤ) (q m : ℕ)
    (hq : 1 ≤ q) (hndiv : ¬ ((q : ℤ) ∣ a))
    (hm : ∀ r < q, m ≤ (R.filter (fun x => x % q = r)).card) :
    ‖fourierSum R a q‖ ≤ (R.card : ℝ) - (q : ℝ) * (m : ℝ) := by
  let c : ℕ → ℕ := fun r => (R.filter (fun x => x % q = r)).card
  let ω : ℕ → ℂ := fun r =>
    Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (r : ℂ) / (q : ℂ))
  have hmaps : ∀ x ∈ R, x % q ∈ Finset.range q := by
    intro x _
    exact Finset.mem_range.mpr (Nat.mod_lt x (by omega))
  have hsum_eq : fourierSum R a q = ∑ r ∈ Finset.range q, (c r : ℂ) * ω r := by
    unfold fourierSum
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hterm : ∀ x ∈ R.filter (fun x => x % q = r),
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (x : ℂ) / (q : ℂ)) = ω r := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [exp_mod_eq q x a hq, hx.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have horth : ∑ r ∈ Finset.range q, (m : ℂ) * ω r = 0 := by
    rw [← Finset.mul_sum, geom_orthogonality q a hq hndiv, mul_zero]
  have hshift : fourierSum R a q = ∑ r ∈ Finset.range q, ((c r - m : ℕ) : ℂ) * ω r := by
    rw [hsum_eq, ← sub_zero (∑ r ∈ Finset.range q, (c r : ℂ) * ω r), ← horth, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [Nat.cast_sub (hm r hr), sub_mul]
  have hcard_sum : ∑ r ∈ Finset.range q, (c r : ℝ) = (R.card : ℝ) := by
    exact_mod_cast sum_card_mod_fibers R q hq
  calc
    ‖fourierSum R a q‖
        = ‖∑ r ∈ Finset.range q, ((c r - m : ℕ) : ℂ) * ω r‖ := by rw [hshift]
    _ ≤ ∑ r ∈ Finset.range q, ‖((c r - m : ℕ) : ℂ) * ω r‖ := norm_sum_le _ _
    _ = ∑ r ∈ Finset.range q, ((c r - m : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [norm_mul, norm_exp_char, mul_one, Complex.norm_natCast]
    _ = ∑ r ∈ Finset.range q, ((c r : ℝ) - (m : ℝ)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        exact Nat.cast_sub (hm r hr)
    _ = (∑ r ∈ Finset.range q, (c r : ℝ)) - ∑ _r ∈ Finset.range q, (m : ℝ) :=
        Finset.sum_sub_distrib _ _
    _ = (R.card : ℝ) - (q : ℝ) * (m : ℝ) := by
        rw [hcard_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Cardinality lower bound (`[1, N]` form): `q * (N / (q * k)) ≤ R.card`,
ensuring the RHS of Theorem T3 is always non-negative without `ℕ`-subtraction truncation. -/
theorem card_ge_mul_div_Icc {R : Finset ℕ} {N k q : ℕ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hHit : HitsAllAPsIcc R N k) :
    q * (N / (q * k)) ≤ R.card := by
  calc
    q * (N / (q * k))
        = ∑ _r ∈ Finset.range q, (N / (q * k)) := by simp
    _ ≤ ∑ r ∈ Finset.range q, (R.filter (fun x => x % q = r)).card := by
        refine Finset.sum_le_sum fun r hr => ?_
        exact residue_count_ge_Icc hk hq (Finset.mem_range.mp hr) hHit
    _ = R.card := sum_card_mod_fibers R q hq

/-- Cardinality lower bound (`[0, N - 1]` form): `q * (N / (q * k)) ≤ R.card`. -/
theorem card_ge_mul_div_range {R : Finset ℕ} {N k q : ℕ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hHit : HitsAllAPsRange R N k) :
    q * (N / (q * k)) ≤ R.card := by
  calc
    q * (N / (q * k))
        = ∑ _r ∈ Finset.range q, (N / (q * k)) := by simp
    _ ≤ ∑ r ∈ Finset.range q, (R.filter (fun x => x % q = r)).card := by
        refine Finset.sum_le_sum fun r hr => ?_
        exact residue_count_ge_range hk hq (Finset.mem_range.mp hr) hHit
    _ = R.card := sum_card_mod_fibers R q hq

/-- **Theorem T3 (Corrected Dirichlet–Hitting Spectral Gap, `[1, N]` form)**:
If `R : Finset ℕ` hits every `k`-AP in `[1, N]` (`k ≥ 1`), then for every `q ≥ 2` and every
integer `a` with `¬ (q : ℤ) ∣ a`,
`‖∑ x ∈ R, exp(-2πi a x / q)‖ ≤ (R.card : ℝ) - (q : ℝ) * ((N / (q * k) : ℕ) : ℝ)`. -/
theorem dirichlet_hitting_spectral_gap_Icc (R : Finset ℕ) (N k q : ℕ) (a : ℤ)
    (hk : 1 ≤ k) (hq : 2 ≤ q) (hndiv : ¬ ((q : ℤ) ∣ a)) (hHit : HitsAllAPsIcc R N k) :
    ‖fourierSum R a q‖ ≤ (R.card : ℝ) - (q : ℝ) * ((N / (q * k) : ℕ) : ℝ) :=
  fourierSum_norm_le_of_residue_lower_bound R a q (N / (q * k)) (by omega) hndiv
    fun _ hr => residue_count_ge_Icc hk (by omega) hr hHit

/-- **Theorem T3 (Corrected Dirichlet–Hitting Spectral Gap, `[0, N - 1]` form)**:
If `R : Finset ℕ` hits every `k`-AP in `[0, N - 1]` (`k ≥ 1`), then for every `q ≥ 2` and every
integer `a` with `¬ (q : ℤ) ∣ a`,
`‖∑ x ∈ R, exp(-2πi a x / q)‖ ≤ (R.card : ℝ) - (q : ℝ) * ((N / (q * k) : ℕ) : ℝ)`. -/
theorem dirichlet_hitting_spectral_gap_range (R : Finset ℕ) (N k q : ℕ) (a : ℤ)
    (hk : 1 ≤ k) (hq : 2 ≤ q) (hndiv : ¬ ((q : ℤ) ∣ a)) (hHit : HitsAllAPsRange R N k) :
    ‖fourierSum R a q‖ ≤ (R.card : ℝ) - (q : ℝ) * ((N / (q * k) : ℕ) : ℝ) :=
  fourierSum_norm_le_of_residue_lower_bound R a q (N / (q * k)) (by omega) hndiv
    fun _ hr => residue_count_ge_range hk (by omega) hr hHit

/-- **Direct Coloring Corollary (matching `L-ben-green-mixed-three-27` `good` predicate style)**:
For any 2-coloring `f : ℕ → Fin 2` with no Blue (`1`) `k`-AP in `[1, N]`, its Red (`0`) set
`R = (Finset.Icc 1 N).filter (fun x => f x = 0)` satisfies the Dirichlet–Hitting Spectral Gap
for every `q ≥ 2` and `¬ (q : ℤ) ∣ a`. -/
theorem dirichlet_hitting_spectral_gap_of_no_blue_AP
    (N k q : ℕ) (a : ℤ) (hk : 1 ≤ k) (hq : 2 ≤ q) (hndiv : ¬ ((q : ℤ) ∣ a))
    (f : ℕ → Fin 2)
    (hnoBlue : ¬ ∃ x d : ℕ, 1 ≤ x ∧ 0 < d ∧
      ∀ i : ℕ, i < k → x + i * d ≤ N ∧ f (x + i * d) = 1) :
    ‖fourierSum ((Finset.Icc 1 N).filter (fun x => f x = 0)) a q‖ ≤
      (((Finset.Icc 1 N).filter (fun x => f x = 0)).card : ℝ) -
        (q : ℝ) * ((N / (q * k) : ℕ) : ℝ) := by
  refine dirichlet_hitting_spectral_gap_Icc _ N k q a hk hq hndiv ?_
  intro x d hx hd hle
  by_contra hnone
  push Not at hnone
  apply hnoBlue
  refine ⟨x, d, hx, hd, fun i hi => ?_⟩
  have hle_i : x + i * d ≤ N := hle i hi
  have hnotmem := hnone i hi
  simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at hnotmem
  have hne0 : f (x + i * d) ≠ 0 := hnotmem ⟨by omega, hle_i⟩
  exact ⟨hle_i, by omega⟩

/-- **Exact Sharpness Witness**: at `N = 12, k = 3, q = 2, a = 1`,
`R = {0, 2, 4, 6, 8, 10, 1, 7}` hits every 3-AP in `[0, 11]` and achieves exact equality
`‖fourierSum R 1 2‖ = (R.card : ℝ) - 2 * ((12 / (2 * 3) : ℕ) : ℝ) = 4`. -/
theorem dirichlet_hitting_spectral_gap_sharp_example :
    let R : Finset ℕ := {0, 1, 2, 4, 6, 7, 8, 10}
    HitsAllAPsRange R 12 3 ∧
      ‖fourierSum R 1 2‖ = (R.card : ℝ) - (2 : ℝ) * ((12 / (2 * 3) : ℕ) : ℝ) := by
  intro R
  constructor
  · intro x d hd hle
    have h0 : x < 12 := by simpa using hle 0 (by omega)
    have h2 : x + 2 * d < 12 := by simpa using hle 2 (by omega)
    have hd_le : d ≤ 5 := by omega
    have hx_le : x ≤ 11 := by omega
    have hdec : ∀ x' ∈ Finset.range 12, ∀ d' ∈ Finset.range 6, 0 < d' → x' + 2 * d' < 12 →
        (x' ∈ R ∨ x' + d' ∈ R ∨ x' + 2 * d' ∈ R) := by decide
    rcases hdec x (Finset.mem_range.mpr h0) d (Finset.mem_range.mpr (by omega)) hd h2 with h | h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · exact ⟨1, by omega, by simpa using h⟩
    · exact ⟨2, by omega, by simpa using h⟩
  · have hRcard : R.card = 8 := by decide
    have hsum : fourierSum R 1 2 = (4 : ℂ) := by
      have hterm_even : ∀ n : ℕ,
          Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((2 * n : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = 1 := by
        intro n
        have harg : -2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((2 * n : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
            ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I (-n)
      have hterm_odd : ∀ n : ℕ,
          Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((2 * n + 1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = -1 := by
        intro n
        have harg : -2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((2 * n + 1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
            ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + -(Real.pi * Complex.I) := by
          push_cast
          ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
          Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      have h0 : Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((0 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = 1 :=
        hterm_even 0
      have h1 : Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = -1 :=
        hterm_odd 0
      have h2 : Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((2 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = 1 :=
        hterm_even 1
      have h4 : Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((4 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = 1 :=
        hterm_even 2
      have h6 : Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((6 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = 1 :=
        hterm_even 3
      have h7 : Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((7 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = -1 :=
        hterm_odd 3
      have h8 : Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((8 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = 1 :=
        hterm_even 4
      have h10 : Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((10 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = 1 :=
        hterm_even 5
      unfold fourierSum
      simp only [R, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
        or_self, not_false_eq_true]
      rw [h0, h1, h2, h4, h6, h7, h8, h10]
      norm_num
    rw [hsum, hRcard]
    norm_num

end DirichletHittingGap
