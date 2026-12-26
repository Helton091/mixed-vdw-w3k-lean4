module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Canonical Definitions and Equivalences for Mixed van der Waerden Numbers `W(3, k)`

This module establishes:
1. The exact `google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/14.lean`,
   namespace `Green14`) definitions of `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`,
   `Green14.mixedMonoAPGuaranteeSet`, and `Green14.W`.
2. Textbook-faithful elementary definitions in `VdWLowerBounds`:
   `HasMonoAP`, `IsVanDerWaerdenForcing`, `good`, and `ExistsAvoidColoring`.
3. Kernel-verified equivalences bridging all four formulations, upward closure of the forcing set,
   and finite nonemptiness via Mathlib's Hales--Jewett theorem
   (`Combinatorics.Line.exists_mono_in_high_dimension`, following the standard `Green14`
   bridge pattern due to Dominic Dabish, Apache-2.0).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

variable {α : Type*} [AddCommMonoid α]

/-- `s` is an arithmetic progression of length `l` with first term `a` and common difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is an arithmetic progression of length `l`, for some first term and common difference. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

namespace Green14

/-- The set of interval lengths `N` forcing either a colour-`0` `k`-term arithmetic progression or
a colour-`1` `r`-term arithmetic progression in every 2-colouring of `{1, ..., N}`. -/
def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

/-- The 2-colour mixed van der Waerden number `W(k, r) = w(2; k, r)`. -/
noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

end Green14

namespace VdWLowerBounds

open scoped Classical

/-- A 2-colouring `f : ℕ → Fin 2` contains a monochromatic arithmetic progression of length `len`
and colour `c` inside `{1, ..., N}` (with positive common difference `d > 0`). -/
def HasMonoAP (f : ℕ → Fin 2) (N len : ℕ) (c : Fin 2) : Prop :=
  ∃ x d : ℕ, 1 ≤ x ∧ 0 < d ∧ ∀ i : ℕ, i < len → x + i * d ≤ N ∧ f (x + i * d) = c

/-- Every 2-colouring of `{1, ..., N}` forces a colour-`0` `k₀`-AP or a colour-`1` `k₁`-AP. -/
def IsVanDerWaerdenForcing (N k₀ k₁ : ℕ) : Prop :=
  ∀ f : ℕ → Fin 2, HasMonoAP f N k₀ 0 ∨ HasMonoAP f N k₁ 1

/-- The exact forcing predicate `good N k₁` used in the OurGoldbachProofs benchmark. -/
def good (N k₁ : ℕ) : Prop :=
  ∀ f : ℕ → Fin 2, ∃ b : Fin 2, ∃ x d : ℕ, 1 ≤ x ∧ 0 < d ∧
    ∀ i : ℕ, i < (if b = 0 then 3 else k₁) → x + i * d ≤ N ∧ f (x + i * d) = b

/-- Zero-loophole witness predicate: there exists a 2-colouring of `{1, ..., N}` avoiding both
red (`0`) 3-term arithmetic progressions and blue (`1`) `k`-term arithmetic progressions. -/
def ExistsAvoidColoring (N k : ℕ) : Prop :=
  ∃ f : ℕ → Fin 2,
    (∀ x d : ℕ, 1 ≤ x → 0 < d → x + 2 * d ≤ N →
      ¬ (f x = 0 ∧ f (x + d) = 0 ∧ f (x + 2 * d) = 0)) ∧
    (∀ x d : ℕ, 1 ≤ x → 0 < d → x + (k - 1) * d ≤ N →
      ¬ (∀ i : ℕ, i < k → f (x + i * d) = 1))

/-- `good N k₁` is logically equivalent to `IsVanDerWaerdenForcing N 3 k₁`. -/
theorem good_iff_isVanDerWaerdenForcing (N k₁ : ℕ) :
    good N k₁ ↔ IsVanDerWaerdenForcing N 3 k₁ := by
  constructor
  · intro h f
    obtain ⟨b, x, d, hx, hd, hap⟩ := h f
    fin_cases b
    · left
      exact ⟨x, d, hx, hd, fun i hi => by simpa using hap i (by simpa using hi)⟩
    · right
      exact ⟨x, d, hx, hd, fun i hi => by simpa using hap i (by simpa using hi)⟩
  · intro h f
    rcases h f with ⟨x, d, hx, hd, hap⟩ | ⟨x, d, hx, hd, hap⟩
    · exact ⟨0, x, d, hx, hd, fun i hi => by simpa using hap i (by simpa using hi)⟩
    · exact ⟨1, x, d, hx, hd, fun i hi => by simpa using hap i (by simpa using hi)⟩

/-- Refuting `IsVanDerWaerdenForcing N 3 k` is equivalent to exhibiting a valid avoiding colouring
`ExistsAvoidColoring N k` (for `k ≥ 1`). -/
theorem not_isVanDerWaerdenForcing_iff_existsAvoidColoring (N k : ℕ) (hk : 1 ≤ k) :
    ¬ IsVanDerWaerdenForcing N 3 k ↔ ExistsAvoidColoring N k := by
  constructor
  · intro hnot
    unfold IsVanDerWaerdenForcing at hnot
    have hne : ∃ f : ℕ → Fin 2, ¬ HasMonoAP f N 3 0 ∧ ¬ HasMonoAP f N k 1 := by
      by_contra hall
      apply hnot
      intro f
      by_cases h0 : HasMonoAP f N 3 0
      · exact Or.inl h0
      · by_cases h1 : HasMonoAP f N k 1
        · exact Or.inr h1
        · exact False.elim (hall ⟨f, h0, h1⟩)
    obtain ⟨f, hno0, hno1⟩ := hne
    refine ⟨f, ?_, ?_⟩
    · intro x d hx hd hle ⟨h0, h1, h2⟩
      apply hno0
      refine ⟨x, d, hx, hd, fun i hi => ?_⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact ⟨by omega, by simpa using h0⟩
      · exact ⟨by omega, by simpa using h1⟩
      · exact ⟨by omega, by simpa using h2⟩
    · intro x d hx hd hle hall
      apply hno1
      refine ⟨x, d, hx, hd, fun i hi => ?_⟩
      have hmul : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      exact ⟨by omega, hall i hi⟩
  · rintro ⟨f, hnoRed, hnoBlue⟩ hforce
    rcases hforce f with ⟨x, d, hx, hd, hap⟩ | ⟨x, d, hx, hd, hap⟩
    · have h0 := hap 0 (by omega)
      have h1 := hap 1 (by omega)
      have h2 := hap 2 (by omega)
      exact hnoRed x d hx hd h2.1 ⟨by simpa using h0.2, by simpa using h1.2, h2.2⟩
    · have hlast := hap (k - 1) (by omega)
      exact hnoBlue x d hx hd hlast.1 (fun i hi => (hap i hi).2)

/-- For `len ≥ 2`, the `Set.IsAPOfLength` formulation on `Icc 1 N` is equivalent to `HasMonoAP`. -/
theorem exists_isAPOfLength_iff_hasMonoAP (N len : ℕ) (hlen : 2 ≤ len)
    (f : ℕ → Fin 2) (c : Fin 2) :
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength len ∧ ∀ x ∈ s, f x.1 = c) ↔
      HasMonoAP f N len c := by
  constructor
  · rintro ⟨s, ⟨a, d, hcard, heq⟩, hs⟩
    have mem (i : ℕ) (hi : i < len) : ∃ x ∈ s, (x : ℕ) = a + i * d := by
      have hmem : a + i * d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
        rw [heq]
        exact ⟨i, by exact_mod_cast hi, by simp⟩
      simpa using hmem
    obtain ⟨u, v, hu, hv, huv⟩ := one_lt_encard_iff.1
      (by rw [← ENat.card_coe_set_eq, hcard]; exact_mod_cast hlen)
    rw [heq] at hu hv
    obtain ⟨i, -, rfl⟩ := hu
    obtain ⟨j, -, rfl⟩ := hv
    have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => huv (by simp [h0])
    obtain ⟨x0, -, hx0⟩ := mem 0 (by omega)
    have ha : 1 ≤ a := by
      have := x0.2.1
      omega
    refine ⟨a, d, ha, hd, fun t ht => ?_⟩
    obtain ⟨xt, hxt_mem, hxt_eq⟩ := mem t ht
    refine ⟨?_, ?_⟩
    · have := xt.2.2
      omega
    · rw [← hxt_eq]
      exact hs xt hxt_mem
  · rintro ⟨x, d, hx, hd, hap⟩
    let val (i : Fin len) : ℕ := x + i.1 * d
    let pt (i : Fin len) : Icc 1 N := ⟨val i, by
      have hle := (hap i.1 i.2).1
      dsimp only [val]
      exact ⟨by omega, hle⟩⟩
    have hinj : Function.Injective val := by
      intro i j hij
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (by simpa [val] using hij))
    let s : Finset (Icc 1 N) := Finset.univ.image pt
    have hs_set : ({(s' : ℕ) | s' ∈ s} : Set ℕ) = Set.range val := by
      ext z
      simp [s, pt, Set.mem_range]
    refine ⟨s, ?_, ?_⟩
    · rw [hs_set]
      refine ⟨x, d, ?_, ?_⟩
      · rw [ENat.card_coe_set_eq, ← Set.image_univ, hinj.encard_image]
        simp
      · ext z
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i.1, by exact_mod_cast i.2, by simp [val]⟩
        · rintro ⟨n, hn, rfl⟩
          exact ⟨⟨n, by exact_mod_cast hn⟩, by simp [val]⟩
    · intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      exact (hap i.1 i.2).2

/-- For `k, r ≥ 2`, `N ∈ Green14.mixedMonoAPGuaranteeSet k r` iff `IsVanDerWaerdenForcing N k r`. -/
theorem mem_mixedMonoAPGuaranteeSet_iff_isVanDerWaerdenForcing
    (N k r : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) :
    N ∈ Green14.mixedMonoAPGuaranteeSet k r ↔ IsVanDerWaerdenForcing N k r := by
  constructor
  · intro hN f
    rcases hN (fun x => f x.1) with h0 | h1
    · exact Or.inl ((exists_isAPOfLength_iff_hasMonoAP N k hk f 0).mp h0)
    · exact Or.inr ((exists_isAPOfLength_iff_hasMonoAP N r hr f 1).mp h1)
  · intro hforce coloring
    let f : ℕ → Fin 2 := fun n => if h : n ∈ Icc 1 N then coloring ⟨n, h⟩ else 0
    have hf : ∀ x : Icc 1 N, f x.1 = coloring x := fun x => by
      dsimp only [f]
      split_ifs with h
      · rfl
      · exact absurd x.2 h
    rcases hforce f with h0 | h1
    · left
      obtain ⟨s, hap, hs⟩ := (exists_isAPOfLength_iff_hasMonoAP N k hk f 0).mpr h0
      exact ⟨s, hap, fun x hx => by rw [← hf x]; exact hs x hx⟩
    · right
      obtain ⟨s, hap, hs⟩ := (exists_isAPOfLength_iff_hasMonoAP N r hr f 1).mpr h1
      exact ⟨s, hap, fun x hx => by rw [← hf x]; exact hs x hx⟩

/-- `Green14.mixedMonoAPGuaranteeSet k r` is upward closed in `N`. -/
theorem mixedMonoAPGuaranteeSet_upward_closed {M N k r : ℕ} (hMN : M ≤ N)
    (hM : M ∈ Green14.mixedMonoAPGuaranteeSet k r) :
    N ∈ Green14.mixedMonoAPGuaranteeSet k r := by
  intro coloring
  let incl : Icc 1 M → Icc 1 N := fun x => ⟨x.1, x.2.1, le_trans x.2.2 hMN⟩
  have hlift : ∀ (s : Finset (Icc 1 M)),
      ({(s' : ℕ) | s' ∈ s.image incl} : Set ℕ) = {(s' : ℕ) | s' ∈ s} := by
    intro s
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨incl x, Finset.mem_image_of_mem incl hx, rfl⟩
  rcases hM (fun x => coloring (incl x)) with ⟨s, hap, hs⟩ | ⟨s, hap, hs⟩
  · left
    refine ⟨s.image incl, by rwa [hlift s], fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hs x hx
  · right
    refine ⟨s.image incl, by rwa [hlift s], fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hs x hx

/-- Finite existence: `Green14.mixedMonoAPGuaranteeSet k r` is always nonempty,
proved via Mathlib's Hales--Jewett theorem. -/
theorem mixedMonoAPGuaranteeSet_nonempty (k r : ℕ) :
    (Green14.mixedMonoAPGuaranteeSet k r).Nonempty := by
  let m := max k r
  obtain ⟨ι, instι, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin m) (Fin 2)
  let _ : Fintype ι := instι
  let N := Fintype.card ι * (m - 1) + 1
  let wordPoint (v : ι → Fin m) : Icc 1 N :=
    ⟨1 + ∑ i, (v i : ℕ), by
      have bound : ∑ i, (v i : ℕ) ≤ ∑ _i : ι, (m - 1) :=
        Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (v i).isLt
      rw [show (∑ _i : ι, (m - 1)) = Fintype.card ι * (m - 1) by simp] at bound
      dsimp [N]
      constructor <;> omega⟩
  refine ⟨N, fun coloring => ?_⟩
  obtain ⟨line, color, mono⟩ := hι (fun v => coloring (wordPoint v))
  let d : ℕ := ∑ i, if line.idxFun i = none then 1 else 0
  let b : ℕ := ∑ i, ((line.idxFun i).map Fin.val).getD 0
  have pos : 0 < d := by
    obtain ⟨i, hi⟩ := line.proper
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ _, by simp [hi]⟩
  have linear (x : Fin m) : ∑ i, (line x i : ℕ) = b + (x : ℕ) * d := by
    dsimp only [b, d]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : line.idxFun i <;> simp [Combinatorics.Line.coe_apply, h]
  have build (q : ℕ) (hq : q ≤ m) : ∃ s : Finset (Icc 1 N),
      ({(z : ℕ) | z ∈ s}).IsAPOfLength q ∧ ∀ z ∈ s, coloring z = color := by
    let point (i : Fin q) := wordPoint (line (Fin.castLE hq i))
    let value (i : Fin q) := 1 + b + i.val * d
    have val (i : Fin q) : (point i : ℕ) = value i := by
      change 1 + (∑ j, (line (Fin.castLE hq i) j : ℕ)) = 1 + b + i.val * d
      rw [linear]
      simp [Nat.add_assoc]
    have inj : Function.Injective value := by
      intro i j hij
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right pos (by simpa [value] using hij))
    let s := Finset.univ.image point
    have es : ({(z : ℕ) | z ∈ s} : Set ℕ) = Set.range value := by
      ext z
      simp [s, ← val, Set.mem_range]
    refine ⟨s, ?_, ?_⟩
    · rw [es]
      refine ⟨1 + b, d, ?_, ?_⟩
      · rw [ENat.card_coe_set_eq, ← Set.image_univ, inj.encard_image]
        simp
      · ext z
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i.val, by exact_mod_cast i.isLt, by simp [value]⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, by exact_mod_cast hi⟩, by simp [value]⟩
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact mono (Fin.castLE hq i)
  fin_cases color
  · exact Or.inl (build k (le_max_left k r))
  · exact Or.inr (build r (le_max_right k r))

/-- Core lower-bound theorem: if `{1, ..., N}` is not forcing for `(k, r)` (`k, r ≥ 2`),
then `Green14.W k r > N`. -/
theorem W_gt_of_not_forcing {N k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hNot : ¬ IsVanDerWaerdenForcing N k r) :
    Green14.W k r > N := by
  have hNotMem : N ∉ Green14.mixedMonoAPGuaranteeSet k r := by
    rwa [mem_mixedMonoAPGuaranteeSet_iff_isVanDerWaerdenForcing N k r hk hr]
  have hle : N + 1 ≤ Green14.W k r := by
    refine le_csInf (mixedMonoAPGuaranteeSet_nonempty k r) fun M hM => ?_
    by_contra hlt
    have hMN : M ≤ N := by omega
    exact hNotMem (mixedMonoAPGuaranteeSet_upward_closed hMN hM)
  omega

end VdWLowerBounds
