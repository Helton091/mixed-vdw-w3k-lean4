module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem T4 (Part 2a): Universal Twisted Fiber-Product 3-AP-Freeness

This module formalizes the audited & verified algebraic theorem `T4` Part 2a:
let `m ≥ 1` with `¬ (3 ∣ m)` (equivalently `Nat.Coprime 3 m`), let `A₀ : Finset (ZMod m)` be
cyclically 3-AP-free (`∀ a ∈ A₀, ∀ b ∈ A₀, ∀ c ∈ A₀, a + c = 2 * b → a = b ∧ b = c`), and let
`f : ZMod m → ZMod 3` be **arbitrary**. Define the twisted fiber product

  `A_f := {x : ZMod (3 * m) | π_m x ∈ A₀ ∧ π_3 x ≠ f (π_m x)}`

where `π_m : ZMod (3 * m) →+* ZMod m` and `π_3 : ZMod (3 * m) →+* ZMod 3` are the canonical
`ZMod.castHom` projections.

We prove:
1. `twistedFiberProduct_cyclicAP3Free`: `A_f` is **100% cyclically 3-AP-free** in `ZMod (3 * m)`.
2. `cyclicAP3Free_iff_periodic_lift`: for any `M ≥ 1`, `CyclicAP3Free A` holds iff every
   3-term arithmetic progression `(x, x + d, x + 2 * d)` in the `M`-periodic lift
   `{n : ℕ | (n : ZMod M) ∈ A}` satisfies `M ∣ d` (in particular, zero nontrivial 3-APs with
   `¬ (M ∣ d)`, zero 3-APs with `0 < d < M`, and zero nontrivial 3-APs in any interval of
   length `≤ 2 * M`).
3. `twistedFiberProduct_card`: `A_f.card = 2 * A₀.card` (exact cardinality via CRT
   `ZMod.chineseRemainder`).
4. `mod37_twistedFiberProduct_spec`: concrete specialization to `m = 37`, `3 * m = 111`, and the
   canonical 10-element orbit representative `A₀ = {0, 1, 3, 7, 17, 24, 25, 28, 29, 35} ⊆ ZMod 37`,
   showing that for EVERY `f : ZMod 37 → ZMod 3`, `A_f ⊆ ZMod 111` has size `20` and is
   100% cyclically 3-AP-free.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TwistedFiberProduct

/-- A finite subset `A ⊆ ZMod n` is cyclically 3-AP-free (periodic-lift convention) if every
solution to `a + c = 2 * b` with `a, b, c ∈ A` is trivial (`a = b ∧ b = c`). -/
def CyclicAP3Free {n : ℕ} (A : Finset (ZMod n)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b ∧ b = c

/-- Canonical ring projection `ZMod (3 * m) →+* ZMod m`. -/
def projMod (m : ℕ) : ZMod (3 * m) →+* ZMod m :=
  ZMod.castHom (dvd_mul_left m 3) (ZMod m)

/-- Canonical ring projection `ZMod (3 * m) →+* ZMod 3`. -/
def projThree (m : ℕ) : ZMod (3 * m) →+* ZMod 3 :=
  ZMod.castHom (dvd_mul_right 3 m) (ZMod 3)

/-- The twisted fiber product `A_f = {x : ZMod (3 * m) | π_m x ∈ A₀ ∧ π_3 x ≠ f (π_m x)}`. -/
def twistedFiberProduct {m : ℕ} [NeZero m]
    (A₀ : Finset (ZMod m)) (f : ZMod m → ZMod 3) : Finset (ZMod (3 * m)) :=
  Finset.univ.filter fun x => projMod m x ∈ A₀ ∧ projThree m x ≠ f (projMod m x)

/-- `¬ (3 ∣ m)` is equivalent to `Nat.Coprime 3 m`. -/
theorem coprime_three_iff_not_dvd (m : ℕ) : Nat.Coprime 3 m ↔ ¬ (3 ∣ m) :=
  Nat.Prime.coprime_iff_not_dvd (by decide)

/-- Every 2-element subset of `ZMod 3` (avoiding a single residue `r`) is cyclically 3-AP-free. -/
theorem zmod3_avoid_one_ap3_free :
    ∀ r a b c : ZMod 3, a ≠ r → b ≠ r → c ≠ r → a + c = 2 * b → a = b ∧ b = c := by
  decide

private lemma chineseRemainder_fst {m : ℕ} (h : Nat.Coprime 3 m) (x : ZMod (3 * m)) :
    (ZMod.chineseRemainder h x).1 = projThree m x := by
  simp [ZMod.chineseRemainder, projThree, ZMod.castHom_apply]

private lemma chineseRemainder_snd {m : ℕ} (h : Nat.Coprime 3 m) (x : ZMod (3 * m)) :
    (ZMod.chineseRemainder h x).2 = projMod m x := by
  simp [ZMod.chineseRemainder, projMod, ZMod.castHom_apply]

/-- **Theorem T4 Part 2a (i) — Universal Cyclic 3-AP-Freeness**:
For any `m` with `¬ (3 ∣ m)`, any cyclically 3-AP-free `A₀ : Finset (ZMod m)`, and any
arbitrary fiber map `f : ZMod m → ZMod 3`, the twisted fiber product `A_f ⊆ ZMod (3 * m)`
is 100% cyclically 3-AP-free. -/
theorem twistedFiberProduct_cyclicAP3Free {m : ℕ} [NeZero m] (h3 : ¬ (3 ∣ m))
    (A₀ : Finset (ZMod m)) (hA₀ : CyclicAP3Free A₀) (f : ZMod m → ZMod 3) :
    CyclicAP3Free (twistedFiberProduct A₀ f) := by
  have hcop : Nat.Coprime 3 m := (coprime_three_iff_not_dvd m).mpr h3
  intro x hx y hy z hz hsum
  simp only [twistedFiberProduct, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  have hsum_m : projMod m x + projMod m z = 2 * projMod m y := by
    have h := congrArg (projMod m) hsum
    simpa [map_add, map_mul, map_ofNat] using h
  have ⟨hxy_m, hyz_m⟩ := hA₀ (projMod m x) hx.1 (projMod m y) hy.1 (projMod m z) hz.1 hsum_m
  have hsum_3 : projThree m x + projThree m z = 2 * projThree m y := by
    have h := congrArg (projThree m) hsum
    simpa [map_add, map_mul, map_ofNat] using h
  have hx3 : projThree m x ≠ f (projMod m y) := by rw [← hxy_m]; exact hx.2
  have hy3 : projThree m y ≠ f (projMod m y) := hy.2
  have hz3 : projThree m z ≠ f (projMod m y) := by rw [hyz_m]; exact hz.2
  have ⟨hxy_3, hyz_3⟩ := zmod3_avoid_one_ap3_free (f (projMod m y)) _ _ _ hx3 hy3 hz3 hsum_3
  have hxy : x = y := (ZMod.chineseRemainder hcop).injective (Prod.ext
    (by rw [chineseRemainder_fst, chineseRemainder_fst, hxy_3])
    (by rw [chineseRemainder_snd, chineseRemainder_snd, hxy_m]))
  have hyz : y = z := (ZMod.chineseRemainder hcop).injective (Prod.ext
    (by rw [chineseRemainder_fst, chineseRemainder_fst, hyz_3])
    (by rw [chineseRemainder_snd, chineseRemainder_snd, hyz_m]))
  exact ⟨hxy, hyz⟩

/-- **Theorem T4 Part 2a (ii) — Exact Cardinality via CRT**:
For any `m` with `¬ (3 ∣ m)`, any `A₀ : Finset (ZMod m)`, and any `f : ZMod m → ZMod 3`,
`(twistedFiberProduct A₀ f).card = 2 * A₀.card`. -/
theorem twistedFiberProduct_card {m : ℕ} [NeZero m] (h3 : ¬ (3 ∣ m))
    (A₀ : Finset (ZMod m)) (f : ZMod m → ZMod 3) :
    (twistedFiberProduct A₀ f).card = 2 * A₀.card := by
  have hcop : Nat.Coprime 3 m := (coprime_three_iff_not_dvd m).mpr h3
  let e : ZMod (3 * m) ≃+* ZMod 3 × ZMod m := ZMod.chineseRemainder hcop
  let T : Finset (ZMod 3 × ZMod m) :=
    Finset.univ.filter fun p => p.2 ∈ A₀ ∧ p.1 ≠ f p.2
  have hcard_eq : (twistedFiberProduct A₀ f).card = T.card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [twistedFiberProduct, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, e,
        chineseRemainder_fst, chineseRemainder_snd]
      exact hx
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [twistedFiberProduct, Finset.mem_filter, Finset.mem_univ, true_and]
      have hfst : projThree m (e.symm p) = p.1 := by
        rw [← chineseRemainder_fst hcop]
        exact congrArg Prod.fst (e.apply_symm_apply p)
      have hsnd : projMod m (e.symm p) = p.2 := by
        rw [← chineseRemainder_snd hcop]
        exact congrArg Prod.snd (e.apply_symm_apply p)
      rw [hfst, hsnd]
      exact hp
  rw [hcard_eq]
  have hT_eq : T = A₀.biUnion fun y => ((Finset.univ : Finset (ZMod 3)).erase (f y)).map
      ⟨fun r => (r, y), fun _ _ h => congrArg Prod.fst h⟩ := by
    ext ⟨r, y⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨hy, hr⟩
      exact ⟨y, hy, r, hr, rfl⟩
    · rintro ⟨y', hy', r', hr', heq⟩
      cases heq
      exact ⟨hy', hr'⟩
  rw [hT_eq, Finset.card_biUnion]
  · simp only [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, Finset.sum_const, smul_eq_mul]
    ring
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨r₁, _, rfl⟩
    rcases hp₂ with ⟨r₂, _, heq⟩
    exact hne (congrArg Prod.snd heq).symm

/-- **Exact Characterization of Periodic-Lift 3-AP-Freeness**:
For any `M ≥ 1` and `A : Finset (ZMod M)`, `CyclicAP3Free A` holds iff every integer 3-AP
`(x, x + d, x + 2 * d)` in the `M`-periodic lift `{n : ℕ | (n : ZMod M) ∈ A}` has step `M ∣ d`.
In particular, there are zero 3-APs with `¬ (M ∣ d)` (e.g., distinct residues mod `M`, or
`0 < d < M`, or inside any interval of length `≤ 2 * M`). -/
theorem cyclicAP3Free_iff_periodic_lift {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    CyclicAP3Free A ↔
      ∀ x d : ℕ, (x : ZMod M) ∈ A → ((x + d : ℕ) : ZMod M) ∈ A →
        ((x + 2 * d : ℕ) : ZMod M) ∈ A → M ∣ d := by
  constructor
  · intro hA x d hx hxd hx2d
    have hsum : (x : ZMod M) + ((x + 2 * d : ℕ) : ZMod M) = 2 * ((x + d : ℕ) : ZMod M) := by
      push_cast
      ring
    have ⟨heq, _⟩ := hA _ hx _ hxd _ hx2d hsum
    have hd0 : (d : ZMod M) = 0 := by
      push_cast at heq
      linear_combination -heq
    exact (ZMod.natCast_eq_zero_iff d M).mp hd0
  · intro hLift a ha b hb c hc hsum
    let x : ℕ := a.val
    let d : ℕ := (b - a).val
    have hx : (x : ZMod M) = a := ZMod.natCast_zmod_val a
    have hxd : ((x + d : ℕ) : ZMod M) = b := by
      push_cast [x, d]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hx2d : ((x + 2 * d : ℕ) : ZMod M) = c := by
      push_cast [x, d]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      linear_combination -hsum
    have hdvd : M ∣ d := hLift x d (hx.symm ▸ ha) (hxd.symm ▸ hb) (hx2d.symm ▸ hc)
    have hd0 : (d : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff d M).mpr hdvd
    have hba : b - a = 0 := by
      simpa [d, ZMod.natCast_zmod_val] using hd0
    have hab : a = b := (sub_eq_zero.mp hba).symm
    have hbc : b = c := by linear_combination -hsum + hab
    exact ⟨hab, hbc⟩

/-- **Periodic-Lift Corollary for Twisted Fiber Products**:
The `3 * m`-periodic lift of `A_f = twistedFiberProduct A₀ f` to `ℕ` contains zero integer
3-APs `(x, x + d, x + 2 * d)` with `¬ ((3 * m) ∣ d)` (and hence zero nontrivial integer 3-APs
of step `0 < d < 3 * m`, or inside any interval `[L, L + 6 * m - 1]`). -/
theorem twistedFiberProduct_periodic_lift_no_ap3 {m : ℕ} [NeZero m] (h3 : ¬ (3 ∣ m))
    (A₀ : Finset (ZMod m)) (hA₀ : CyclicAP3Free A₀) (f : ZMod m → ZMod 3)
    {x d : ℕ} (hndvd : ¬ ((3 * m) ∣ d))
    (hx : (x : ZMod (3 * m)) ∈ twistedFiberProduct A₀ f)
    (hxd : ((x + d : ℕ) : ZMod (3 * m)) ∈ twistedFiberProduct A₀ f)
    (hx2d : ((x + 2 * d : ℕ) : ZMod (3 * m)) ∈ twistedFiberProduct A₀ f) : False :=
  hndvd ((cyclicAP3Free_iff_periodic_lift _).mp
    (twistedFiberProduct_cyclicAP3Free h3 A₀ hA₀ f) x d hx hxd hx2d)

/-- Periodic-lift corollary on any interval of length `≤ 6 * m`: zero nontrivial integer 3-APs. -/
theorem twistedFiberProduct_periodic_lift_no_ap3_in_window {m : ℕ} [NeZero m] (h3 : ¬ (3 ∣ m))
    (A₀ : Finset (ZMod m)) (hA₀ : CyclicAP3Free A₀) (f : ZMod m → ZMod 3)
    {L x d : ℕ} (hLx : L ≤ x) (hd : 0 < d) (hhi : x + 2 * d < L + 6 * m)
    (hx : (x : ZMod (3 * m)) ∈ twistedFiberProduct A₀ f)
    (hxd : ((x + d : ℕ) : ZMod (3 * m)) ∈ twistedFiberProduct A₀ f)
    (hx2d : ((x + 2 * d : ℕ) : ZMod (3 * m)) ∈ twistedFiberProduct A₀ f) : False := by
  have hlt : d < 3 * m := by omega
  have hndvd : ¬ ((3 * m) ∣ d) := Nat.not_dvd_of_pos_of_lt hd hlt
  exact twistedFiberProduct_periodic_lift_no_ap3 h3 A₀ hA₀ f hndvd hx hxd hx2d

/-- Canonical 10-element cyclically 3-AP-free set `A₀ ⊆ ZMod 37` from Theorem T4. -/
def A0_mod37 : Finset (ZMod 37) :=
  {0, 1, 3, 7, 17, 24, 25, 28, 29, 35}

theorem A0_mod37_card : A0_mod37.card = 10 := by
  decide

theorem A0_mod37_cyclicAP3Free : CyclicAP3Free A0_mod37 := by
  unfold CyclicAP3Free
  decide

/-- **Concrete `20/111` Specialization of T4 Part 2a**:
For EVERY fiber map `f : ZMod 37 → ZMod 3`, `twistedFiberProduct A0_mod37 f : Finset (ZMod 111)`
has cardinality exactly `20` and is 100% cyclically 3-AP-free in `ZMod 111`. -/
theorem mod37_twistedFiberProduct_spec (f : ZMod 37 → ZMod 3) :
    (twistedFiberProduct A0_mod37 f).card = 20 ∧
      CyclicAP3Free (twistedFiberProduct A0_mod37 f) := by
  have h3 : ¬ (3 ∣ 37) := by decide
  refine ⟨?_, twistedFiberProduct_cyclicAP3Free h3 A0_mod37 A0_mod37_cyclicAP3Free f⟩
  rw [twistedFiberProduct_card h3 A0_mod37 f, A0_mod37_card]

end TwistedFiberProduct
