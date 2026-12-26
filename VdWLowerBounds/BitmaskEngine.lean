module

public import VdWLowerBounds.Definitions
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Shifted-`Nat` Bitmask Verification Engine for Mixed van der Waerden Lower Bounds

Pure kernel-computable verifier (`decide +kernel`, zero `sorry`, zero `native_decide`) certifying
that a red bitmask `R : ℕ` on `{1, ..., N}` (bit `n - 1` set iff `n` is coloured red / `0`)
avoids both red 3-term arithmetic progressions and blue `k`-term arithmetic progressions.

Includes early-exit shifted intersection for blue `k`-APs and full soundness bridges to:
- `VdWLowerBounds.ExistsAvoidColoring N k`
- `¬ VdWLowerBounds.IsVanDerWaerdenForcing N 3 k`
- `¬ VdWLowerBounds.good N k`
- `Green14.W 3 k > N`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace VdWLowerBounds

/-- Colouring encoded by red bitmask `R` on `{1, ..., N}`:
bit `n - 1` set gives colour `0` (red), otherwise `1` (blue). -/
def col (R N n : ℕ) : Fin 2 :=
  if 1 ≤ n ∧ n ≤ N ∧ R.testBit (n - 1) then 0 else 1

/-- Blue bitmask on `{0, ..., N - 1}` obtained by flipping all `N` bits below `2^N`. -/
def blueMask (R N : ℕ) : ℕ :=
  (2 ^ N - 1) ^^^ R

/-- Early-exit tail-recursive intersection of shifted copies `B >>> (step + i * d)`
for `0 ≤ i < rem`, starting from accumulator `acc`. -/
def blueMaskKAux (B d : ℕ) (acc : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => acc
  | step, rem + 1 =>
    if acc == 0 then 0
    else blueMaskKAux B d (acc &&& (B >>> step)) (step + d) rem

/-- Intersect shifted copies `B, B >>> d, ..., B >>> (m * d)`. -/
def blueMaskK (B d m : ℕ) : ℕ :=
  blueMaskKAux B d B d m

/-- Check that `R` contains no 3-term arithmetic progression with step `1 ≤ d ≤ m`. -/
def noRedAP3Aux (R : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    ((R &&& (R >>> (d + 1)) &&& (R >>> (2 * (d + 1)))) == 0) && noRedAP3Aux R d

/-- Check that `R` contains no 3-term arithmetic progression inside `{0, ..., N - 1}`. -/
def noRedAP3 (R N : ℕ) : Bool :=
  noRedAP3Aux R ((N - 1) / 2)

/-- Check that `B` contains no `k`-term arithmetic progression with step `1 ≤ d ≤ m`. -/
def noBlueAPKAux (B k : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    (blueMaskK B (d + 1) (k - 1) == 0) && noBlueAPKAux B k d

/-- Check that `B` contains no `k`-term arithmetic progression inside `{0, ..., N - 1}`. -/
def noBlueAPK (B N k : ℕ) : Bool :=
  noBlueAPKAux B k ((N - 1) / (k - 1))

theorem noRedAP3Aux_sound (R : ℕ) :
    ∀ m d, noRedAP3Aux R m = true → 1 ≤ d → d ≤ m →
      R &&& (R >>> d) &&& (R >>> (2 * d)) = 0
  | 0, _, _, hd1, hdm => by omega
  | m + 1, d, h, hd1, hdm => by
    simp only [noRedAP3Aux, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
    · exact h.1
    · exact noRedAP3Aux_sound R m d h.2 hd1 (by omega)

theorem noBlueAPKAux_sound (B k : ℕ) :
    ∀ m d, noBlueAPKAux B k m = true → 1 ≤ d → d ≤ m →
      blueMaskK B d (k - 1) = 0
  | 0, _, _, hd1, hdm => by omega
  | m + 1, d, h, hd1, hdm => by
    simp only [noBlueAPKAux, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
    · exact h.1
    · exact noBlueAPKAux_sound B k m d h.2 hd1 (by omega)

theorem testBit_blueMaskKAux (B d j : ℕ) :
    ∀ rem step acc,
      acc.testBit j = true →
      (∀ i < rem, B.testBit (j + (step + i * d)) = true) →
      (blueMaskKAux B d acc step rem).testBit j = true
  | 0, _, _, hacc, _ => hacc
  | rem + 1, step, acc, hacc, hbits => by
    unfold blueMaskKAux
    have hne : (acc == 0) = false := by
      cases h : (acc == 0)
      · rfl
      · rw [beq_iff_eq] at h
        subst h
        simp at hacc
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply testBit_blueMaskKAux B d j rem (step + d) (acc &&& (B >>> step))
    · simp only [Nat.testBit_and, Nat.testBit_shiftRight, hacc, Bool.true_and]
      have h0 := hbits 0 (Nat.zero_lt_succ rem)
      simpa [Nat.add_comm] using h0
    · intro i hi
      have hi' := hbits (i + 1) (Nat.succ_lt_succ hi)
      have heq : j + (step + d + i * d) = j + (step + (i + 1) * d) := by
        rw [Nat.succ_mul]
        omega
      rw [heq]
      exact hi'

theorem testBit_blueMaskK (B d j m : ℕ)
    (h : ∀ i ≤ m, B.testBit (j + i * d) = true) :
    (blueMaskK B d m).testBit j = true := by
  unfold blueMaskK
  apply testBit_blueMaskKAux B d j m d B
  · simpa using h 0 (Nat.zero_le m)
  · intro i hi
    have hi' := h (i + 1) (by omega)
    have heq : j + (d + i * d) = j + (i + 1) * d := by
      rw [Nat.succ_mul]
      omega
    rw [heq]
    exact hi'

theorem testBit_blueMask (R N j : ℕ) (hj : j < N) :
    (blueMask R N).testBit j = !(R.testBit j) := by
  simp [blueMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hj]

theorem testBit_of_col_zero {R N n : ℕ} (hc : col R N n = 0) :
    R.testBit (n - 1) = true := by
  unfold col at hc
  split_ifs at hc with hcond
  · exact hcond.2.2
  · exact absurd hc (by decide)

theorem testBit_of_col_one {R N n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ N) (hc : col R N n = 1) :
    R.testBit (n - 1) = false := by
  unfold col at hc
  split_ifs at hc with hcond
  · exact absurd hc (by decide)
  · cases hb : R.testBit (n - 1)
    · rfl
    · exact absurd ⟨h1, hN, hb⟩ hcond

/-- Primary soundness bridge: passing the kernel bitmask checks proves
`¬ IsVanDerWaerdenForcing N 3 k`. -/
theorem not_isVanDerWaerdenForcing_of_bitmask (R N k : ℕ) (hk : 2 ≤ k)
    (hRed : noRedAP3 R N = true)
    (hBlue : noBlueAPK (blueMask R N) N k = true) :
    ¬ IsVanDerWaerdenForcing N 3 k := by
  intro hforce
  rcases hforce (col R N) with ⟨x, d, hx, hd, hap⟩ | ⟨x, d, hx, hd, hap⟩
  · have h0 := hap 0 (by omega)
    have h1 := hap 1 (by omega)
    have h2 := hap 2 (by omega)
    have ht0 : R.testBit (x - 1) = true :=
      testBit_of_col_zero (by simpa using h0.2)
    have ht1 : R.testBit ((x - 1) + d) = true := by
      have := testBit_of_col_zero h1.2
      rwa [show x + 1 * d - 1 = (x - 1) + d by omega] at this
    have ht2 : R.testBit ((x - 1) + 2 * d) = true := by
      have := testBit_of_col_zero h2.2
      rwa [show x + 2 * d - 1 = (x - 1) + 2 * d by omega] at this
    have hd_le : d ≤ (N - 1) / 2 := by
      have := h2.1
      omega
    have hzero : R &&& (R >>> d) &&& (R >>> (2 * d)) = 0 :=
      noRedAP3Aux_sound R ((N - 1) / 2) d hRed (by omega) hd_le
    have hbit := congrArg (fun m => m.testBit (x - 1)) hzero
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at hbit
    rw [Nat.add_comm d (x - 1), Nat.add_comm (2 * d) (x - 1), ht0, ht1, ht2] at hbit
    exact Bool.noConfusion hbit
  · have hblue_bits : ∀ i ≤ k - 1, (blueMask R N).testBit ((x - 1) + i * d) = true := by
      intro i hi
      have hi_ap := hap i (by omega)
      have hrf : R.testBit ((x - 1) + i * d) = false := by
        have := testBit_of_col_one (by omega) hi_ap.1 hi_ap.2
        rwa [show x + i * d - 1 = (x - 1) + i * d by omega] at this
      have hjN : (x - 1) + i * d < N := by
        have := hi_ap.1
        omega
      rw [testBit_blueMask R N ((x - 1) + i * d) hjN, hrf]
      rfl
    have hmask_bit : (blueMaskK (blueMask R N) d (k - 1)).testBit (x - 1) = true :=
      testBit_blueMaskK (blueMask R N) d (x - 1) (k - 1) hblue_bits
    have hlast := hap (k - 1) (by omega)
    have hd_le : d ≤ (N - 1) / (k - 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have : (k - 1) * d ≤ N - 1 := by
        have := hlast.1
        omega
      rwa [Nat.mul_comm]
    have hzero : blueMaskK (blueMask R N) d (k - 1) = 0 :=
      noBlueAPKAux_sound (blueMask R N) k ((N - 1) / (k - 1)) d hBlue (by omega) hd_le
    rw [hzero, Nat.zero_testBit] at hmask_bit
    exact Bool.noConfusion hmask_bit

/-- Soundness corollary: bitmask check directly yields `ExistsAvoidColoring N k`. -/
theorem existsAvoidColoring_of_bitmask (R N k : ℕ) (hk : 2 ≤ k)
    (hRed : noRedAP3 R N = true)
    (hBlue : noBlueAPK (blueMask R N) N k = true) :
    ExistsAvoidColoring N k :=
  (not_isVanDerWaerdenForcing_iff_existsAvoidColoring N k (by omega)).mp
    (not_isVanDerWaerdenForcing_of_bitmask R N k hk hRed hBlue)

/-- Soundness corollary: bitmask check directly refutes `good N k`. -/
theorem not_good_of_bitmask (R N k : ℕ) (hk : 2 ≤ k)
    (hRed : noRedAP3 R N = true)
    (hBlue : noBlueAPK (blueMask R N) N k = true) :
    ¬ good N k :=
  fun hg =>
    not_isVanDerWaerdenForcing_of_bitmask R N k hk hRed hBlue
      ((good_iff_isVanDerWaerdenForcing N k).mp hg)

/-- Soundness corollary: bitmask check directly proves the Formal Conjectures / Palomar theorem
`Green14.W 3 k > N`. -/
theorem W_gt_of_bitmask (R N k : ℕ) (hk : 2 ≤ k)
    (hRed : noRedAP3 R N = true)
    (hBlue : noBlueAPK (blueMask R N) N k = true) :
    Green14.W 3 k > N :=
  W_gt_of_not_forcing (by decide) hk
    (not_isVanDerWaerdenForcing_of_bitmask R N k hk hRed hBlue)

end VdWLowerBounds
