import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-! # The strict prime-power index and its quadratic upper bound -/

namespace Plotkin

/-- The maximum uses precisely the positive prime powers strictly below
`c`. Both indices of the maximum can be bounded by `c`, as proved in
`plotkinBound_le_iff`. -/
def plotkinBound (c : ℕ) : ℕ :=
  1 + max c ((Finset.range c).sup fun p =>
    (Finset.range c).sup fun s =>
      if p.Prime ∧ 1 ≤ s ∧ p ^ s < c then (c - 1) * (p ^ s + p ^ (s - 1)) else 0)

/-- Characterization without finite search bounds on the prime or exponent. -/
theorem plotkinBound_le_iff {c d : ℕ} :
    plotkinBound c ≤ d ↔ c + 1 ≤ d ∧
      ∀ p s : ℕ, p.Prime → 1 ≤ s → p ^ s < c → (c - 1) * (p ^ s + p ^ (s - 1)) + 1 ≤ d := by
  let f := fun p s : ℕ =>
    if p.Prime ∧ 1 ≤ s ∧ p ^ s < c then (c - 1) * (p ^ s + p ^ (s - 1)) else 0
  let m := (Finset.range c).sup fun p => (Finset.range c).sup (f p)
  change 1 + max c m ≤ d ↔ _
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    intro p s hp hs hpc
    have h₁ : p < c := (Nat.le_self_pow (by omega : s ≠ 0) p).trans_lt hpc
    have h₂ : s < c := (Nat.lt_pow_self hp.one_lt).trans hpc
    have hle : f p s ≤ m :=
      (Finset.le_sup (f := f p) (Finset.mem_range.mpr h₂)).trans
        (Finset.le_sup (f := fun q => (Finset.range c).sup (f q)) (Finset.mem_range.mpr h₁))
    rw [show f p s = _ from if_pos ⟨hp, hs, hpc⟩] at hle
    omega
  · rintro ⟨hc, h⟩
    have hm : m ≤ d - 1 := by
      apply Finset.sup_le
      intro p _
      apply Finset.sup_le
      intro s _
      unfold f
      split
      · next h' =>
        have := h p s h'.1 h'.2.1 h'.2.2
        omega
      · exact Nat.zero_le _
    omega

theorem plotkinBound_class (c : ℕ) : c + 1 ≤ plotkinBound c :=
  (plotkinBound_le_iff.mp le_rfl).1

theorem plotkinBound_prime_power {p s c : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (h : p ^ s < c) :
    (c - 1) * (p ^ s + p ^ (s - 1)) + 1 ≤ plotkinBound c :=
  (plotkinBound_le_iff.mp le_rfl).2 p s hp hs h

namespace Sharp

theorem prime_power_le_quadratic {c p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (h : p ^ s < c) :
    (c - 1) * (p ^ s + p ^ (s - 1)) + 1 ≤ 1 + 3 * (c - 1) ^ 2 / 2 := by
  have h₁ : p ^ (s - 1) * 2 ≤ p ^ s := by
    calc
      _ ≤ p ^ (s - 1) * p := Nat.mul_le_mul_left _ hp.two_le
      _ = p ^ s := by rw [← pow_succ, Nat.sub_add_cancel hs]
  have h₂ : 2 * (p ^ s + p ^ (s - 1)) ≤ 3 * (c - 1) := by omega
  have h₃ : 2 * ((c - 1) * (p ^ s + p ^ (s - 1))) ≤ 3 * (c - 1) ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (c - 1) h₂]
  omega

end Sharp

theorem plotkinBound_one : plotkinBound 1 = 2 := by decide
theorem plotkinBound_two : plotkinBound 2 = 3 := by decide
theorem plotkinBound_four : plotkinBound 4 = 13 := by decide
theorem plotkinBound_eight : plotkinBound 8 = 57 := by decide
theorem plotkinBound_sixteen : plotkinBound 16 = 211 := by decide

end Plotkin
