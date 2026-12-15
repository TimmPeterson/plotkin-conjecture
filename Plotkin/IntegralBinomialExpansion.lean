import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.NoncommRing

/-! # The finite integral binomial expansion of every unipotent integer power -/

namespace Plotkin

noncomputable section

variable {A : Type*} [Ring A]

def binomialSum (Y : A) (c : ℕ) (z : ℤ) : A :=
  ∑ k ∈ Finset.range (c + 1), Ring.choose z k • Y ^ k

theorem binomialSum_zero (Y : A) (c : ℕ) : binomialSum Y c 0 = 1 := by
  simp [binomialSum, Ring.choose_zero_ite]

theorem binomialSum_succ (Y : A) (c : ℕ) (hY : Y ^ (c + 1) = 0) (z : ℤ) :
    binomialSum Y c (z + 1) = binomialSum Y c z * (1 + Y) := by
  have hshift (z : ℤ) : binomialSum Y c z =
      (∑ k ∈ Finset.range c, Ring.choose z (k + 1) • Y ^ (k + 1)) + 1 := by
    rw [binomialSum, Finset.sum_range_succ']
    simp only [Ring.choose_zero_right, pow_zero, one_smul]
  have hmul : binomialSum Y c z * Y =
      ∑ k ∈ Finset.range c, Ring.choose z k • Y ^ (k + 1) := by
    rw [binomialSum, Finset.sum_mul]
    simp only [smul_mul_assoc, ← pow_succ]
    rw [Finset.sum_range_succ, hY, smul_zero, add_zero]
  rw [hshift (z + 1)]
  simp only [Ring.choose_succ_succ, add_smul, Finset.sum_add_distrib]
  rw [← hmul, add_assoc, ← hshift z]
  noncomm_ring

theorem unit_zpow_eq_binomialSum (u : Aˣ) (c : ℕ)
    (hu : ((u : A) - 1) ^ (c + 1) = 0) (z : ℤ) :
    ((u ^ z : Aˣ) : A) = binomialSum ((u : A) - 1) c z := by
  have he : 1 + ((u : A) - 1) = (u : A) := by abel
  induction z using Int.induction_on with
  | zero => simp [binomialSum_zero]
  | succ n ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih, binomialSum_succ _ c hu, he]
  | pred n ih =>
    apply (u.isUnit.mul_left_inj).mp
    have hrec := binomialSum_succ ((u : A) - 1) c hu (-(n : ℤ) - 1)
    rw [sub_add_cancel, he] at hrec
    have hunit : u ^ (-(n : ℤ) - 1) * u = u ^ (-(n : ℤ)) := by
      simpa only [sub_add_cancel, zpow_one] using (zpow_add u (-(n : ℤ) - 1) 1).symm
    rw [← hrec, ← ih, ← Units.val_mul, hunit]

end

end Plotkin
