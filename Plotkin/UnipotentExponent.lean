import Plotkin.IntegralBinomialExpansion
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Exponents of unipotent units in nilpotent ideals -/

namespace Plotkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Ring A]

theorem unit_pow_sub_one_mem_of_square (I : Ideal A) [I.IsTwoSided] (q : ℕ) (u : Aˣ)
    (hq : q • ((u : A) - 1) ∈ I) (h2 : ((u : A) - 1) ^ 2 ∈ I) :
    ((u ^ q : Aˣ) : A) - 1 ∈ I := by
  let π := Ideal.Quotient.mk I
  let v : (A ⧸ I)ˣ := Units.map π.toMonoidHom u
  have hv : ((v : A ⧸ I) - 1) ^ (1 + 1) = 0 := by
    change (π (u : A) - 1) ^ 2 = 0
    rw [← map_one π, ← map_sub, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
  have hqv : q • ((v : A ⧸ I) - 1) = 0 := by
    change q • (π (u : A) - 1) = 0
    rw [← map_one π, ← map_sub, ← map_nsmul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  have he := unit_zpow_eq_binomialSum v 1 hv (q : ℤ)
  have he' : ((v ^ q : (A ⧸ I)ˣ) : A ⧸ I) = 1 := by
    rw [nsmul_eq_mul] at hqv
    simpa [binomialSum, Finset.sum_range_succ, Ring.choose_zero_right, Ring.choose_one_right,
      hqv] using he
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (((u ^ q : Aˣ) : A) - 1) = 0
  rw [map_sub, map_one]
  exact sub_eq_zero.mpr he'

theorem unit_pow_pow_sub_one_mem (I : Ideal A) [I.IsTwoSided] (q : ℕ)
    (hI : ∀ a ∈ I, q • a = 0) (u : Aˣ) (hu : (u : A) - 1 ∈ I) (n : ℕ) :
    ((u ^ (q ^ n) : Aˣ) : A) - 1 ∈ I ^ (n + 1) := by
  induction n with
  | zero => simpa only [Nat.zero_add, pow_zero, pow_one, Submodule.pow_one] using hu
  | succ n ih =>
    rw [pow_succ, pow_mul]
    apply unit_pow_sub_one_mem_of_square (I ^ (n + 1 + 1)) q (u ^ (q ^ n))
    · rw [hI _ (Ideal.pow_le_self (by omega) ih)]
      exact Ideal.zero_mem _
    · apply Ideal.pow_le_pow_right (by omega : n + 1 + 1 ≤ (n + 1) * 2)
      rw [Nat.mul_two, Ideal.IsTwoSided.pow_add, pow_two]
      exact Ideal.mul_mem_mul ih ih

theorem unit_pow_pow_eq_one (I : Ideal A) [I.IsTwoSided] (q c : ℕ)
    (hI : ∀ a ∈ I, q • a = 0) (hIc : I ^ (c + 1) = ⊥)
    (u : Aˣ) (hu : (u : A) - 1 ∈ I) : u ^ (q ^ c) = 1 := by
  have he := unit_pow_pow_sub_one_mem I q hI u hu c
  rw [hIc, Submodule.mem_bot] at he
  exact Units.ext (sub_eq_zero.mp he)

end

end Plotkin
