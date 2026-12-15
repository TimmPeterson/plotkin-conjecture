import Mathlib.RingTheory.Nilpotent.Exp

/-!
# A coarse replacement for the exponential denominator estimate

For the omega statement we do not need the optimal bound. If a nilpotent
logarithm lies in `c!` times a subring, then its exponential lies in that
subring. Thus clearing the logarithmic denominators by another `c!` avoids
the sharp valuation estimates in the first section of the paper.
-/

namespace Plotkin

noncomputable section

open scoped Nat

theorem factorial_dvd_factorial_pow {i c : ℕ} (hi : i ≤ c) : i ! ∣ (c !) ^ i := by
  cases i with
  | zero => simp
  | succ i =>
    exact (Nat.factorial_dvd_factorial hi).trans (dvd_pow_self _ (Nat.succ_ne_zero i))

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- A factorial clears all denominators appearing in a truncated logarithmic
or Newton-interpolation sum. Signs can be included in the elements `a i`. -/
theorem factorial_smul_sum_inv_mem (S : Subring A) {c : ℕ} (a : ℕ → A)
    (ha : ∀ i < c, a i ∈ S) :
    (c ! : ℚ) • (∑ i ∈ Finset.range c, ((i + 1 : ℕ) : ℚ)⁻¹ • a i) ∈ S := by
  rw [Finset.smul_sum]
  apply S.sum_mem
  intro i hi
  have hic : i + 1 ≤ c := Finset.mem_range.mp hi
  have hdiv : i + 1 ∣ c ! := Nat.dvd_factorial (Nat.succ_pos i) hic
  have hc : (c ! : ℚ) * ((i + 1 : ℕ) : ℚ)⁻¹ = ((c ! / (i + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_div hdiv (by exact_mod_cast Nat.succ_ne_zero i), div_eq_mul_inv]
  rw [smul_smul, hc]
  simpa only [Nat.cast_smul_eq_nsmul ℚ] using
    S.nsmul_mem (ha i (Finset.mem_range.mp hi)) (c ! / (i + 1))

/-- Exponentiating `c!` times a subring element introduces no denominators up
to degree `c`. -/
theorem exp_mem_of_factorial_smul (S : Subring A) {c : ℕ} {x y : A}
    (hx : x ^ (c + 1) = 0) (hy : y ∈ S) (he : x = (c ! : ℚ) • y) :
    IsNilpotent.exp x ∈ S := by
  rw [IsNilpotent.exp_eq_sum hx]
  apply S.sum_mem
  intro i hi
  have hic : i ≤ c := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hdiv := factorial_dvd_factorial_pow hic
  have hc : (i ! : ℚ)⁻¹ * (c ! : ℚ) ^ i = ((c ! ^ i / i ! : ℕ) : ℚ) := by
    rw [Nat.cast_div hdiv (by exact_mod_cast Nat.factorial_ne_zero i), Nat.cast_pow]
    exact mul_comm _ _
  rw [he, smul_pow, smul_smul, hc]
  simpa only [Nat.cast_smul_eq_nsmul ℚ] using S.nsmul_mem (S.pow_mem hy i) (c ! ^ i / i !)

/-- Using `(c!)²` instead of the sharp `p`-power bound clears both the Newton
denominators and the exponential denominators. -/
theorem exp_mem_of_factorial_sq_logarithmic_sum (S : Subring A) {c : ℕ}
    (a : ℕ → A) (ha : ∀ i < c, a i ∈ S) {x : A} (hx : x ^ (c + 1) = 0)
    (he : x = (c ! : ℚ) ^ 2 •
      (∑ i ∈ Finset.range c, ((i + 1 : ℕ) : ℚ)⁻¹ • a i)) :
    IsNilpotent.exp x ∈ S := by
  apply exp_mem_of_factorial_smul S hx (factorial_smul_sum_inv_mem S a ha)
  simpa only [smul_smul, pow_two] using he

end

end Plotkin
