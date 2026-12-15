import Plotkin.IntegerDigits
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Prime.Lemmas

/-! # Divisibility of generalized binomial differences -/

namespace Plotkin

theorem binomial_difference_factorial (x y : ℤ) (k : ℕ) :
    x - y ∣ (k.factorial : ℤ) * (Ring.choose x k - Ring.choose y k) := by
  have h := Polynomial.sub_dvd_eval_sub x y (_root_.descPochhammer ℤ k)
  simpa only [Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul, ← mul_sub] using h

variable (p : ℕ) [Fact p.Prime]

theorem strip_factor_prime_power (n a : ℕ) (hn : n ≠ 0) (b : ℤ)
    (h : (p : ℤ) ^ a ∣ (n : ℤ) * b) :
    (p : ℤ) ^ a ∣ (p : ℤ) ^ padicValNat p n * b := by
  have hq : ¬ (p : ℤ) ∣ (Nat.divMaxPow n p : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt hn
  have he : (n : ℤ) = (p : ℤ) ^ padicValNat p n * (Nat.divMaxPow n p : ℤ) := by
    exact_mod_cast (Nat.pow_padicValNat_mul_divMaxPow p n).symm
  rw [he, mul_right_comm, mul_comm ((p : ℤ) ^ padicValNat p n * b)] at h
  exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).pow_dvd_of_dvd_mul_left a hq h

theorem clear_factor_prime_power (n a s k : ℕ) (hn : n ≠ 0) (b : ℤ)
    (h : (p : ℤ) ^ a ∣ (n : ℤ) * b) (hk : padicValNat p n + s ≤ k) :
    (p : ℤ) ^ (a + s) ∣ (p : ℤ) ^ k * b := by
  have h₀ := mul_dvd_mul_left ((p : ℤ) ^ s) (strip_factor_prime_power p n a hn b h)
  have h₁ : (p : ℤ) ^ (a + s) ∣ (p : ℤ) ^ (padicValNat p n + s) * b := by
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using h₀
  exact h₁.trans (mul_dvd_mul_right (pow_dvd_pow (p : ℤ) hk) b)

theorem binomial_difference_prime_power (x y : ℤ) (r a s k : ℕ)
    (hxy : (p : ℤ) ^ a ∣ x - y) (hk : padicValNat p r.factorial + s ≤ k) :
    (p : ℤ) ^ (a + s) ∣ (p : ℤ) ^ k * (Ring.choose x r - Ring.choose y r) :=
  clear_factor_prime_power p r.factorial a s k (Nat.factorial_ne_zero r) _
    (hxy.trans (binomial_difference_factorial x y r)) hk

theorem padicValNat_le_number (n : ℕ) (hn : n ≠ 0) : padicValNat p n ≤ n := by
  have hpow : padicValNat p n < p ^ padicValNat p n := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hle : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd
  omega

end Plotkin
