import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NoncommRing

/-! # Iterated commutators at a prime power

On elements killed by `p`, the binomial expansion of the iterated adjoint
of order `p^e - 1` is the sum with a single distinguished factor in all
possible positions. This works even when the ambient ring has characteristic
zero or mixed torsion.
-/

namespace Plotkin.Sharp

open Finset

set_option backward.isDefEq.respectTransparency false

section Lie

variable {L : Type*} [LieRing L]

/-- Iteration of `[x, -]`, also for Lie rings which are not associative. -/
def iterAd (x : L) : ℕ → L → L
  | 0, y => y
  | n + 1, y => ⁅x, iterAd x n y⁆

@[simp]
theorem iterAd_zero (x y : L) : iterAd x 0 y = y := rfl

theorem iterAd_succ (x y : L) (n : ℕ) :
    iterAd x (n + 1) y = ⁅x, iterAd x n y⁆ := rfl

theorem iterAd_add (x y : L) (m n : ℕ) :
    iterAd x (m + n) y = iterAd x m (iterAd x n y) := by
  induction m with
  | zero => rw [zero_add, iterAd_zero]
  | succ m ih => rw [Nat.succ_add, iterAd_succ, ih, iterAd_succ x (iterAd x n y)]

theorem iterAd_succ' (x y : L) (n : ℕ) :
    iterAd x (n + 1) y = iterAd x n ⁅x, y⁆ := iterAd_add x y n 1

end Lie

section Associative

variable {A : Type*} [Ring A]

theorem iterAd_eq_pow (x y : A) (n : ℕ) :
    iterAd x n y = ((-LinearMap.mulRight ℤ x + LinearMap.mulLeft ℤ x) ^ n) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterAd_succ, LieRing.of_associative_ring_bracket, ih, pow_succ',
      Module.End.mul_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, sub_eq_add_neg, add_comm]

theorem mulLeft_pow_apply (x y : A) (n : ℕ) :
    (LinearMap.mulLeft ℤ x ^ n) y = x ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mulLeft_apply,
      pow_succ', mul_assoc]

theorem neg_mulRight_choose {p e n : ℕ} (hp : p.Prime) (hn : n + 1 = p ^ e)
    (x y : A) (hy : p • y = 0) (i : ℕ) (hi : i ≤ n) :
    ((-LinearMap.mulRight ℤ x) ^ i) (n.choose i • y) = y * x ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hdiv : p ∣ (n + 1).choose (i + 1) := by
      rw [hn]
      exact hp.dvd_choose_pow (Nat.succ_ne_zero _) (by omega)
    obtain ⟨m, hm⟩ := hdiv
    have hz : n.choose i • y + n.choose (i + 1) • y = 0 := by
      rw [← add_smul, ← Nat.choose_succ_succ, hm, mul_smul, smul_comm, hy, smul_zero]
    have he := neg_eq_of_add_eq_zero_right hz
    rw [← he, pow_succ', Module.End.mul_apply, map_neg, ih (by omega),
      LinearMap.neg_apply, LinearMap.mulRight_apply, neg_mul, neg_neg, pow_succ, mul_assoc]

/-- A noncommutative binomial formula on the `p`-torsion. -/
theorem iterAd_pred {p e n : ℕ} (hp : p.Prime) (hn : n + 1 = p ^ e)
    (x y : A) (hy : p • y = 0) :
    iterAd x n y = ∑ i ∈ range (n + 1), x ^ (n - i) * y * x ^ i := by
  have hc := (LinearMap.commute_mulLeft_right (R := ℤ) x x).symm.neg_left
  rw [iterAd_eq_pow, hc.add_pow, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Module.End.mul_apply, Module.End.natCast_apply, Module.End.mul_apply,
    map_nsmul, mulLeft_pow_apply,
    neg_mulRight_choose hp hn x (x ^ (n - i) * y)
      (by rw [← mul_smul_comm, hy, mul_zero]) i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem iterAd_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) (x y : A) (hy : p • y = 0) :
    iterAd x (p ^ e) y = ⁅x ^ (p ^ e), y⁆ := by
  let n := p ^ e - 1
  have hn : n + 1 = p ^ e := Nat.sub_add_cancel (pow_pos hp.pos _)
  have hz : p • ⁅x, y⁆ = 0 := by
    rw [LieRing.of_associative_ring_bracket, smul_sub, ← mul_smul_comm,
      ← smul_mul_assoc, hy, mul_zero, zero_mul, sub_self]
  rw [← hn, iterAd_succ', iterAd_pred hp hn x _ hz, LieRing.of_associative_ring_bracket,
    LieRing.of_associative_ring_bracket]
  let f : ℕ → A := fun i => x ^ (n + 1 - i) * y * x ^ i
  calc
    _ = ∑ i ∈ range (n + 1), (f i - f (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      dsimp [f]
      rw [show n + 1 - i = n - i + 1 by omega, Nat.add_sub_add_right, pow_succ, pow_succ' x i,
        mul_sub, sub_mul]
      simp only [mul_assoc]
    _ = _ := by rw [sum_range_sub']; simp [f]

theorem pow_add_mul_of_torsion {p : ℕ} (x y : A)
    (hy : p • y = 0) (hd : ∃ w, y = p • w) (i : ℕ) :
    (x + y) ^ i * y = x ^ i * y := by
  obtain ⟨w, hw⟩ := hd
  induction i with
  | zero => simp
  | succ i ih =>
    have hz : y * (x ^ i * y) = 0 := by
      calc
        _ = (p • w) * (x ^ i * y) := by rw [← hw]
        _ = 0 := by rw [smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm, hy, mul_zero, mul_zero]
    rw [pow_succ', mul_assoc, ih, add_mul, hz, add_zero, pow_succ', mul_assoc]

/-- Linearization of the prime-power map in a direction divisible by `p`
and killed by `p`. -/
theorem pow_add_sub_pow {p e n : ℕ} (hp : p.Prime) (hn : n + 1 = p ^ e) (x y : A)
    (hy : p • y = 0) (hd : ∃ w, y = p • w) :
    (x + y) ^ (n + 1) - x ^ (n + 1) = iterAd x n y := by
  rw [iterAd_pred hp hn x y hy]
  let f : ℕ → A := fun i => (x + y) ^ (n + 1 - i) * x ^ i
  calc
    _ = ∑ i ∈ range (n + 1), (f i - f (i + 1)) := by rw [sum_range_sub']; simp [f]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      dsimp [f]
      rw [show n + 1 - i = n - i + 1 by omega, Nat.add_sub_add_right, pow_succ,
        pow_succ' x i, ← mul_assoc, ← sub_mul, mul_add, add_sub_cancel_left,
        pow_add_mul_of_torsion x y hy hd]

end Associative

end Plotkin.Sharp
