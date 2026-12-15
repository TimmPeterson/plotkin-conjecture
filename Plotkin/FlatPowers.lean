import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # Powers with controlled differences on residue classes -/

namespace Plotkin

theorem int_pow_difference_step (p : ℕ) (x y : ℤ) (hxy : (p : ℤ) ∣ x - y) :
    (p : ℤ) * (x - y) ∣ x ^ p - y ^ p := by
  have heq : (x : ZMod p) = (y : ZMod p) := by
    apply sub_eq_zero.mp
    rw [← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hxy
  let S : ℤ := ∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)
  have hS : (p : ℤ) ∣ S := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd S p).mp
    change ((∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i) : ℤ) : ZMod p) = 0
    rw [Int.cast_sum]
    have hs : ∑ i ∈ Finset.range p, ((x ^ i * y ^ (p - 1 - i) : ℤ) : ZMod p) =
        ∑ _i ∈ Finset.range p, (y : ZMod p) ^ (p - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, heq, ← pow_add]
      congr 1
      have hi' := Finset.mem_range.mp hi
      omega
    rw [hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨z, hz⟩ := hS
  refine ⟨z, ?_⟩
  rw [← geom_sum₂_mul x y p]
  change S * (x - y) = (p : ℤ) * (x - y) * z
  rw [hz]
  ring

theorem int_pow_prime_power_difference (p k : ℕ) (x y : ℤ)
    (hxy : (p : ℤ) ∣ x - y) :
    (p : ℤ) ^ k * (x - y) ∣ x ^ (p ^ k) - y ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hbase : (p : ℤ) ∣ x ^ (p ^ k) - y ^ (p ^ k) :=
      hxy.trans (sub_dvd_pow_sub_pow x y (p ^ k))
    have hstep := int_pow_difference_step p (x ^ (p ^ k)) (y ^ (p ^ k)) hbase
    have h := (mul_dvd_mul_left (p : ℤ) ih).trans hstep
    have hfac : (p : ℤ) ^ (k + 1) * (x - y) = (p : ℤ) * ((p : ℤ) ^ k * (x - y)) := by ring
    rw [← hfac] at h
    simpa only [← pow_mul, Nat.pow_succ] using h

theorem int_pow_flat_difference (p k l : ℕ) (x y : ℤ)
    (hxy : (p : ℤ) ∣ x - y) :
    (p : ℤ) ^ k * (x - y) ∣ x ^ (p ^ k * l) - y ^ (p ^ k * l) := by
  rw [pow_mul, pow_mul]
  exact (int_pow_prime_power_difference p k x y hxy).trans
    (sub_dvd_pow_sub_pow (x ^ (p ^ k)) (y ^ (p ^ k)) l)

end Plotkin
