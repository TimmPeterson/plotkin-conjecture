import Plotkin.FlatPowers
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic

/-! # Integral polynomials that lift a residue digit and have flat differences -/

namespace Plotkin

noncomputable section

open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

theorem isUnit_intCast_prime_power (z : ℤ) (n : ℕ) (hz : ¬ (p : ℤ) ∣ z) :
    IsUnit (z : ZMod (p ^ n)) := by
  have hc : Nat.Coprime z.natAbs p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (fun h => hz (Int.natCast_dvd.mpr h))).symm
  have hi : IsCoprime z ((p ^ n : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hc.pow_right n)
  have hm := hi.map (Int.castRingHom (ZMod (p ^ n)))
  have he : (((p ^ n : ℕ) : ℤ) : ZMod (p ^ n)) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_self]
  change IsCoprime (z : ZMod (p ^ n)) (((p ^ n : ℕ) : ℤ) : ZMod (p ^ n)) at hm
  rwa [he, isCoprime_zero_right] at hm

def flatDigitExponent (k : ℕ) : ℕ := p ^ k * Nat.totient (p ^ (k + 1))

theorem flatDigitExponent_ge (k : ℕ) : k + 1 ≤ flatDigitExponent p k := by
  have hpow : k + 1 ≤ p ^ k := by
    have h : k < p ^ k := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    omega
  have hphi : 0 < Nat.totient (p ^ (k + 1)) := Nat.totient_pos.mpr
    (pow_pos (Fact.out : p.Prime).pos _)
  exact hpow.trans (Nat.le_mul_of_pos_right _ hphi)

theorem flatDigit_power_of_not_dvd (k : ℕ) (z : ℤ) (hz : ¬ (p : ℤ) ∣ z) :
    (z : ZMod (p ^ (k + 1))) ^ flatDigitExponent p k = 1 := by
  obtain ⟨u, hu⟩ := isUnit_intCast_prime_power p z (k + 1) hz
  rw [← hu, flatDigitExponent, Nat.mul_comm, pow_mul]
  have he := congrArg Units.val (ZMod.pow_totient u)
  rw [Units.val_pow_eq_pow_val, Units.val_one] at he
  rw [he, one_pow]

theorem flatDigit_power_of_dvd (k : ℕ) (z : ℤ) (hz : (p : ℤ) ∣ z) :
    (z : ZMod (p ^ (k + 1))) ^ flatDigitExponent p k = 0 := by
  obtain ⟨b, rfl⟩ := hz
  rw [Int.cast_mul, Int.cast_natCast, mul_pow]
  have hp0 : (p : ZMod (p ^ (k + 1))) ^ (k + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [pow_eq_zero_of_le (flatDigitExponent_ge p k) hp0, zero_mul]

def flatDigitRaw (k : ℕ) : Polynomial ℤ :=
  ∑ a ∈ Finset.range p, Polynomial.C (a : ℤ) *
    (1 - (Polynomial.X - Polynomial.C (a : ℤ)) ^ flatDigitExponent p k)

def flatDigitPolynomial (k : ℕ) : Polynomial ℤ :=
  flatDigitRaw p k - Polynomial.C ((flatDigitRaw p k).eval 0)

theorem flatDigitPolynomial_zero (k : ℕ) : (flatDigitPolynomial p k).eval 0 = 0 := by
  simp [flatDigitPolynomial]

theorem flatDigitRaw_flat (k : ℕ) (x y : ℤ) (hxy : (p : ℤ) ∣ x - y) :
    (p : ℤ) ^ k * (x - y) ∣ (flatDigitRaw p k).eval x - (flatDigitRaw p k).eval y := by
  classical
  simp only [flatDigitRaw, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro a _
  have h := int_pow_flat_difference p k (Nat.totient (p ^ (k + 1))) (x - a) (y - a)
    (by simpa only [sub_sub_sub_cancel_right] using hxy)
  rw [sub_sub_sub_cancel_right] at h
  have he : (a : ℤ) * (1 - (x - a) ^ flatDigitExponent p k) -
      (a : ℤ) * (1 - (y - a) ^ flatDigitExponent p k) =
        -(a : ℤ) * ((x - a) ^ flatDigitExponent p k - (y - a) ^ flatDigitExponent p k) := by ring
  rw [he]
  exact dvd_mul_of_dvd_right h _

theorem flatDigitPolynomial_flat (k : ℕ) (x y : ℤ) (hxy : (p : ℤ) ∣ x - y) :
    (p : ℤ) ^ k * (x - y) ∣ (flatDigitPolynomial p k).eval x - (flatDigitPolynomial p k).eval y := by
  simpa only [flatDigitPolynomial, Polynomial.eval_sub, Polynomial.eval_C,
    sub_sub_sub_cancel_right] using flatDigitRaw_flat p k x y hxy

theorem flatDigitRaw_residue (k : ℕ) (x : ℤ) (a : Fin p)
    (ha : (x : ZMod p) = (a.val : ZMod p)) :
    (((flatDigitRaw p k).eval x : ℤ) : ZMod (p ^ (k + 1))) = (a.val : ZMod (p ^ (k + 1))) := by
  classical
  have hdiv : ∀ b : Fin p, (p : ℤ) ∣ x - b.val ↔ a = b := by
    intro b
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, ha, sub_eq_zero]
    constructor
    · intro he
      apply Fin.ext
      have hv := congrArg ZMod.val he
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hv
    · exact fun he => congrArg (fun z : Fin p => (z.val : ZMod p)) he
  simp only [flatDigitRaw, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_pow]
  apply (Finset.sum_eq_single a.val ?_ ?_).trans
  · have hp := flatDigit_power_of_dvd p k (x - a.val) ((hdiv a).mpr rfl)
    rw [Int.cast_sub] at hp
    rw [hp]
    simp
  · intro b hb hba
    have hn : ¬ (p : ℤ) ∣ x - b := by
      intro hd
      have he := (hdiv ⟨b, Finset.mem_range.mp hb⟩).mp hd
      exact hba (congrArg Fin.val he).symm
    have hp := flatDigit_power_of_not_dvd p k (x - b) hn
    rw [Int.cast_sub] at hp
    rw [hp]
    simp
  · intro hn
    exact (hn (Finset.mem_range.mpr a.isLt)).elim

theorem flatDigitPolynomial_residue (k : ℕ) (x : ℤ) (a : Fin p)
    (ha : (x : ZMod p) = (a.val : ZMod p)) :
    (((flatDigitPolynomial p k).eval x : ℤ) : ZMod (p ^ (k + 1))) = (a.val : ZMod (p ^ (k + 1))) := by
  have hzero := flatDigitRaw_residue p k 0 ⟨0, (Fact.out : p.Prime).pos⟩ (by simp)
  simp only [flatDigitPolynomial, Polynomial.eval_sub, Polynomial.eval_C, Int.cast_sub,
    flatDigitRaw_residue p k x a ha, hzero, Nat.cast_zero, sub_zero]

end

end Plotkin
