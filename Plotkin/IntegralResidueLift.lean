import Plotkin.FlatDigitDegree
import Plotkin.BinomialDivisibility
import Plotkin.BinomialCubeDegree

/-! # An integral flat lift of residues modulo a prime power -/

namespace Plotkin

noncomputable section

variable (p : ℕ) [Fact p.Prime] (s : ℕ)

def liftParameter : ℕ := 2 * s + (p ^ s).factorial

def residueLift (x : ℤ) : ℤ :=
  ∑ l ∈ Finset.range s, (p : ℤ) ^ l *
    (flatDigitPolynomial p (liftParameter p s)).eval (Ring.choose x (p ^ l))

theorem residueLift_zero : residueLift p s 0 = 0 := by
  apply Finset.sum_eq_zero
  intro l _
  rw [Ring.choose_zero_pos ℤ (pow_pos (Fact.out : p.Prime).pos l), flatDigitPolynomial_zero, mul_zero]

theorem liftParameter_large (l : ℕ) (hl : l < s) :
    padicValNat p (p ^ l).factorial + s ≤ liftParameter p s := by
  have hv := padicValNat_le_number p (p ^ l).factorial (Nat.factorial_ne_zero _)
  have hf : (p ^ l).factorial ≤ (p ^ s).factorial :=
    Nat.factorial_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hl.le)
  unfold liftParameter
  omega

theorem residueLift_flat (x y : ℤ) (a : ℕ) (has : s ≤ a)
    (hxy : (p : ℤ) ^ a ∣ x - y) :
    (p : ℤ) ^ (a + s) ∣ residueLift p s x - residueLift p s y := by
  classical
  have hxy' : (x : ZMod (p ^ s)) = (y : ZMod (p ^ s)) := by
    apply sub_eq_zero.mp
    rw [← Int.cast_sub]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ s)).mpr
    rw [Nat.cast_pow]
    exact (pow_dvd_pow (p : ℤ) has).trans hxy
  unfold residueLift
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro l hl
  have hls := Finset.mem_range.mp hl
  have hchoose : (p : ℤ) ∣ Ring.choose x (p ^ l) - Ring.choose y (p ^ l) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sub, sub_eq_zero]
    exact DigitExponential.choose_cast_eq_of_intCast_eq p s hxy' (p ^ l)
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hls)
  have h₁ := binomial_difference_prime_power p x y (p ^ l) a s (liftParameter p s)
    hxy (liftParameter_large p s l hls)
  have h₂ := flatDigitPolynomial_flat p (liftParameter p s)
    (Ring.choose x (p ^ l)) (Ring.choose y (p ^ l)) hchoose
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (h₁.trans h₂) _

theorem nat_mod_pow_eq_digit_sum (n : ℕ) :
    n % p ^ s = ∑ l ∈ Finset.range s, p ^ l * (n / p ^ l % p) := by
  induction s with
  | zero => simp only [pow_zero, Finset.range_zero, Finset.sum_empty, Nat.mod_one]
  | succ s ih => rw [pow_succ, Nat.mod_mul, Finset.sum_range_succ, ih]

theorem residueLift_digits_mod (x : ℤ) (t : ℕ) (ht : t ≤ liftParameter p s + 1) :
    (residueLift p s x : ZMod (p ^ t)) =
      ∑ l ∈ Finset.range s, (p : ZMod (p ^ t)) ^ l *
        ((((x : ZMod (p ^ s)).val / p ^ l) % p : ℕ) : ZMod (p ^ t)) := by
  classical
  simp only [residueLift, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro l hl
  congr 1
  let a : Fin p := ⟨(x : ZMod (p ^ s)).val / p ^ l % p,
    Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
  have ha : ((Ring.choose x (p ^ l) : ℤ) : ZMod p) = (a.val : ZMod p) :=
    DigitExponential.choose_prime_pow_int_digit p s x l (Finset.mem_range.mp hl)
  have he := flatDigitPolynomial_residue p (liftParameter p s) (Ring.choose x (p ^ l)) a ha
  have hm := congrArg (ZMod.castHom (pow_dvd_pow p ht) (ZMod (p ^ t))) he
  simpa only [map_intCast, map_natCast] using hm

theorem residueLift_mod (x : ℤ) : (residueLift p s x : ZMod (p ^ s)) = (x : ZMod (p ^ s)) := by
  have ht : s ≤ liftParameter p s + 1 := by unfold liftParameter; omega
  rw [residueLift_digits_mod p s x s ht]
  have he := congrArg (fun n : ℕ => (n : ZMod (p ^ s)))
    (nat_mod_pow_eq_digit_sum p s (x : ZMod (p ^ s)).val)
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_mod, ZMod.natCast_zmod_val]
    using he.symm

theorem flatDigitPolynomial_congr_mod (k t : ℕ) (ht : t ≤ k + 1) (x y : ℤ)
    (hxy : (x : ZMod p) = (y : ZMod p)) :
    (((flatDigitPolynomial p k).eval x : ℤ) : ZMod (p ^ t)) =
      (((flatDigitPolynomial p k).eval y : ℤ) : ZMod (p ^ t)) := by
  have hd : (p : ℤ) ∣ x - y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sub, hxy, sub_self]
  have h₀ : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ k * (x - y) := by
    rw [pow_succ]
    exact mul_dvd_mul_left _ hd
  have h₁ := (pow_dvd_pow (p : ℤ) ht).trans
    (h₀.trans (flatDigitPolynomial_flat p k x y hd))
  apply sub_eq_zero.mp
  rw [← Int.cast_sub]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ t)).mpr
  simpa only [Nat.cast_pow] using h₁

theorem residueLift_eq_digit_lifts_mod (x : ℤ) (E : Fin s → ℤ) (t : ℕ)
    (ht : t ≤ liftParameter p s + 1)
    (hE : ∀ l, (E l : ZMod p) =
      ((((x : ZMod (p ^ s)).val / p ^ l.val) % p : ℕ) : ZMod p)) :
    (residueLift p s x : ZMod (p ^ t)) =
      ∑ l : Fin s, (p : ZMod (p ^ t)) ^ l.val *
        (((flatDigitPolynomial p (liftParameter p s)).eval (E l) : ℤ) : ZMod (p ^ t)) := by
  rw [residueLift]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  apply flatDigitPolynomial_congr_mod p (liftParameter p s) t ht
  exact (DigitExponential.choose_prime_pow_int_digit p s x l.val l.isLt).trans (hE l).symm

open BooleanCube in
theorem residueLift_degree {n d : ℕ} {f : Cube ℤ n} (hf : DegreeLE d f) :
    DegreeLE (d * p ^ s * flatDigitExponent p (liftParameter p s)) (fun t => residueLift p s (f t)) := by
  have hsum : DegreeLE (d * p ^ s * flatDigitExponent p (liftParameter p s))
      (∑ l ∈ Finset.range s, fun t => (p : ℤ) ^ l *
        (flatDigitPolynomial p (liftParameter p s)).eval (Ring.choose (f t) (p ^ l))) := by
    apply Filtered.sum
    intro l hl
    have h := ((hf.choose (p ^ l)).flatDigitPolynomial p (liftParameter p s)).map
      (AddMonoidHom.mulLeft ((p : ℤ) ^ l))
    exact h.mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_range.mp hl).le)))
  convert hsum using 1
  ext t
  simp only [residueLift, Finset.sum_apply]

open BooleanCube in
theorem residueLift_mod_degree_from_digits {n d : ℕ} (f : Cube ℤ n) (t : ℕ)
    (ht : t ≤ liftParameter p s + 1)
    (hf : ∀ l : Fin s, DegreeLE (d * p ^ l.val)
      (fun e => ((((f e : ZMod (p ^ s)).val / p ^ l.val) % p : ℕ) : ZMod p))) :
    DegreeLE (d * p ^ s * flatDigitExponent p (liftParameter p s))
      (fun e => (residueLift p s (f e) : ZMod (p ^ t))) := by
  classical
  have hex : ∀ l : Fin s, ∃ E : Cube ℤ n, DegreeLE (d * p ^ l.val) E ∧
      ∀ e, (E e : ZMod p) = ((((f e : ZMod (p ^ s)).val / p ^ l.val) % p : ℕ) : ZMod p) := by
    intro l
    exact exists_integer_degree_lift p _ (hf l)
  choose E hE he using hex
  have hsum : DegreeLE (d * p ^ s * flatDigitExponent p (liftParameter p s))
      (∑ l : Fin s, fun e => (p : ℤ) ^ l.val *
        (flatDigitPolynomial p (liftParameter p s)).eval (E l e)) := by
    apply Filtered.sum
    intro l _
    have h := ((hE l).flatDigitPolynomial p (liftParameter p s)).map
      (AddMonoidHom.mulLeft ((p : ℤ) ^ l.val))
    exact h.mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos l.isLt.le)))
  have hcast : DegreeLE (d * p ^ s * flatDigitExponent p (liftParameter p s))
      (fun e => ((∑ l : Fin s, (p : ℤ) ^ l.val *
        (flatDigitPolynomial p (liftParameter p s)).eval (E l e) : ℤ) : ZMod (p ^ t))) := by
    convert hsum.map (Int.castAddHom (ZMod (p ^ t))) using 1
    ext e
    simp only [Finset.sum_apply]
    rfl
  convert hcast using 1
  ext e
  rw [Int.cast_sum]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  exact residueLift_eq_digit_lifts_mod p s (f e) (fun l => E l e) t ht (fun l => he l e)

theorem residueLift_dvd (x : ℤ) (a : ℕ) (has : s ≤ a) (hx : (p : ℤ) ^ a ∣ x) :
    (p : ℤ) ^ (a + s) ∣ residueLift p s x := by
  simpa only [sub_zero, residueLift_zero] using residueLift_flat p s x 0 a has (by simpa using hx)

end

end Plotkin
