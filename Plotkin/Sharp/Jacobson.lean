import Plotkin.Sharp.Adjoint
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # A special case of Jacobson's formula

If `y` commutes with all its iterated brackets with `x`, differentiate
`(x + y X)^p` in a central indeterminate. The derivative is constant, so only
the constant, linear and degree-`p` terms survive. Iteration gives the
prime-power recursion used in the top Newton component.
-/

namespace Plotkin.Sharp

noncomputable section

open Finset Polynomial

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Ring A]

theorem coprime_smul_zero {M : Type*} [AddCommGroup M] {p n : ℕ} (h : p.Coprime n)
    {x : M} (hp : p • x = 0) (hn : n • x = 0) : x = 0 := by
  have he := Nat.gcd_eq_gcd_ab p n
  rw [h.gcd_eq_one, Nat.cast_one] at he
  calc
    x = (1 : ℤ) • x := (one_smul ℤ x).symm
    _ = 0 := by
      rw [he, add_smul, mul_smul, mul_smul, smul_comm (p : ℤ), smul_comm (n : ℤ),
        Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hp, hn, smul_zero, smul_zero, zero_add]

theorem derivative_power (P : Polynomial A) (n : ℕ) :
    derivative (P ^ n) =
      ∑ i ∈ range n, P ^ (n - 1 - i) * derivative P * P ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivative_mul, ih, sum_mul, sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, ← mul_assoc, Nat.sub_sub, Nat.add_comm 1 i]

theorem iterAd_linear (x y : A) (h : ∀ i, Commute y (iterAd x i y)) (n : ℕ) :
    iterAd (C x + C y * X) n (C y) = C (iterAd x n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc : C y * X * C (iterAd x n y) = C (iterAd x n y) * (C y * X) := by
      rw [mul_assoc, X_mul_C, ← mul_assoc, ← map_mul, (h n).eq, map_mul, mul_assoc]
    rw [iterAd_succ, ih, iterAd_succ, LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket, add_mul, mul_add, hc, add_sub_add_right_eq_sub,
      map_sub, map_mul, map_mul]

theorem derivative_prime_power {p : ℕ} (hp : p.Prime) (hz : (p : A) = 0)
    (x y : A) (h : ∀ i, Commute y (iterAd x i y)) :
    derivative ((C x + C y * X) ^ p) = C (iterAd x (p - 1) y) := by
  have hn : p - 1 + 1 = p ^ 1 := by rw [pow_one, Nat.sub_add_cancel hp.pos]
  have hy : p • C y = 0 := by rw [← map_nsmul, nsmul_eq_mul, hz, zero_mul, map_zero]
  rw [derivative_power, map_add, derivative_C, derivative_C_mul_X, zero_add,
    ← iterAd_linear x y h, iterAd_pred hp hn _ _ hy, Nat.sub_add_cancel hp.pos]

theorem linear_power_degree (x y : A) (n : ℕ) :
    ((C x + C y * X) ^ n).natDegree ≤ n := by
  have hd : (C x + C y * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    rw [natDegree_C, zero_add]
    exact natDegree_X_le
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left n hd).trans (by rw [mul_one]))

theorem linear_power_ends (x y : A) (n : ℕ) :
    ((C x + C y * X) ^ n).coeff 0 = x ^ n ∧
    ((C x + C y * X) ^ n).coeff n = y ^ n ∧
    ((C x + C y * X) ^ n).eval 1 = (x + y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz := coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (linear_power_degree x y n))
    rw [pow_succ', add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul,
      coeff_X_mul_zero, ih.1, mul_zero, add_zero, pow_succ' x, coeff_add,
      coeff_C_mul, coeff_C_mul, coeff_X_mul, hz]
    simp only [ih.2.1, mul_zero, zero_add, pow_succ' y, eval_add, eval_C_mul,
      X_mul, eval_mul_X, mul_one, ih.2.2, pow_succ' (x + y), add_mul, and_self]

theorem linear_power_coeffs {p : ℕ} (hp : p.Prime) (hz : (p : A) = 0)
    (P : Polynomial A) (b : A) (hP : P.natDegree ≤ p) (hd : derivative P = C b) :
    P = C (P.coeff 0) + C b * X + C (P.coeff p) * X ^ p := by
  ext n
  rw [coeff_add, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  by_cases hn : n = p
  · simp [hn, hp.ne_zero, hp.ne_one]
  cases n with
  | zero => simp [hn]
  | succ n =>
    have he := congrArg (fun Q : Polynomial A => Q.coeff n) hd
    change (derivative P).coeff n = (C b).coeff n at he
    rw [coeff_derivative, coeff_C] at he
    by_cases hn' : n = 0
    · simp [hn', hp.ne_one.symm] at he ⊢
      exact he
    simp only [if_neg hn', ← Nat.cast_succ, ← Nat.cast_comm, ← nsmul_eq_mul] at he
    have hz' : P.coeff (n + 1) = 0 := by
      rcases lt_or_gt_of_ne hn with h | h
      · exact coprime_smul_zero (Nat.coprime_of_lt_prime (Nat.succ_ne_zero _) h hp)
          (by rw [nsmul_eq_mul, hz, zero_mul]) he
      · exact coeff_eq_zero_of_natDegree_lt (hP.trans_lt h)
    simp [hn, hn', hz']

theorem jacobson {p : ℕ} (hp : p.Prime) (hz : (p : A) = 0)
    (x y : A) (h : ∀ i, Commute y (iterAd x i y)) :
    (x + y) ^ p - x ^ p = y ^ p + iterAd x (p - 1) y := by
  obtain ⟨h₀, hp', he⟩ := linear_power_ends x y p
  have hP := linear_power_coeffs hp hz _ _ (linear_power_degree x y p)
    (derivative_prime_power hp hz x y h)
  rw [← he, hP, h₀, hp', eval_add, eval_add, eval_C, eval_C_mul, eval_X, eval_C_mul,
    eval_X_pow, one_pow, mul_one, mul_one]
  abel

theorem iterAd_of_pow {p : ℕ} (hp : p.Prime) (hz : (p : A) = 0)
    (s : ℕ) (x y : A) (i : ℕ) :
    iterAd (x ^ (p ^ s)) i y = iterAd x (p ^ s * i) y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterAd_succ, ih, Nat.mul_succ, Nat.add_comm, iterAd_add,
      iterAd_prime_pow hp s _ _ (by rw [nsmul_eq_mul, hz, zero_mul])]

theorem commute_diff_pow {p : ℕ} (hp : p.Prime) (hz : (p : A) = 0)
    (s : ℕ) (x y z : A) (h : ∀ i, Commute y (iterAd x i z)) :
    Commute ((x + y) ^ (p ^ s) - x ^ (p ^ s)) z := by
  have he (n : ℕ) : iterAd (x + y) n z = iterAd x n z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterAd_succ, ih, iterAd_succ, LieRing.of_associative_ring_bracket, add_mul, mul_add,
        (h n).eq, add_sub_add_right_eq_sub, LieRing.of_associative_ring_bracket]
  have h' := he (p ^ s)
  have hz' : p • z = 0 := by rw [nsmul_eq_mul, hz, zero_mul]
  rw [iterAd_prime_pow hp s _ _ hz', iterAd_prime_pow hp s _ _ hz',
    LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket] at h'
  show _ * z = z * _
  rw [sub_mul, mul_sub]
  apply sub_eq_zero.mp
  rw [sub_sub_sub_comm, h', sub_self]

theorem iterAd_diff_pow {p : ℕ} (hp : p.Prime) (hz : (p : A) = 0)
    (s : ℕ) (x y : A) (h : ∀ i, Commute y (iterAd x i y)) (n : ℕ) :
    iterAd x (n + 1) ((x + y) ^ (p ^ s) - x ^ (p ^ s)) =
      iterAd x (n + p ^ s) y := by
  have hc := (commute_diff_pow hp hz s x y y h).eq
  have he := (Commute.refl (x + y)).pow_right (p ^ s) |>.eq
  have he' := (Commute.refl x).pow_right (p ^ s) |>.eq
  rw [iterAd_succ', iterAd_add, iterAd_prime_pow hp s x y (by rw [nsmul_eq_mul, hz, zero_mul])]
  congr 1
  rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket]
  calc
    _ = (x + y) * ((x + y) ^ (p ^ s) - x ^ (p ^ s)) -
        ((x + y) ^ (p ^ s) - x ^ (p ^ s)) * (x + y) := by
      rw [add_mul, mul_add, hc, add_sub_add_right_eq_sub]
    _ = _ := by
      rw [mul_sub, sub_mul, he, add_mul, mul_add (x ^ (p ^ s)), he']
      abel

/-- Prime-power version of the special Jacobson formula. -/
theorem jacobson_step {p : ℕ} (hp : p.Prime) (hz : (p : A) = 0)
    (s : ℕ) (x y : A) (h : ∀ i, Commute y (iterAd x i y)) :
    (x + y) ^ (p ^ (s + 1)) - x ^ (p ^ (s + 1)) =
      ((x + y) ^ (p ^ s) - x ^ (p ^ s)) ^ p + iterAd x (p ^ (s + 1) - 1) y := by
  let B := (x + y) ^ (p ^ s) - x ^ (p ^ s)
  have hb (i : ℕ) : Commute B (iterAd x i y) := by
    apply commute_diff_pow hp hz
    intro j
    rw [← iterAd_add]
    exact h _
  have hb' (i : ℕ) (hi : 0 < i) :
      iterAd (x ^ (p ^ s)) i B = iterAd x (p ^ s * (i + 1) - 1) y := by
    rw [iterAd_of_pow hp hz]
    have hpos := Nat.mul_pos (pow_pos hp.pos s) hi
    let n := p ^ s * i - 1
    have hn : p ^ s * i = n + 1 := (Nat.sub_add_cancel hpos).symm
    rw [hn, iterAd_diff_pow hp hz s x y h, Nat.mul_succ, hn,
      show n + 1 + p ^ s - 1 = n + p ^ s by omega]
  have hj := jacobson hp hz (x ^ (p ^ s)) B (by
    intro i
    cases i with
    | zero => exact Commute.refl _
    | succ i => rw [hb' _ (Nat.succ_pos _)]; exact hb _)
  rw [show x ^ (p ^ s) + B = (x + y) ^ (p ^ s) by unfold B; abel,
    hb' _ (by have := hp.one_lt; omega), Nat.sub_add_cancel hp.pos, ← pow_succ,
    ← pow_mul, ← pow_mul, ← pow_succ] at hj
  exact hj

end

end Plotkin.Sharp
