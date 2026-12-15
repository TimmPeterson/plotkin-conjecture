import Plotkin.Interpolation
import Plotkin.NilpotentLog

/-! # Polynomial paths through powers of unipotent elements -/

namespace Plotkin

noncomputable section

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

def exponentialPolynomial (c : ℕ) (x : A) : A[X] :=
  ∑ i ∈ Finset.range (c + 1), monomial i ((i.factorial : ℚ)⁻¹ • x ^ i)

theorem coeff_exponentialPolynomial (c : ℕ) (x : A) (i : ℕ) :
    (exponentialPolynomial c x).coeff i =
      if i ≤ c then (i.factorial : ℚ)⁻¹ • x ^ i else 0 := by
  simp [exponentialPolynomial, finset_sum_coeff, coeff_monomial]

@[simp]
theorem coeff_zero_exponentialPolynomial (c : ℕ) (x : A) :
    (exponentialPolynomial c x).coeff 0 = 1 := by
  simp [coeff_exponentialPolynomial]

theorem coeff_one_exponentialPolynomial {c : ℕ} (hc : 0 < c) (x : A) :
    (exponentialPolynomial c x).coeff 1 = x := by
  simp [coeff_exponentialPolynomial, Nat.ne_of_gt hc]

theorem natDegree_exponentialPolynomial_le (c : ℕ) (x : A) :
    (exponentialPolynomial c x).natDegree ≤ c := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem eval_exponentialPolynomial {c : ℕ} {x : A} (hx : x ^ (c + 1) = 0) (t : ℚ) :
    (exponentialPolynomial c x).eval (algebraMap ℚ A t) = IsNilpotent.exp (t • x) := by
  have ht : (t • x) ^ (c + 1) = 0 := by rw [smul_pow, hx, smul_zero]
  rw [exponentialPolynomial, eval_finset_sum, IsNilpotent.exp_eq_sum ht]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_monomial, ← map_pow, smul_mul_assoc,
    ← Algebra.commutes (t ^ i) (x ^ i), ← Algebra.smul_def, ← smul_pow]

theorem exp_nat_smul {x : A} (hx : IsNilpotent x) (n : ℕ) :
    IsNilpotent.exp ((n : ℚ) • x) = IsNilpotent.exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      IsNilpotent.exp_add_of_commute ((Commute.refl x).smul_left (n : ℚ)) (hx.smul _) hx,
      ih, pow_succ]

omit [Algebra ℚ A] in
theorem eval_mul_natCast (p q : A[X]) (n : ℕ) :
    (p * q).eval (n : A) = p.eval (n : A) * q.eval (n : A) := by
  exact eval₂_mul_noncomm (RingHom.id A) (n : A)
    (fun k => (Nat.cast_commute n (q.coeff k)).symm)

theorem eval_exponentialPolynomial_nat {c : ℕ} {x : A} (hx : x ^ (c + 1) = 0) (n : ℕ) :
    (exponentialPolynomial c x).eval (n : A) = IsNilpotent.exp x ^ n := by
  simpa only [map_natCast] using (eval_exponentialPolynomial hx (n : ℚ)).trans
    (exp_nat_smul ⟨c + 1, hx⟩ n)

end

end Plotkin
