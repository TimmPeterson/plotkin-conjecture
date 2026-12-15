import Plotkin.FlatDigitPolynomial
import Plotkin.BooleanDegree
import Mathlib.Algebra.BigOperators.Pi

/-! # Degree of the integral flat digit polynomial on Boolean cubes -/

namespace Plotkin.BooleanCube

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem DegreeLE.flatDigitRaw {n d : ℕ} {f : Cube ℤ n} (hf : DegreeLE d f) (k : ℕ) :
    DegreeLE (d * flatDigitExponent p k) (fun t => (Plotkin.flatDigitRaw p k).eval (f t)) := by
  have hsum : DegreeLE (d * flatDigitExponent p k)
      (∑ a ∈ Finset.range p, fun t => (a : ℤ) * (1 - (f t - a) ^ flatDigitExponent p k)) := by
    apply Filtered.sum
    intro a _
    have hpow := DegreeLE.pow (hf.sub (degree_const d n (a : ℤ))) (flatDigitExponent p k)
    have hterm : DegreeLE (d * flatDigitExponent p k)
        (fun t => 1 - (f t - a) ^ flatDigitExponent p k) :=
      (degree_const (d * flatDigitExponent p k) n 1).sub hpow
    exact hterm.map (AddMonoidHom.mulLeft (a : ℤ))
  convert hsum using 1
  ext t
  simp only [Plotkin.flatDigitRaw, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Finset.sum_apply]

theorem DegreeLE.flatDigitPolynomial {n d : ℕ} {f : Cube ℤ n} (hf : DegreeLE d f) (k : ℕ) :
    DegreeLE (d * flatDigitExponent p k) (fun t => (Plotkin.flatDigitPolynomial p k).eval (f t)) := by
  have h : DegreeLE (d * flatDigitExponent p k)
      (fun t => (Plotkin.flatDigitRaw p k).eval (f t) - (Plotkin.flatDigitRaw p k).eval 0) :=
    (hf.flatDigitRaw p k).sub (degree_const _ n _)
  simpa only [Plotkin.flatDigitPolynomial, Polynomial.eval_sub, Polynomial.eval_C] using h

end

end Plotkin.BooleanCube
