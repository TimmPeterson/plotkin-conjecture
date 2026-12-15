import Plotkin.NormalLog
import Plotkin.MagnusAlgebraEquiv
import Plotkin.Sharp.Intersection

/-! # Newton differences for a pair of representatives

The shift on the curve `a^t b^(-t)` is a linear operator on the truncated
algebra. Its logarithm at 1 is computed by comparing the linear coefficients
of two polynomials which agree at all nonnegative integers.
-/

namespace Plotkin.Sharp

noncomputable section

open TruncatedWordAlgebra Magnus

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section General

variable {A : Type*} [Ring A] [Algebra ℚ A] {G : Type*} [Group G]

theorem interpolate_linear_coeff {d : ℕ} (hd : 1 ≤ d)
    (P : Polynomial A) (hP : P.natDegree ≤ d) :
    P.coeff 1 = ∑ i : Fin (d + 1), interpolationWeights d 1 i • P.eval (i.val : A) := by
  refine (interpolate_module_coeff d ⟨1, Nat.lt_succ_of_le hd⟩
    (fun j => P.coeff j.val)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← Fin.sum_univ_eq_sum_range (fun j => P.coeff j * (i.val : A) ^ j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def, map_pow, map_natCast, ← Nat.cast_pow]
  exact Nat.cast_comm _ _

def shift (ρ : G →* A) (a b : G) : Module.End ℚ A :=
  (LinearMap.mulRight ℚ (ρ b⁻¹)).comp (LinearMap.mulLeft ℚ (ρ a))

theorem shift_apply (ρ : G →* A) (a b : G) (z : A) :
    shift ρ a b z = ρ a * z * ρ b⁻¹ := rfl

theorem shift_pow_one (ρ : G →* A) (a b : G) (n : ℕ) :
    (shift ρ a b ^ n) 1 = ρ a ^ n * ρ b⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, shift_apply, pow_succ' (ρ a),
      pow_succ (ρ b⁻¹), mul_assoc, mul_assoc, mul_assoc]

theorem log_shift (ρ : G →* A) (a b : G) {c : ℕ} (hc : 0 < c)
    (ha : (ρ a - 1) ^ (c + 1) = 0) (hb : (ρ b - 1) ^ (c + 1) = 0)
    (ht : (shift ρ a b - 1) ^ (c + 1) = 0) :
    truncatedLog c (ρ a - 1) - truncatedLog c (ρ b - 1) =
      (truncatedLog c (shift ρ a b - 1)) 1 := by
  let u := truncatedLog c (ρ a - 1)
  let v := truncatedLog c (ρ b - 1)
  let w := truncatedLog c (shift ρ a b - 1)
  let P := exponentialPolynomial c u * exponentialPolynomial c (-v)
  let Q := exponentialPolynomial c w
  have hu : u ^ (c + 1) = 0 := truncatedLog_pow_eq_zero ha
  have hv : (-v) ^ (c + 1) = 0 := by
    rw [neg_pow, truncatedLog_pow_eq_zero hb, mul_zero]
  have hw : w ^ (c + 1) = 0 := truncatedLog_pow_eq_zero ht
  have hd : P.natDegree ≤ 2 * c := Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add (natDegree_exponentialPolynomial_le c u)
      (natDegree_exponentialPolynomial_le c (-v))).trans (by omega))
  have hd' : Q.natDegree ≤ 2 * c :=
    (natDegree_exponentialPolynomial_le c w).trans (by omega)
  have he : P.coeff 1 = u - v := by
    rw [Polynomial.mul_coeff_one, coeff_zero_exponentialPolynomial,
      coeff_zero_exponentialPolynomial, coeff_one_exponentialPolynomial hc,
      coeff_one_exponentialPolynomial hc, one_mul, mul_one, sub_eq_add_neg]
    exact add_comm _ _
  have he' : Q.coeff 1 = w := coeff_one_exponentialPolynomial hc w
  change u - v = w 1
  rw [← he, ← he', interpolate_linear_coeff (by omega) P hd,
    interpolate_linear_coeff (by omega) Q hd', LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, eval_mul_natCast, eval_exponentialPolynomial_nat hu,
    eval_exponentialPolynomial_nat hv, eval_exponentialPolynomial_nat hw,
    exp_truncatedLog_representation ρ a ha, exp_neg_truncatedLog_representation ρ b hb,
    exp_truncatedLog ht, add_sub_cancel, shift_pow_one]

end General

variable (X : Type*) (c : ℕ)

local notation "T" => TruncatedWordAlgebra.Algebra ℚ X c

def delta (a b : FreeGroup X) : Module.End ℚ T := shift (valueMap ℚ X c) a b - 1

def difference (a b : FreeGroup X) (j : ℕ) : T := (delta X c a b ^ j) 1

theorem delta_apply (a b : FreeGroup X) (z : T) :
    delta X c a b z =
      ((valueMap ℚ X c a - 1) * z - z * (valueMap ℚ X c b - 1)) * valueMap ℚ X c b⁻¹ := by
  change valueMap ℚ X c a * z * valueMap ℚ X c b⁻¹ - z = _
  rw [sub_mul (valueMap ℚ X c a) 1, one_mul, mul_sub, mul_one, sub_sub_sub_cancel_right,
    sub_mul, mul_assoc z, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem delta_degree (a b : FreeGroup X) {j : ℕ} {z : T}
    (hz : z ∈ degreeIdeal ℚ X c j) :
    delta X c a b z ∈ degreeIdeal ℚ X c (j + 1) := by
  rw [delta_apply]
  apply Ideal.mul_mem_right
  apply Submodule.sub_mem
  · rw [Nat.add_comm j 1]
    exact mul_mem_degreeIdeal ℚ X (valueMap_sub_one_mem ℚ X c a) hz
  · exact mul_mem_degreeIdeal ℚ X hz (valueMap_sub_one_mem ℚ X c b)

theorem delta_pow_degree (a b : FreeGroup X) (j : ℕ) (z : T) :
    (delta X c a b ^ j) z ∈ degreeIdeal ℚ X c j := by
  induction j with
  | zero => exact mem_degreeIdeal_zero ℚ X c _
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact delta_degree X c a b ih

theorem delta_nilpotent (a b : FreeGroup X) : delta X c a b ^ (c + 1) = 0 := by
  apply LinearMap.ext
  intro z
  have h := delta_pow_degree X c a b (c + 1) z
  rwa [degreeIdeal_top_eq_bot, Ideal.mem_bot] at h

theorem difference_log (a b : FreeGroup X) (hc : 0 < c) :
    truncatedLog c (valueMap ℚ X c a - 1) - truncatedLog c (valueMap ℚ X c b - 1) =
      ∑ i ∈ Finset.range c, ((-1 : ℚ) ^ i / (i + 1)) • difference X c a b (i + 1) := by
  rw [log_shift _ a b hc (valueMap_sub_one_pow ℚ X c a) (valueMap_sub_one_pow ℚ X c b)
    (delta_nilpotent X c a b), truncatedLog, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  rfl

theorem difference_mem (N : Subgroup (FreeGroup X)) [N.Normal]
    {a b : FreeGroup X} (hab : a * b⁻¹ ∈ N) (j : ℕ) :
    difference X c a b j ∈ relationRing X N c := by
  rw [mem_relationRing]
  induction j with
  | zero => simpa [difference] using subgroupSpan_one_mem (R := ℤ) (valueMap ℚ X c) N
  | succ j ih =>
    have h : ∀ z ∈ subgroupSpan ℤ (valueMap ℚ X c) N,
        shift (valueMap ℚ X c) a b z ∈ subgroupSpan ℤ (valueMap ℚ X c) N := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨r, rfl⟩ := hz
        change valueMap ℚ X c a * valueMap ℚ X c (r : FreeGroup X) * valueMap ℚ X c b⁻¹ ∈ _
        rw [← map_mul, ← map_mul]
        apply mem_subgroupSpan
        have hN := N.mul_mem hab
          ((inferInstance : N.Normal).conj_mem (r : FreeGroup X) r.property b)
        simpa only [mul_assoc, inv_mul_cancel_left] using hN
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul n z _ hz => rw [map_zsmul]; exact Submodule.smul_mem _ n hz
    unfold difference
    rw [pow_succ', Module.End.mul_apply, delta, LinearMap.sub_apply, Module.End.one_apply]
    exact Submodule.sub_mem _ (h _ ih) ih

end

end Plotkin.Sharp
