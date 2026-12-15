import Plotkin.LogSeries
import Plotkin.Factorial

/-! # Evaluating the formal logarithm at nilpotent elements -/

namespace Plotkin.NilpotentSeries

noncomputable section

open PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
theorem hasSubst_C {x : A} (hx : IsNilpotent x) : HasSubst (C x) := by
  change IsNilpotent (MvPowerSeries.constantCoeff (C x))
  simpa using hx

/-- Evaluation at a nilpotent element, performed purely algebraically by
substitution into a constant power series. -/
def eval (x : A) (_hx : IsNilpotent x) (f : PowerSeries ℚ) : A :=
  constantCoeff (PowerSeries.subst (C x) f)

@[simp]
theorem eval_one (x : A) (hx : IsNilpotent x) : eval x hx 1 = 1 := by
  simp [eval, ← coe_substAlgHom (hasSubst_C hx)]

@[simp]
theorem eval_X (x : A) (hx : IsNilpotent x) : eval x hx X = x := by
  rw [eval, subst_X (hasSubst_C hx)]
  simp

theorem eval_add (x : A) (hx : IsNilpotent x) (f g : PowerSeries ℚ) :
    eval x hx (f + g) = eval x hx f + eval x hx g := by
  simp only [eval, subst_add (hasSubst_C hx), map_add]

theorem eval_eq_sum (x : A) (hx : IsNilpotent x) (f : PowerSeries ℚ)
    {n : ℕ} (hn : x ^ n = 0) :
    eval x hx f = ∑ i ∈ Finset.range n, coeff i f • x ^ i := by
  rw [eval]
  change MvPowerSeries.constantCoeff (PowerSeries.subst (C x) f) = _
  rw [constantCoeff_subst (hasSubst_C hx)]
  simp only [map_pow]
  change (∑ᶠ i, coeff i f • x ^ i) = _
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply Finset.mem_range.mpr
  by_contra h
  have hpow : x ^ i = 0 := pow_eq_zero_of_le (Nat.le_of_not_gt h) hn
  exact hi (by simp [hpow])

theorem subst_C_eq_C_eval (x : A) (hx : IsNilpotent x) (f : PowerSeries ℚ) :
    PowerSeries.subst (C x) f = C (eval x hx f) := by
  ext n
  cases n with
  | zero => simp [eval]
  | succ n =>
    rw [coeff_subst' (hasSubst_C hx)]
    simp only [coeff_succ_C]
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    rw [show (C x : PowerSeries A) ^ i = C (x ^ i) from (map_pow C x i).symm]
    rw [coeff_succ_C, smul_zero]

theorem eval_exp (x : A) (hx : IsNilpotent x) :
    eval x hx (PowerSeries.exp ℚ) = IsNilpotent.exp x := by
  obtain ⟨n, hn⟩ := hx
  rw [eval_eq_sum x ⟨n, hn⟩ _ hn, IsNilpotent.exp_eq_sum hn]
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div]

theorem isNilpotent_eval_logSeries (x : A) (hx : IsNilpotent x) :
    IsNilpotent (eval x hx logSeries) := by
  have hl := PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_logSeries
  change IsNilpotent (MvPowerSeries.constantCoeff (PowerSeries.subst (C x) logSeries))
  simpa only [HasSubst, coe_substAlgHom] using hl.comp (hasSubst_C hx)

theorem exp_eval_logSeries (x : A) (hx : IsNilpotent x) :
    IsNilpotent.exp (eval x hx logSeries) = 1 + x := by
  have hl := PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_logSeries
  have hy := isNilpotent_eval_logSeries x hx
  have hcomp : eval x hx (PowerSeries.subst logSeries (PowerSeries.exp ℚ)) =
      eval (eval x hx logSeries) hy (PowerSeries.exp ℚ) := by
    change constantCoeff (PowerSeries.subst (C x)
      (PowerSeries.subst logSeries (PowerSeries.exp ℚ))) = _
    rw [subst_comp_subst_apply hl (hasSubst_C hx), subst_C_eq_C_eval x hx logSeries]
    rfl
  have he := congrArg (eval x hx) exp_subst_logSeries
  rw [hcomp, eval_exp, eval_add, eval_one, eval_X] at he
  exact he

theorem eval_logSeries_eq_sum (x : A) (hx : IsNilpotent x) {c : ℕ}
    (hc : x ^ (c + 1) = 0) :
    eval x hx logSeries =
      ∑ i ∈ Finset.range c, ((-1 : ℚ) ^ i / (i + 1)) • x ^ (i + 1) := by
  rw [eval_eq_sum x hx logSeries hc, Finset.sum_range_succ']
  simp only [coeff_logSeries_succ, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_logSeries, zero_smul, add_zero, div_eq_mul_inv, Nat.cast_add, Nat.cast_one]

end

end Plotkin.NilpotentSeries

namespace Plotkin

noncomputable section

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The finite logarithm in a possibly noncommutative rational algebra. -/
def truncatedLog (c : ℕ) (x : A) : A :=
  ∑ i ∈ Finset.range c, ((-1 : ℚ) ^ i / (i + 1)) • x ^ (i + 1)

@[simp]
theorem truncatedLog_zero (c : ℕ) : truncatedLog c (0 : A) = 0 := by
  simp [truncatedLog]

theorem map_truncatedLog {B : Type*} [Ring B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (c : ℕ) (x : A) :
    f (truncatedLog c x) = truncatedLog c (f x) := by
  simp [truncatedLog, map_sum, map_smul, map_pow]

theorem truncatedLog_pow_eq_zero {c : ℕ} {x : A} (hx : x ^ (c + 1) = 0) :
    truncatedLog c x ^ (c + 1) = 0 := by
  let y := ∑ i ∈ Finset.range c, ((-1 : ℚ) ^ i / (i + 1)) • x ^ i
  have he : truncatedLog c x = x * y := by
    simp only [truncatedLog, y, Finset.mul_sum, mul_smul_comm, ← pow_succ']
  have hcomm : Commute x y := by
    apply Commute.sum_right
    intro i _
    change x * (((-1 : ℚ) ^ i / (i + 1)) • x ^ i) =
      (((-1 : ℚ) ^ i / (i + 1)) • x ^ i) * x
    rw [mul_smul_comm, smul_mul_assoc, ← pow_succ, ← pow_succ']
  rw [he, hcomm.mul_pow, hx, zero_mul]

theorem isNilpotent_truncatedLog {c : ℕ} {x : A} (hx : x ^ (c + 1) = 0) :
    IsNilpotent (truncatedLog c x) := by
  exact ⟨c + 1, truncatedLog_pow_eq_zero hx⟩

theorem exp_truncatedLog {c : ℕ} {x : A} (hx : x ^ (c + 1) = 0) :
    IsNilpotent.exp (truncatedLog c x) = 1 + x := by
  let B := Algebra.adjoin ℚ ({x} : Set A)
  letI : CommRing B := Algebra.adjoinCommRingOfComm ℚ (by simp)
  let y : B := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hy : y ^ (c + 1) = 0 := Subtype.ext hx
  have he := NilpotentSeries.exp_eval_logSeries y ⟨c + 1, hy⟩
  rw [NilpotentSeries.eval_logSeries_eq_sum y ⟨c + 1, hy⟩ hy] at he
  change IsNilpotent.exp (truncatedLog c y) = 1 + y at he
  have hmap := congrArg B.val he
  rw [IsNilpotent.map_exp (isNilpotent_truncatedLog hy), map_truncatedLog,
    map_add, map_one] at hmap
  exact hmap

theorem one_add_mem_of_log_factorial (S : Subring A) {c : ℕ} {x y : A}
    (hx : x ^ (c + 1) = 0) (hy : y ∈ S)
    (he : truncatedLog c x = (c.factorial : ℚ) • y) : 1 + x ∈ S := by
  rw [← exp_truncatedLog hx]
  exact exp_mem_of_factorial_smul S (truncatedLog_pow_eq_zero hx) hy he

end

end Plotkin
