import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp

/-! # The formal logarithm and its exponential -/

namespace Plotkin

noncomputable section

open PowerSeries

/-- The formal power series for `log(1 + X)` over the rationals. -/
def logSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (-1 : ℚ) ^ (n - 1) / n

@[simp]
theorem constantCoeff_logSeries : constantCoeff logSeries = 0 := by
  simp [logSeries, ← coeff_zero_eq_constantCoeff_apply]

@[simp]
theorem coeff_logSeries_succ (n : ℕ) :
    coeff (n + 1) logSeries = (-1 : ℚ) ^ n / (n + 1 : ℕ) := by
  simp [logSeries]

@[simp]
theorem coeff_derivative_logSeries (n : ℕ) :
    coeff n (derivative ℚ logSeries) = (-1 : ℚ) ^ n := by
  rw [coeff_derivative, coeff_logSeries_succ]
  push_cast
  field_simp

theorem derivative_logSeries_mul_one_add_X :
    derivative ℚ logSeries * (1 + X) = 1 := by
  rw [mul_add, mul_one]
  ext n
  cases n with
  | zero =>
    simp only [map_add, coeff_zero_mul_X, add_zero]
    simpa only [coeff_zero_eq_constantCoeff_apply, map_one, pow_zero] using
      coeff_derivative_logSeries 0
  | succ n => simp [coeff_succ_mul_X, pow_succ]

private theorem eq_zero_of_derivative_mul_one_add_X (f : PowerSeries ℚ)
    (hd : derivative ℚ f * (1 + X) = f) (hc : constantCoeff f = 0) : f = 0 := by
  have hcoeff : ∀ n, coeff n f = 0 := by
    intro n
    induction n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using hc
    | succ n ih =>
      have he := congrArg (coeff n) hd
      rw [mul_add, mul_one, map_add, coeff_derivative, ih] at he
      have hX : coeff n (derivative ℚ f * X) = 0 := by
        cases n with
        | zero => simp
        | succ n => rw [coeff_succ_mul_X, coeff_derivative, ih, zero_mul]
      rw [hX, add_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)
  ext n
  simpa using hcoeff n

theorem exp_subst_logSeries : PowerSeries.subst logSeries (PowerSeries.exp ℚ) = 1 + X := by
  have hl : PowerSeries.HasSubst logSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_logSeries
  let E := PowerSeries.subst logSeries (PowerSeries.exp ℚ)
  have hd : derivative ℚ E * (1 + X) = E := by
    dsimp [E]
    rw [derivative_subst ℚ hl, derivative_exp, mul_assoc,
      derivative_logSeries_mul_one_add_X, mul_one]
  have hc : constantCoeff E = 1 := by
    change MvPowerSeries.constantCoeff (PowerSeries.subst logSeries (PowerSeries.exp ℚ)) = 1
    rw [constantCoeff_subst hl, finsum_eq_single _ 0]
    · simp
    · intro n hn
      have h0 : MvPowerSeries.constantCoeff logSeries = 0 := constantCoeff_logSeries
      simp [hn, h0]
  apply sub_eq_zero.mp
  apply eq_zero_of_derivative_mul_one_add_X
  · change derivative ℚ (E - (1 + X)) * (1 + X) = E - (1 + X)
    simpa [sub_mul] using hd
  · simpa using sub_eq_zero.mpr hc

end

end Plotkin
