import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Rat.Floor

/-! # Uniform denominator clearing for vector-valued interpolation -/

namespace Plotkin

noncomputable section

open Polynomial

/-- Coefficients of the Lagrange polynomials at the nodes `0,...,d`. -/
def interpolationWeights (d k : ℕ) (i : Fin (d + 1)) : ℚ :=
  (Lagrange.basis Finset.univ (fun j : Fin (d + 1) => (j.val : ℚ)) i).coeff k

theorem interpolationWeights_moment (d k : ℕ) (j : Fin (d + 1)) :
    ∑ i : Fin (d + 1), interpolationWeights d k i * (i.val : ℚ) ^ j.val =
      (X ^ j.val : ℚ[X]).coeff k := by
  have hinj : Set.InjOn (fun i : Fin (d + 1) => (i.val : ℚ))
      (↑(Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1))) := by
    intro a _ b _ hab
    apply Fin.ext
    change (a.val : ℚ) = (b.val : ℚ) at hab
    exact_mod_cast hab
  have hdeg : (X ^ j.val : ℚ[X]).degree <
      (Finset.univ : Finset (Fin (d + 1))).card := by
    simp only [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast j.isLt
  have h := congrArg (fun p : ℚ[X] => p.coeff k)
    (Lagrange.eq_interpolate hinj hdeg)
  simpa only [interpolationWeights, Lagrange.interpolate_apply, finset_sum_coeff,
    coeff_C_mul, eval_pow, eval_X, mul_comm] using h.symm

theorem interpolate_module_coeff {A : Type*} [AddCommGroup A] [Module ℚ A]
    (d : ℕ) (k : Fin (d + 1)) (a : Fin (d + 1) → A) :
    ∑ i : Fin (d + 1), interpolationWeights d k.val i •
      (∑ j : Fin (d + 1), (i.val : ℚ) ^ j.val • a j) = a k := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, interpolationWeights_moment, coeff_X_pow]
  simp only [← Fin.ext_iff, ite_smul, one_smul, zero_smul]
  simp

theorem exists_common_denominator {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, ∃ z : ℤ, (m : ℚ) * q i = z := by
  classical
  let m := ∏ i, (q i).den
  refine ⟨m, Finset.prod_pos (fun i _ => (q i).den_pos), ?_⟩
  intro i
  have hd : (q i).den ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨t, ht⟩ := hd
  refine ⟨(t : ℤ) * (q i).num, ?_⟩
  have hq : ((q i).den : ℚ) * q i = (q i).num := by
    calc
      ((q i).den : ℚ) * q i = ((q i).den : ℚ) * ((q i).num / (q i).den) :=
        congrArg (fun z : ℚ => ((q i).den : ℚ) * z) (q i).num_div_den.symm
      _ = (q i).num := by field_simp
  rw [ht, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  rw [mul_right_comm, hq, mul_comm]

theorem exists_interpolation_denominator (d k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i : Fin (d + 1),
      ∃ z : ℤ, (m : ℚ) * interpolationWeights d k i = z :=
  exists_common_denominator _

theorem interpolated_coeff_mem {A : Type*} [AddCommGroup A] [Module ℚ A]
    (S : AddSubgroup A) (d : ℕ) (k : Fin (d + 1)) (m : ℕ)
    (hm : ∀ i : Fin (d + 1), ∃ z : ℤ, (m : ℚ) * interpolationWeights d k.val i = z)
    (a : Fin (d + 1) → A)
    (ha : ∀ i : Fin (d + 1), (∑ j : Fin (d + 1), (i.val : ℚ) ^ j.val • a j) ∈ S) :
    (m : ℚ) • a k ∈ S := by
  rw [← interpolate_module_coeff d k a, Finset.smul_sum]
  apply S.sum_mem
  intro i _
  obtain ⟨z, hz⟩ := hm i
  rw [smul_smul, hz, Int.cast_smul_eq_zsmul]
  exact S.zsmul_mem (ha i) z

theorem polynomial_coeff_mem_of_eval_mem {A : Type*} [Ring A] [Algebra ℚ A]
    (S : AddSubgroup A) (d : ℕ) (k : Fin (d + 1)) (m : ℕ)
    (hm : ∀ i : Fin (d + 1), ∃ z : ℤ, (m : ℚ) * interpolationWeights d k.val i = z)
    (p : A[X]) (hp : p.natDegree ≤ d)
    (he : ∀ i : Fin (d + 1), p.eval (i.val : A) ∈ S) :
    (m : ℚ) • p.coeff k.val ∈ S := by
  apply interpolated_coeff_mem S d k m hm (fun j => p.coeff j.val)
  intro i
  convert he i using 1
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  rw [← Fin.sum_univ_eq_sum_range (fun j => p.coeff j * (i.val : A) ^ j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def, map_pow, map_natCast, ← Nat.cast_pow]
  exact Nat.cast_comm _ _

end

end Plotkin
