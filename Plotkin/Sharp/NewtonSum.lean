import Plotkin.Sharp.Leading
import Plotkin.Sharp.Powers

/-! # The complete logarithmic estimate for a sum of relations -/

namespace Plotkin.Sharp

noncomputable section

open Magnus TruncatedWordAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X ι : Type*} {c q : ℕ} {f : FreeGroup X}
  {t : Finset ι} {n : ι → ℤ} {a b : ι → FreeGroup X}

/-- Coefficients in the Newton expansion of a sum of logarithmic differences. -/
def newtonSum (c : ℕ) (t : Finset ι) (n : ι → ℤ) (a b : ι → FreeGroup X) (j : ℕ) :
    TruncatedWordAlgebra.Algebra ℚ X c :=
  ∑ i ∈ t, n i • difference X c (a i) (b i) j

theorem newtonSum_degree (j : ℕ) :
    newtonSum c t n a b j ∈ degreeIdeal ℚ X c j := by
  apply (degreeIdeal ℚ X c j).sum_mem
  intro i _
  exact (degreeIdeal ℚ X c j).toAddSubgroup.zsmul_mem (delta_pow_degree X c (a i) (b i) j 1) _

theorem newtonSum_mem (N : Subgroup (FreeGroup X)) [N.Normal]
    (hr : ∀ i, a i * (b i)⁻¹ ∈ N) (j : ℕ) :
    newtonSum c t n a b j ∈ relationRing X N c := by
  apply Subring.sum_mem
  intro i _
  exact Subring.zsmul_mem _ (difference_mem X c N (hr i) _) _

theorem newtonSum_initial (j : ℕ) :
    component ℚ X c j (newtonSum c t n a b j) =
      ∑ i ∈ t, n i • initial (gradedMap ℚ X c (first (b i)))
        (gradedMap ℚ X c (first (a i) - first (b i))) j := by
  simp only [newtonSum, map_sum, map_zsmul, component_difference]

theorem Equation.newton_congruence (he : Equation c q f t n a b)
    (hc : 2 ≤ c) (hq : 0 < q) {p s : ℕ} (hp : p.Prime) (hpow : c = p ^ (s + 1))
    (N : Subgroup (FreeGroup X)) [N.Normal]
    (hr : ∀ i, a i * (b i)⁻¹ ∈ N)
    (hd : ∀ i, ∃ w, first (a i) - first (b i) = p • w) :
    ∃ z ∈ relationRing X N c,
      newtonSum c t n a b c - newtonSum c t n a b (p ^ s) ^ p = p • z := by
  have hl := he.last_term hc hq hp hpow N hr hd
  obtain ⟨z, hz, h⟩ := initial_congruence (gradedMap ℚ X c) (forms N) hp hpow t n
    (fun i => first (b i)) (fun i => first (a i) - first (b i))
    (fun i => first_mem_forms N (hr i)) hd hl
  refine ⟨component ℚ X c c z, leadingRing_top (envelope_le_leading N hz), ?_⟩
  have htop : component ℚ X c c (newtonSum c t n a b c) = newtonSum c t n a b c :=
    component_eq_self_top ℚ X (newtonSum_degree _)
  have heq : p ^ s * p = c := (pow_succ p s).symm.trans hpow.symm
  obtain ⟨hm, hm'⟩ := component_power
    (newtonSum_degree (c := c) (t := t) (n := n) (a := a) (b := b) (p ^ s)) p
  rw [heq] at hm hm'
  rw [← newtonSum_initial, ← newtonSum_initial, htop, ← hm', component_eq_self_top ℚ X hm] at h
  have he' := congrArg (component ℚ X c c) h
  rwa [map_sub, htop, component_eq_self_top ℚ X hm, map_nsmul] at he'

theorem Equation.logarithm (he : Equation c q f t n a b) (hc : 0 < c) :
    truncatedLog c (valueMap ℚ X c f - 1) =
      q • ∑ j ∈ Finset.range c,
        ((-1 : ℚ) ^ j / (j + 1)) • newtonSum c t n a b (j + 1) := by
  let L := ((Magnus.logarithm X c).restrictScalars ℤ).comp
    (changeCoefficients X (Int.castRingHom ℚ) c).toIntAlgHom.toLinearMap
  have hL (g : FreeGroup X) :
      L (valueMap ℤ X c g) = truncatedLog c (valueMap ℚ X c g - 1) := by
    change Magnus.logarithm X c (changeCoefficients X (Int.castRingHom ℚ) c
      (valueMap ℤ X c g)) = _
    rw [changeCoefficients_valueMap, logarithm_valueMap]
  have h := he.linear L _ hL
  simp only [map_one, sub_self, truncatedLog_zero, sub_zero, difference_log X c _ _ hc] at h
  rw [h]
  congr 1
  simp only [newtonSum, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm]

/-- Absorb the alternating signs in the coefficients, leaving the same
negative scalar at every weight in the exponential calculation. -/
def signedSum (c : ℕ) (t : Finset ι) (n : ι → ℤ) (a b : ι → FreeGroup X) (j : ℕ) :
    TruncatedWordAlgebra.Algebra ℚ X c :=
  ((-1 : ℤ) ^ j) • newtonSum c t n a b j

theorem Equation.signed_log {p s : ℕ} (he : Equation c (p ^ s) f t n a b)
    (hc : 0 < c) :
    truncatedLog c (valueMap ℚ X c f - 1) =
      ∑ i, newtonTerm p s (signedSum c t n a b) i := by
  rw [he.logarithm hc, Finset.smul_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  unfold newtonTerm signedSum
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.cast_add, Nat.cast_one, pow_succ (-1 : ℚ)]
  congr 1
  ring

theorem Equation.local_integrality {p s : ℕ} (he : Equation c (p ^ s) f t n a b)
    (hc : 2 ≤ c) (hp : p.Prime) (hpow : c ≤ p ^ (s + 1))
    (N : Subgroup (FreeGroup X)) [N.Normal]
    (hr : ∀ i, a i * (b i)⁻¹ ∈ N)
    (hd : ∀ i, ∃ w, first (a i) - first (b i) = p • w) :
    valueMap ℚ X c f ∈ localRing p (relationRing X N c) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hf := valueMap_sub_one_pow ℚ X c f
  rw [← exp_truncatedLog_representation _ _ hf]
  apply exp_newton_mem p s _ (signedSum c t n a b) hpow _ _ _
    (truncatedLog_pow_eq_zero hf) (he.signed_log (by omega))
  · intro j _ _
    exact Subring.zsmul_mem _ (newtonSum_mem N hr j) _
  · intro j _ _
    exact (degreeIdeal ℚ X c j).toAddSubgroup.zsmul_mem (newtonSum_degree j) _
  · intro h
    obtain ⟨z, hz, he'⟩ := he.newton_congruence hc (pow_pos hp.pos _) hp h N hr hd
    refine ⟨((-1 : ℤ) ^ c) • z, Subring.zsmul_mem _ hz _, ?_⟩
    have hsign : ((-1 : ℤ) ^ (p ^ s)) ^ p = (-1 : ℤ) ^ c := by
      rw [← pow_mul, ← pow_succ, ← h]
    unfold signedSum
    rw [smul_pow, hsign, ← smul_sub, he', smul_comm]

end

end Plotkin.Sharp
