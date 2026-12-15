import Plotkin.MagnusAlgebraEquiv
import Plotkin.RepresentationSpan
import Plotkin.NormalLog

/-! # A uniform integral bound for the logarithmic relation argument -/

namespace Plotkin.Magnus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra

/-- This is the ring-theoretic part of section 1. The subgroup-span intersection
theorem is needed separately to turn the conclusion into group membership. -/
theorem exists_integral_relationSpan_bound (c : ℕ) (hc : 0 < c) :
    ∃ k : ℕ, 0 < k ∧ ∀ (X : Type*) (N : Subgroup (FreeGroup X)) [N.Normal]
      (g : FreeGroup X) (z : Algebra ℤ X c),
      z ∈ relationSpan ℤ (valueMap ℤ X c) N →
      valueMap ℤ X c g - 1 = k • z →
      valueMap ℤ X c g ∈ subgroupSpan ℤ (valueMap ℤ X c) N := by
  obtain ⟨m, hmpos, hm⟩ := exists_interpolation_denominator (2 * c) 1
  refine ⟨c.factorial * m, Nat.mul_pos (Nat.factorial_pos c) hmpos, ?_⟩
  intro X N _ g z hz he
  let φ : Algebra ℤ X c →ₐ[ℤ] Algebra ℚ X c :=
    (changeCoefficients X (Int.castRingHom ℚ) c).toIntAlgHom
  have hφ : Function.Injective φ := changeCoefficients_injective X (Int.castRingHom ℚ)
    Int.cast_injective c
  have hρ : φ.toMonoidHom.comp (valueMap ℤ X c) = valueMap ℚ X c := by
    apply MonoidHom.ext
    intro f
    exact changeCoefficients_valueMap X (Int.castRingHom ℚ) c f
  have hzQ : φ z ∈ relationSpan ℤ (valueMap ℚ X c) N := by
    have h := relationSpan_map_mem φ (valueMap ℤ X c) N hz
    rwa [hρ] at h
  have heQ : valueMap ℚ X c g - 1 = ((c.factorial * m : ℕ) : ℚ) • φ z := by
    have h := congrArg φ he
    simpa only [map_sub, map_one, map_nsmul, Nat.cast_smul_eq_nsmul,
      RingHom.toIntAlgHom_apply, changeCoefficients_valueMap, φ] using h
  have hmem := representation_mem_of_scaled_relationSpan c hc m hm (valueMap ℚ X c) N
    (subgroupAlgebra (R := ℤ) (valueMap ℚ X c) N)
    (fun _ hg => mem_subgroupAlgebra _ _ hg) (valueMap_sub_one_pow ℚ X c)
    (logarithm X c) (logarithm_valueMap X c) g hzQ heQ
  change valueMap ℚ X c g ∈ (subgroupAlgebra (R := ℤ) (valueMap ℚ X c) N).toSubmodule at hmem
  rw [subgroupAlgebra_toSubmodule] at hmem
  apply subgroupSpan_mem_of_map φ hφ (valueMap ℤ X c) N
  rw [hρ]
  change changeCoefficients X (Int.castRingHom ℚ) c (valueMap ℤ X c g) ∈ _
  rwa [changeCoefficients_valueMap]

end

end Plotkin.Magnus
