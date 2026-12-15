import Plotkin.WeightedNormalCube
import Plotkin.WeightedCorrectionDegree
import Plotkin.CoefficientReduction

/-! # Polynomial normalization in the integral Magnus algebra -/

namespace Plotkin.Magnus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra BooleanCube WeightedSubgroupCoordinates

variable (X : Type*) (c p s : ℕ) [Fact p.Prime]

theorem valueMap_weighted_one (g : FreeGroup X) :
    valueMap (ZMod (p ^ s)) X c g - 1 ∈ weightedHigh (ZMod (p ^ s)) X c p 1 :=
  (mem_weightedHigh_one_iff _ _ _ _ _).mpr (valueMap_sub_one_mem _ _ _ _)

theorem filtered_valueMap_cube {n : ℕ} (a : FreeGroup X) (x : Fin n → FreeGroup X) :
    Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0
      (fun t => valueMap (ZMod (p ^ s)) X c (BooleanCube.product a x t)) := by
  rw [map_product]
  apply filtered_product
    (F := fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup)
    (fun {_ _} {_ _} ha hb =>
      mul_mem_weightedHigh (ZMod (p ^ s)) X p (Fact.out : p.Prime).pos ha hb)
  · rw [weightedHigh_zero]
    trivial
  · exact fun i => valueMap_weighted_one X c p s (x i)

def normalizedValue [Finite X] (N : Subgroup (FreeGroup X)) (g : FreeGroup X) :
    (Algebra (ZMod (p ^ s)) X c)ˣ :=
  normalValue c p s (freeMap (ZMod (p ^ s)) X c) N (valueMap_weighted_one X c p s) g

theorem normalizedValue_eq [Finite X] (N : Subgroup (FreeGroup X)) (hs : 0 < s)
    {a b : FreeGroup X} (hab : a⁻¹ * b ∈ N) :
    normalizedValue X c p s N a = normalizedValue X c p s N b :=
  normalValue_eq c p s (freeMap (ZMod (p ^ s)) X c) N (valueMap_weighted_one X c p s) hs hab

theorem normalizedValue_cube_degree [Finite X] (N : Subgroup (FreeGroup X)) (hs : 0 < s)
    {n : ℕ} (a : FreeGroup X) (x : Fin n → FreeGroup X) :
    DegreeLE (c * p ^ (s - 1))
      (fun t => (normalizedValue X c p s N (BooleanCube.product a x t) : Algebra (ZMod (p ^ s)) X c)) :=
  normalValue_degree c p s (freeMap (ZMod (p ^ s)) X c) N (valueMap_weighted_one X c p s)
    hs _ (filtered_valueMap_cube X c p s a x)

theorem exists_normalized_correction_degree [Finite X] (N : Subgroup (FreeGroup X))
    (I : Ideal (Algebra ℤ X c)) [I.IsTwoSided]
    (hI : ∀ u ∈ N, valueMap ℤ X c u - 1 ∈ I) (hs : 0 < s)
    {n : ℕ} (a : FreeGroup X) (x : Fin n → FreeGroup X) :
    ∃ r : Cube (FreeGroup X) n, (∀ t, r t ∈ N) ∧
      (∀ t, freeMap (ZMod (p ^ s)) X c (BooleanCube.product a x t * r t) =
        normalizedValue X c p s N (BooleanCube.product a x t)) ∧
      DegreeLE (c * p ^ (s - 1) + c * p ^ (s - 1) * c)
        (fun t => Ideal.Quotient.mk (multipleIdeal (p ^ s) I) (valueMap ℤ X c (r t) - 1)) := by
  obtain ⟨r, hr, hn⟩ := exists_normalizedCube c p s (freeMap (ZMod (p ^ s)) X c) N
    (valueMap_weighted_one X c p s) _ (filtered_valueMap_cube X c p s a x)
    (c * p ^ (s - 1)) (c * p ^ (s - 1)) le_rfl
  refine ⟨r, hr.mem c p s _ N, ?_, ?_⟩
  · intro t
    exact normalValue_eq_of_normalized c p s _ N (valueMap_weighted_one X c p s) hs _ _
      (hr.mem c p s _ N t) (hn t)
  · apply hr.degree_mod_multipleIdeal c p s _ N
      (changeCoefficients X (Int.castRingHom (ZMod (p ^ s))) c)
      (changeCoefficients_surjective X _ ZMod.intCast_surjective c)
      (fun a ha => (changeCoefficients_int_zero_iff X (p ^ s) c a).mp ha)
      (freeMap ℤ X c) (changeCoefficients_valueMap X (Int.castRingHom (ZMod (p ^ s))) c)
      I hI _ hs le_rfl
    intro u _
    have h := Ideal.pow_mem_pow (valueMap_sub_one_mem ℤ X c u) (c + 1)
    rwa [degreeIdeal_pow_eq_bot, Submodule.mem_bot] at h

end

end Plotkin.Magnus
