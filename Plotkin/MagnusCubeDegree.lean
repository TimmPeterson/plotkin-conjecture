import Plotkin.MagnusNormalization

/-! # Integral and modular degree estimates for Magnus cubes and their inverses -/

namespace Plotkin.Magnus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra BooleanCube

variable (R X : Type*) [CommRing R] (c : ℕ)

theorem valueMap_nilpotent (g : FreeGroup X) : (valueMap R X c g - 1) ^ (c + 1) = 0 := by
  have h := Ideal.pow_mem_pow (valueMap_sub_one_mem R X c g) (c + 1)
  rwa [degreeIdeal_pow_eq_bot, Submodule.mem_bot] at h

theorem filtered_valueMap_cube_integral {n : ℕ} (a : FreeGroup X) (x : Fin n → FreeGroup X) :
    Filtered (fun k => (degreeIdeal R X c k).toAddSubgroup) 0
      (fun t => valueMap R X c (BooleanCube.product a x t)) := by
  rw [map_product]
  exact filtered_product (fun {_ _} {_ _} ha hb => mul_mem_degreeIdeal R X ha hb)
    (mem_degreeIdeal_zero R X c _) _ (fun i => valueMap_sub_one_mem R X c (x i))

theorem degree_of_filtered {n : ℕ} (f : Cube (Algebra R X c) n)
    (hf : Filtered (fun k => (degreeIdeal R X c k).toAddSubgroup) 0 f) : DegreeLE c f := by
  apply hf.mono
  intro j a ha
  by_cases hj : j ≤ c
  · simp [degreeFiltration, hj]
  · simp only [degreeFiltration, if_neg hj, AddSubgroup.mem_bot]
    have h := degreeIdeal_antitone R X c (by omega : c + 1 ≤ j) ha
    rwa [degreeIdeal_top_eq_bot, Submodule.mem_bot] at h

theorem valueMap_cube_degree {n : ℕ} (a : FreeGroup X) (x : Fin n → FreeGroup X) :
    DegreeLE c (fun t => valueMap R X c (BooleanCube.product a x t)) :=
  degree_of_filtered R X c _ (filtered_valueMap_cube_integral R X c a x)

theorem valueMap_inverse_cube_degree {n : ℕ} (a : FreeGroup X) (x : Fin n → FreeGroup X) :
    DegreeLE c (fun t => valueMap R X c (BooleanCube.product a x t)⁻¹) := by
  apply degree_of_filtered R X c
  have h := (filtered_valueMap_cube_integral R X c a x).unit_inv
    (fun _ _ h => degreeIdeal_antitone R X c h)
    (fun {_ _} {_ _} ha hb => mul_mem_degreeIdeal R X ha hb) (mem_degreeIdeal_zero R X c 1)
    (fun t => freeMap R X c (BooleanCube.product a x t)) c
    (fun t => valueMap_nilpotent R X c (BooleanCube.product a x t))
  simpa only [← map_inv] using h

variable (p s : ℕ) [Fact p.Prime]

theorem filtered_valueMap_inverse {n : ℕ} (f : Cube (FreeGroup X) n)
    (hf : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0
      (fun t => valueMap (ZMod (p ^ s)) X c (f t))) :
    Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0
      (fun t => valueMap (ZMod (p ^ s)) X c (f t)⁻¹) := by
  have h := hf.unit_inv (fun _ _ h => weightedHigh_antitone (ZMod (p ^ s)) X c p h)
    (fun {_ _} {_ _} ha hb => mul_mem_weightedHigh (ZMod (p ^ s)) X p (Fact.out : p.Prime).pos ha hb)
    (by change 1 ∈ weightedHigh (ZMod (p ^ s)) X c p 0; rw [weightedHigh_zero]; trivial)
    (fun t => freeMap (ZMod (p ^ s)) X c (f t)) c
    (fun t => valueMap_nilpotent (ZMod (p ^ s)) X c (f t))
  simpa only [← map_inv] using h

end

end Plotkin.Magnus
