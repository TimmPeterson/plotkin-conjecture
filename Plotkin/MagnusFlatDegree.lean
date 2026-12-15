import Plotkin.MagnusFlatClass
import Plotkin.MagnusCubeDegree
import Plotkin.FlatUnitDegree
import Plotkin.IntegerCoordinateReduction

/-! # A uniform degree bound for the flat Magnus coset invariant -/

namespace Plotkin.Magnus

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open TruncatedWordAlgebra WeightedSubgroupCoordinates BooleanCube

variable (X : Type*) [Finite X] (c p s : ℕ) [Fact p.Prime]
variable (N : Subgroup (FreeGroup X)) [N.Normal]
variable (I : Ideal (Algebra ℤ X c)) [I.IsTwoSided]
variable (hI : ∀ g ∈ N, valueMap ℤ X c g - 1 ∈ I)
variable {ι : Type*} [Fintype ι] {k : ℕ}
variable (b : Module.Basis.SmithNormalForm (I.restrictScalars ℤ) ι k)
variable (hsat : ∀ (q : ℕ), q.Coprime p → ∀ x : Algebra ℤ X c, q • x ∈ I → x ∈ I)

include hsat in
theorem normalizedFlatClass_cube_degree (hc : 0 < c) (hs : 0 < s)
    {n : ℕ} (a : FreeGroup X) (x : Fin n → FreeGroup X) :
    DegreeLE (max (c + c * p ^ s * flatDigitExponent p (liftParameter p s))
      (c + (c * p ^ (s - 1) + c * p ^ (s - 1) * c) + c))
      (fun t => normalizedFlatClass X c p s N I hI b (BooleanCube.product a x t)) := by
  let f := BooleanCube.product a x
  have hf := filtered_valueMap_cube X c p s a x
  obtain ⟨r, hr, hn⟩ := exists_normalizedCube c p s (freeMap (ZMod (p ^ s)) X c) N
    (valueMap_weighted_one X c p s) f hf (c * p ^ (s - 1)) (c * p ^ (s - 1)) le_rfl
  let f₀ : Cube (Algebra ℤ X c) n := fun t => valueMap ℤ X c (f t)⁻¹ - 1
  let g₀ : Cube (Algebra ℤ X c) n := fun t => valueMap ℤ X c (f t * r t)⁻¹ - 1
  have hf₀ : DegreeLE c f₀ := (valueMap_inverse_cube_degree ℤ X c a x).sub (degree_const c n 1)
  have hfg : ∀ t, g₀ t - f₀ t ∈ I := by
    intro t
    have hrel : (f t * r t)⁻¹ * ((f t)⁻¹)⁻¹ ∈ N := by
      simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using
        N.inv_mem (hr.mem c p s _ N t)
    simpa only [g₀, f₀, sub_sub_sub_cancel_right] using
      representation_sub_mem (freeMap ℤ X c) N I hI hrel
  have hgi := filtered_valueMap_inverse X c p s (fun t => f t * r t)
    (hr.mul_input_filtered c p s _ N f hf)
  have hg₀ : Filtered (fun j => (weightedHigh (ZMod (p ^ s)) X c p j).toAddSubgroup) 0
      (fun t => changeCoefficients X (Int.castRingHom (ZMod (p ^ s))) c (g₀ t)) := by
    have hh := hgi.sub (filtered_const _ n 0 (a := 1) (by rw [weightedHigh_zero]; trivial))
    simpa only [g₀, map_sub, map_one, changeCoefficients_valueMap] using hh
  have hdigits (i : ι) (l : Fin s) : DegreeLE (c * p ^ l.val)
      (fun t => ((((b.bM.repr (g₀ t) i : ZMod (p ^ s)).val / p ^ l.val) % p : ℕ) : ZMod p)) :=
    integer_coordinate_digit_degree X c p s hc (b.bM.coord i) g₀ hg₀ l.val l.isLt
  have hSl := smithIdealLift_degree b p s hsat f₀ g₀ hf₀ hfg hdigits
  have hri := (hr.inv c p s _ N).degree_mod_multipleIdeal c p s _ N
    (changeCoefficients X (Int.castRingHom (ZMod (p ^ s))) c)
    (changeCoefficients_surjective X _ ZMod.intCast_surjective c)
    (fun a ha => (changeCoefficients_int_zero_iff X (p ^ s) c a).mp ha)
    (freeMap ℤ X c) (changeCoefficients_valueMap X (Int.castRingHom (ZMod (p ^ s))) c)
    I hI (fun u _ => valueMap_nilpotent ℤ X c u) hs le_rfl
  have hd := flatUnitValue_mul_degree (p ^ s) I
    (changeCoefficients X (Int.castRingHom (ZMod (p ^ s))) c)
    (fun a ha => (changeCoefficients_int_zero_iff X (p ^ s) c a).mp ha)
    (basisResidueLift b.bM p s)
    (smithIdealLift_reduction b p s _ (changeCoefficients_int_zero_iff X (p ^ s) c))
    (fun t => freeMap ℤ X c (f t)) (fun t => freeMap ℤ X c (r t))
    (fun t => hI _ (hr.mem c p s _ N t)) (valueMap_cube_degree ℤ X c a x)
    (by simpa only [← map_inv] using valueMap_inverse_cube_degree ℤ X c a x)
    (by simpa only [map_inv] using hri)
    (by simpa only [g₀, valueMap, MonoidHom.comp_apply, Units.coeHom_apply, map_inv, map_mul] using hSl)
  have hclass := hd.map (QuotientAddGroup.mk'
    (congruenceImage (freeMap ℤ X c) N (changeCoefficients X (Int.castRingHom (ZMod (p ^ s))) c)
      (p ^ s) I hI (fun a ha => (changeCoefficients_int_zero_iff X (p ^ s) c a).mp ha)))
  convert hclass using 1
  ext t
  have hnormal := normalValue_eq_of_normalized c p s (freeMap (ZMod (p ^ s)) X c) N
    (valueMap_weighted_one X c p s) hs (f t) (r t) (hr.mem c p s _ N t) (hn t)
  have he := normalizedFlatClass_eq_of_correction X c p s N I hI b hsat (f t) (r t)
    (hr.mem c p s _ N t) hnormal
  simpa only [flatClass, map_mul] using he

end

end Plotkin.Magnus
