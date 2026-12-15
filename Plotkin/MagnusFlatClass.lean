import Plotkin.MagnusNormalization
import Plotkin.SmithIdealLift
import Plotkin.FlatClass

/-! # The flat coset invariant in the integral Magnus algebra -/

namespace Plotkin.Magnus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra WeightedSubgroupCoordinates

variable (X : Type*) [Finite X] (c p s : ℕ) [Fact p.Prime]
variable (N : Subgroup (FreeGroup X))

def normalizedElement (g : FreeGroup X) : FreeGroup X :=
  g * normalCorrection c p s (freeMap (ZMod (p ^ s)) X c) N (valueMap_weighted_one X c p s) g

theorem normalizedElement_reduction (g : FreeGroup X) :
    changeCoefficients X (Int.castRingHom (ZMod (p ^ s))) c
      (valueMap ℤ X c (normalizedElement X c p s N g)) = (normalizedValue X c p s N g).val :=
  changeCoefficients_valueMap X (Int.castRingHom (ZMod (p ^ s))) c _

theorem normalizedElement_coset [N.Normal] (g : FreeGroup X) :
    QuotientGroup.mk' N (normalizedElement X c p s N g) = QuotientGroup.mk' N g := by
  have he : QuotientGroup.mk' N
      (normalCorrection c p s _ N (valueMap_weighted_one X c p s) g) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (normalCorrection_mem c p s _ N (valueMap_weighted_one X c p s) g)
  rw [normalizedElement, map_mul, he, mul_one]

theorem normalizedValue_one (hs : 0 < s) : normalizedValue X c p s N 1 = 1 :=
  normalValue_one c p s _ N (valueMap_weighted_one X c p s) hs

variable (I : Ideal (Algebra ℤ X c)) [I.IsTwoSided]
variable (hI : ∀ g ∈ N, valueMap ℤ X c g - 1 ∈ I)
variable {ι : Type*} [Fintype ι] {k : ℕ}
variable (b : Module.Basis.SmithNormalForm (I.restrictScalars ℤ) ι k)

def normalizedFlatClass (g : FreeGroup X) :=
  flatClass (freeMap ℤ X c) N (changeCoefficients X (Int.castRingHom (ZMod (p ^ s))) c)
    (p ^ s) I hI (fun a ha => (changeCoefficients_int_zero_iff X (p ^ s) c a).mp ha)
    (basisResidueLift b.bM p s) (normalizedElement X c p s N g)

variable (hsat : ∀ (q : ℕ), q.Coprime p → ∀ x : Algebra ℤ X c, q • x ∈ I → x ∈ I)

include hsat in
theorem normalizedFlatClass_eq [N.Normal] (hs : 0 < s)
    {a d : FreeGroup X} (had : a⁻¹ * d ∈ N) :
    normalizedFlatClass X c p s N I hI b a = normalizedFlatClass X c p s N I hI b d := by
  apply Eq.symm
  apply flatClass_congr
    (hS := smithIdealLift_reduction b p s _ (changeCoefficients_int_zero_iff X (p ^ s) c))
    (hflat := smithIdealLift_flat b p s hsat _
      (fun a ha => (changeCoefficients_int_zero_iff X (p ^ s) c a).mp ha))
  · apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N (_ * _⁻¹) = 1
    rw [map_mul, map_inv, normalizedElement_coset, normalizedElement_coset]
    have he : QuotientGroup.mk' N a = QuotientGroup.mk' N d := QuotientGroup.eq.mpr had
    rw [he, mul_inv_cancel]
  · change changeCoefficients X _ c (valueMap ℤ X c (normalizedElement X c p s N d)) =
      changeCoefficients X _ c (valueMap ℤ X c (normalizedElement X c p s N a))
    rw [normalizedElement_reduction, normalizedElement_reduction,
      normalizedValue_eq X c p s N hs had]

include hsat in
theorem normalizedFlatClass_one (hs : 0 < s) :
    normalizedFlatClass X c p s N I hI b 1 = 0 := by
  have he := flatClass_congr (freeMap ℤ X c) N
    (changeCoefficients X (Int.castRingHom (ZMod (p ^ s))) c) (p ^ s) I hI
    (fun a ha => (changeCoefficients_int_zero_iff X (p ^ s) c a).mp ha)
    (basisResidueLift b.bM p s)
    (smithIdealLift_reduction b p s _ (changeCoefficients_int_zero_iff X (p ^ s) c))
    (smithIdealLift_flat b p s hsat _
      (fun a ha => (changeCoefficients_int_zero_iff X (p ^ s) c a).mp ha))
    (a := 1) (b := normalizedElement X c p s N 1)
    (by simpa only [normalizedElement, one_mul, inv_one, mul_one] using
      normalCorrection_mem c p s _ N (valueMap_weighted_one X c p s) 1)
    (by change changeCoefficients X _ c (valueMap ℤ X c (normalizedElement X c p s N 1)) = _
        rw [normalizedElement_reduction, normalizedValue_one X c p s N hs]
        simp)
  exact he.trans (flatClass_one _ _ _ _ _ _ _ _ (basisResidueLift_zero b.bM p s))

include hsat in
theorem normalizedFlatClass_eq_of_correction [N.Normal] (g r : FreeGroup X) (hr : r ∈ N)
    (hn : freeMap (ZMod (p ^ s)) X c (g * r) = normalizedValue X c p s N g) :
    normalizedFlatClass X c p s N I hI b g =
      flatClass (freeMap ℤ X c) N (changeCoefficients X (Int.castRingHom (ZMod (p ^ s))) c)
        (p ^ s) I hI (fun a ha => (changeCoefficients_int_zero_iff X (p ^ s) c a).mp ha)
        (basisResidueLift b.bM p s) (g * r) := by
  apply Eq.symm
  apply flatClass_congr
    (hS := smithIdealLift_reduction b p s _ (changeCoefficients_int_zero_iff X (p ^ s) c))
    (hflat := smithIdealLift_flat b p s hsat _
      (fun a ha => (changeCoefficients_int_zero_iff X (p ^ s) c a).mp ha))
  · apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N (_ * _⁻¹) = 1
    have hrq : QuotientGroup.mk' N r = 1 := (QuotientGroup.eq_one_iff _).mpr hr
    rw [map_mul, map_inv, normalizedElement_coset, map_mul, hrq, mul_one, mul_inv_cancel]
  · change changeCoefficients X _ c (valueMap ℤ X c (g * r)) =
      changeCoefficients X _ c (valueMap ℤ X c (normalizedElement X c p s N g))
    rw [changeCoefficients_valueMap, normalizedElement_reduction]
    exact congrArg Units.val hn

include hsat in
theorem normalizedFlatClass_separates [N.Normal] (g : FreeGroup X)
    (hgI : valueMap ℤ X c g - 1 ∈ I) (hgn : normalizedValue X c p s N g = 1)
    (hg : normalizedFlatClass X c p s N I hI b g = 0) :
    ∃ u : FreeGroup X, QuotientGroup.mk' N u = QuotientGroup.mk' N g ∧
      valueMap ℤ X c u - 1 ∈ multipleIdeal (p ^ s) I := by
  have heI : valueMap ℤ X c (normalizedElement X c p s N g) - 1 ∈ I := by
    unfold normalizedElement
    rw [map_mul]
    have hr := hI _ (normalCorrection_mem c p s _ N (valueMap_weighted_one X c p s) g)
    convert I.add_mem (I.mul_mem_left (valueMap ℤ X c g) hr) hgI using 1 <;> noncomm_ring
  obtain ⟨r, hr, _, hgr⟩ := flatClass_separates (freeMap ℤ X c) N
    (changeCoefficients X (Int.castRingHom (ZMod (p ^ s))) c) (p ^ s) I hI
    (fun a ha => (changeCoefficients_int_zero_iff X (p ^ s) c a).mp ha)
    (basisResidueLift b.bM p s)
    (smithIdealLift_reduction b p s _ (changeCoefficients_int_zero_iff X (p ^ s) c))
    (smithIdealLift_flat b p s hsat _
      (fun a ha => (changeCoefficients_int_zero_iff X (p ^ s) c a).mp ha))
    (basisResidueLift_zero b.bM p s) (normalizedElement X c p s N g) heI
    (by change changeCoefficients X _ c (valueMap ℤ X c (normalizedElement X c p s N g)) = 1
        rw [normalizedElement_reduction, hgn, Units.val_one]) hg
  refine ⟨normalizedElement X c p s N g * r⁻¹, ?_, hgr⟩
  have hrq : QuotientGroup.mk' N r = 1 := (QuotientGroup.eq_one_iff _).mpr hr
  rw [map_mul, map_inv, normalizedElement_coset, hrq, inv_one, mul_one]

end

end Plotkin.Magnus
