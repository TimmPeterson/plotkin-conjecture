import Plotkin.MagnusLayers

/-! # Change of coefficients in the Magnus algebra -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Plotkin.WordAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] (X : Type*) (f : R →+* S)

theorem mapCoefficients_injective (hf : Function.Injective f) :
    Function.Injective (MonoidAlgebra.mapRingHom (FreeMonoid X) f) := by
  intro P Q h
  ext w
  apply hf
  exact congrArg (fun A : Algebra S X => A w) h

theorem mapCoefficients_mem_high {n : ℕ} {P : Algebra R X} (hP : P ∈ high R X n) :
    MonoidAlgebra.mapRingHom (FreeMonoid X) f P ∈ high S X n := by
  apply (mem_high_iff_coeff S X n _).mpr
  intro w hw
  rw [MonoidAlgebra.mapRingHom_apply, (mem_high_iff_coeff R X n P).mp hP w hw, map_zero]

theorem mapCoefficients_component (n : ℕ) (P : Algebra R X) :
    MonoidAlgebra.mapRingHom (FreeMonoid X) f (component R X n P) =
      component S X n (MonoidAlgebra.mapRingHom (FreeMonoid X) f P) := by
  ext w
  simp only [MonoidAlgebra.mapRingHom_apply, component_apply]
  split_ifs <;> simp

@[simp]
theorem mapCoefficients_generator (x : X) :
    MonoidAlgebra.mapRingHom (FreeMonoid X) f (generator R X x) = generator S X x := by
  simp [generator]

end Plotkin.WordAlgebra

namespace Plotkin.TruncatedWordAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] (X : Type*) (f : R →+* S)

def changeCoefficients (c : ℕ) : Algebra R X c →+* Algebra S X c :=
  Ideal.Quotient.lift _
    ((quotientMap S X c).toRingHom.comp (MonoidAlgebra.mapRingHom (FreeMonoid X) f)) (by
      intro P hP
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (WordAlgebra.mapCoefficients_mem_high X f hP))

@[simp]
theorem changeCoefficients_quotientMap (c : ℕ) (P : WordAlgebra.Algebra R X) :
    changeCoefficients X f c (quotientMap R X c P) =
      quotientMap S X c (MonoidAlgebra.mapRingHom (FreeMonoid X) f P) := rfl

theorem changeCoefficients_injective (hf : Function.Injective f) (c : ℕ) :
    Function.Injective (changeCoefficients X f c) := by
  intro a b h
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X c a
  obtain ⟨Q, rfl⟩ := quotientMap_surjective R X c b
  rw [changeCoefficients_quotientMap, changeCoefficients_quotientMap] at h
  have hz : quotientMap S X c (MonoidAlgebra.mapRingHom (FreeMonoid X) f (P - Q)) = 0 := by
    rw [map_sub, map_sub, h, sub_self]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (WordAlgebra.mem_high_iff_coeff R X (c + 1) (P - Q)).mpr
  intro w hw
  apply hf
  rw [map_zero]
  exact (WordAlgebra.mem_high_iff_coeff S X (c + 1) _).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hz) w hw

theorem changeCoefficients_component (c n : ℕ) (a : Algebra R X c) :
    changeCoefficients X f c (component R X c n a) =
      component S X c n (changeCoefficients X f c a) := by
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X c a
  simp only [component_quotientMap, changeCoefficients_quotientMap,
    WordAlgebra.mapCoefficients_component]

end Plotkin.TruncatedWordAlgebra

namespace Plotkin.Magnus

open TruncatedWordAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] (X : Type*) (f : R →+* S)

@[simp]
theorem changeCoefficients_valueMap (c : ℕ) (g : FreeGroup X) :
    changeCoefficients X f c (valueMap R X c g) = valueMap S X c g := by
  have he : (changeCoefficients X f c).toMonoidHom.comp (valueMap R X c) = valueMap S X c := by
    apply FreeGroup.ext_hom
    intro x
    change changeCoefficients X f c (valueMap R X c (FreeGroup.of x)) =
      valueMap S X c (FreeGroup.of x)
    simp only [valueMap_of, map_add, map_one, changeCoefficients_quotientMap,
      WordAlgebra.mapCoefficients_generator]
  exact DFunLike.congr_fun he g

theorem valueMap_eq_one_iff_of_charZero (K : Type*) [CommRing K] [CharZero K]
    (c : ℕ) (g : FreeGroup X) :
    valueMap K X c g = 1 ↔ g ∈ lowerCentralSeries (FreeGroup X) c := by
  rw [← valueMap_eq_one_iff X c g]
  have hf : Function.Injective (Int.castRingHom K) := Int.cast_injective
  rw [← (changeCoefficients_injective X (Int.castRingHom K) hf c).eq_iff]
  rw [changeCoefficients_valueMap, map_one]

end Plotkin.Magnus

end
