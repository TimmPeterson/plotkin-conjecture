import Plotkin.MagnusScalars
import Mathlib.Data.ZMod.Basic

/-! # Exactness of coefficient reduction in the truncated word algebra -/

namespace Plotkin.TruncatedWordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R S : Type*} [CommRing R] [CommRing S] (X : Type*) (f : R →+* S)

theorem changeCoefficients_surjective (hf : Function.Surjective f) (c : ℕ) :
    Function.Surjective (changeCoefficients X f c) := by
  intro a
  obtain ⟨P, rfl⟩ := quotientMap_surjective S X c a
  obtain ⟨Q, hQ⟩ := Finsupp.mapRange_surjective f (map_zero f) hf P
  exact ⟨quotientMap R X c Q, congrArg (quotientMap S X c) hQ⟩

theorem changeCoefficients_representative (c : ℕ) (a : Algebra R X c) :
    MonoidAlgebra.mapRingHom (FreeMonoid X) f (representative R X c a) =
      representative S X c (changeCoefficients X f c a) := by
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X c a
  rw [changeCoefficients_quotientMap, representative_quotientMap, representative_quotientMap]
  ext u
  simp only [MonoidAlgebra.mapRingHom_apply, WordAlgebra.lowPart_apply]
  split_ifs <;> simp

theorem changeCoefficients_int_zero_iff (m c : ℕ) (a : Algebra ℤ X c) :
    changeCoefficients X (Int.castRingHom (ZMod m)) c a = 0 ↔
      ∃ b : Algebra ℤ X c, m • b = a := by
  constructor
  · intro ha
    have hP : ∀ u : FreeMonoid X, (m : ℤ) ∣ representative ℤ X c a u := by
      intro u
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      have he := congrArg (fun P : WordAlgebra.Algebra (ZMod m) X => P u)
        (changeCoefficients_representative X (Int.castRingHom (ZMod m)) c a)
      simpa only [ha, map_zero, Finsupp.zero_apply, MonoidAlgebra.mapRingHom_apply,
        Int.coe_castRingHom] using he
    let Q := (representative ℤ X c a).mapRange (fun z => z / (m : ℤ)) (by simp)
    have he : m • Q = representative ℤ X c a := by
      ext u
      change (m : ℤ) * (representative ℤ X c a u / (m : ℤ)) = representative ℤ X c a u
      exact Int.mul_ediv_cancel' (hP u)
    refine ⟨quotientMap ℤ X c Q, ?_⟩
    rw [← map_nsmul, he, quotientMap_representative]
  · rintro ⟨b, rfl⟩
    rw [map_nsmul]
    simpa only [Nat.cast_smul_eq_nsmul, zero_smul] using
      congrArg (fun r : ZMod m => r • changeCoefficients X (Int.castRingHom (ZMod m)) c b)
        (ZMod.natCast_self m)

end

end Plotkin.TruncatedWordAlgebra
