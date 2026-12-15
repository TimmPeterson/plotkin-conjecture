import Plotkin.Magnus
import Mathlib.Data.Finite.Vector
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Finite free integral modules in the Magnus representation -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Plotkin.TruncatedWordAlgebra

instance shortWords_finite (X : Type*) [Finite X] (c : ℕ) :
    Finite {w : FreeMonoid X // w.toList.length ≤ c} := by
  let f : (Σ n : Fin (c + 1), List.Vector X n) →
      {w : FreeMonoid X // w.toList.length ≤ c} := fun a =>
    ⟨FreeMonoid.ofList a.2.toList, by
      simpa only [FreeMonoid.toList_ofList, List.Vector.toList_length] using
        Nat.le_of_lt_succ a.1.isLt⟩
  apply Finite.of_surjective f
  intro w
  refine ⟨⟨⟨w.val.toList.length, Nat.lt_succ_of_le w.property⟩, ⟨w.val.toList, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  exact FreeMonoid.ofList_toList w.val

variable (R X : Type*) [CommRing R]

def shortPart (c : ℕ) : Submodule R (WordAlgebra.Algebra R X) :=
  Finsupp.supported R R {w | w.toList.length ≤ c}

instance shortPart_finite [Finite X] (c : ℕ) : Module.Finite R (shortPart R X c) := by
  rw [Module.Finite.iff_fg, shortPart, Finsupp.supported_eq_span_single]
  have hs := @Set.toFinite (FreeMonoid X) {w | w.toList.length ≤ c} (shortWords_finite X c)
  exact Submodule.fg_span (hs.image _)

theorem representative_mem_shortPart (c : ℕ) (a : Algebra R X c) :
    representative R X c a ∈ shortPart R X c := by
  classical
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X c a
  rw [representative_quotientMap]
  apply (Finsupp.mem_supported R _).mpr
  intro w hw
  by_contra hn
  change ¬w.toList.length ≤ c at hn
  exact (Finsupp.mem_support_iff.mp hw) (by simp [WordAlgebra.lowPart_apply, hn])

theorem representative_injective (c : ℕ) : Function.Injective (representative R X c) := by
  intro a b h
  have he := congrArg (quotientMap R X c) h
  simpa only [quotientMap_representative] using he

instance algebra_moduleFinite [Finite X] (c : ℕ) : Module.Finite R (Algebra R X c) := by
  apply Module.Finite.of_surjective ((quotientMap R X c).toLinearMap.domRestrict (shortPart R X c))
  intro a
  exact ⟨⟨representative R X c a, representative_mem_shortPart R X c a⟩,
    quotientMap_representative R X c a⟩

instance algebra_isTorsionFree (c : ℕ) : Module.IsTorsionFree R (Algebra R X c) :=
  Function.Injective.moduleIsTorsionFree (representative R X c) (representative_injective R X c)
    (fun r a => map_smul _ r a)

end Plotkin.TruncatedWordAlgebra

namespace Plotkin.Magnus

open TruncatedWordAlgebra LowerCentralGraded

variable (X : Type*)

def layerEmbedding (n : ℕ) : Layer (FreeGroup X) n →ₗ[ℤ] Algebra ℤ X n :=
  (leadingLayer (valueMap ℤ X n) (valueMap_sub_one_mem ℤ X n) n).toIntLinearMap

theorem layerEmbedding_injective (n : ℕ) : Function.Injective (layerEmbedding X n) := by
  intro x y h
  have hz : layerEmbedding X n (x - y) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨g, hg⟩ := layerMap_surjective (FreeGroup X) n (x - y).toMul
  have he : Additive.ofMul (layerMap (FreeGroup X) n g) = x - y := congrArg Additive.ofMul hg
  rw [← he] at hz
  change component ℤ X n n (valueMap ℤ X n g - 1) = 0 at hz
  rw [component_eq_self_top ℤ X
    (representation_mem_term (valueMap ℤ X n) (valueMap_sub_one_mem ℤ X n) n g.property)] at hz
  have hm := (valueMap_eq_one_iff X n g).mp (sub_eq_zero.mp hz)
  have hl := (layerMap_eq_one_iff (FreeGroup X) n g).mpr hm
  exact sub_eq_zero.mp (he.symm.trans (congrArg Additive.ofMul hl))

instance layer_moduleFinite [Finite X] (n : ℕ) : Module.Finite ℤ (Layer (FreeGroup X) n) :=
  Module.Finite.of_injective (layerEmbedding X n) (layerEmbedding_injective X n)

instance layer_isTorsionFree (n : ℕ) : Module.IsTorsionFree ℤ (Layer (FreeGroup X) n) :=
  Function.Injective.moduleIsTorsionFree (layerEmbedding X n) (layerEmbedding_injective X n)
    (fun r a => map_smul _ r a)

def layerBasisData [Finite X] (n : ℕ) :
    Σ k : ℕ, Module.Basis (Fin k) ℤ (Layer (FreeGroup X) n) :=
  Module.basisOfFiniteTypeTorsionFree'

end Plotkin.Magnus

end
