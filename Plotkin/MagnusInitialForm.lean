import Plotkin.GradedBasis
import Plotkin.FilteredWordProducts

/-! # Injective integral initial-form maps into the rational word algebra -/

namespace Plotkin.Magnus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LowerCentralGraded
open scoped DirectSum

variable (X : Type*) [Finite X]

def layerLie (n : ℕ) : Layer (FreeGroup X) n →ₗ[ℤ] FreeLieAlgebra ℤ X :=
  (freeLieEquiv X).symm.toLinearEquiv.toLinearMap.comp
    (DirectSum.of (Layer (FreeGroup X)) n).toIntLinearMap

def rationalLayerLie (n : ℕ) : Layer (FreeGroup X) n →ₗ[ℤ] FreeLieAlgebra ℚ X :=
  (FreeLieScalars.integerMap ℚ X).toLinearMap.comp (layerLie X n)

def initialForm (n : ℕ) : Layer (FreeGroup X) n →ₗ[ℤ] WordAlgebra.Algebra ℚ X :=
  (FreeLieScalars.restrictInt (WordAlgebra.expansion ℚ X)).toLinearMap.comp
    (rationalLayerLie X n)

theorem initialForm_injective (n : ℕ) : Function.Injective (initialForm X n) :=
  (WordAlgebra.expansion_injective_field X ℚ).comp
    ((FreeLieScalars.integerMap_injective ℚ X).comp
      ((freeLieEquiv X).symm.injective.comp (DirectSum.of_injective (β := Layer (FreeGroup X)) n)))

theorem initialForm_homogeneous (n : ℕ) (y : Layer (FreeGroup X) n) :
    WordAlgebra.component ℚ X n (initialForm X n y) = initialForm X n y := by
  have h : WordAlgebra.component ℤ X n (WordAlgebra.expansion ℤ X (layerLie X n y)) =
      WordAlgebra.expansion ℤ X (layerLie X n y) := by
    apply expansion_component_of_pure X _ y
    change freeLieEquiv X ((freeLieEquiv X).symm _) = _
    exact (freeLieEquiv X).apply_symm_apply _
  change WordAlgebra.component ℚ X n
    (WordAlgebra.expansion ℚ X (FreeLieScalars.integerMap ℚ X (layerLie X n y))) =
      WordAlgebra.expansion ℚ X (FreeLieScalars.integerMap ℚ X (layerLie X n y))
  simp only [FreeLieScalars.expansion_integerMap, ← WordAlgebra.mapCoefficients_component, h]

theorem initialForm_quotient (c n : ℕ) (g : term (FreeGroup X) n) :
    TruncatedWordAlgebra.quotientMap ℚ X c
        (initialForm X n (Additive.ofMul (layerMap (FreeGroup X) n g))) =
      TruncatedWordAlgebra.component ℚ X c n (valueMap ℚ X c g - 1) := by
  let y := Additive.ofMul (layerMap (FreeGroup X) n g)
  have h := DFunLike.congr_fun (gradedMap_freeLieMap X c) (layerLie X n y)
  change gradedMap ℤ X c (freeLieEquiv X ((freeLieEquiv X).symm
    (DirectSum.of (Layer (FreeGroup X)) n y))) = _ at h
  rw [(freeLieEquiv X).apply_symm_apply] at h
  change gradedMap ℤ X c (symbol (FreeGroup X) n (Additive.ofMul g)) = _ at h
  rw [gradedMap_symbol] at h
  have he := congrArg (TruncatedWordAlgebra.changeCoefficients X (Int.castRingHom ℚ) c) h.symm
  change TruncatedWordAlgebra.changeCoefficients X (Int.castRingHom ℚ) c
      (TruncatedWordAlgebra.quotientMap ℤ X c (WordAlgebra.expansion ℤ X (layerLie X n y))) = _ at he
  simpa only [TruncatedWordAlgebra.changeCoefficients_quotientMap,
    TruncatedWordAlgebra.changeCoefficients_component, map_sub, map_one,
    changeCoefficients_valueMap, ← FreeLieScalars.expansion_integerMap] using he

theorem projection_sub_one (c n : ℕ) (hn : n ≤ c) (g : term (FreeGroup X) n) :
    TruncatedWordAlgebra.projection ℚ X c n (valueMap ℚ X c g - 1) =
      initialForm X n (Additive.ofMul (layerMap (FreeGroup X) n g)) := by
  have h := congrArg (TruncatedWordAlgebra.representative ℚ X c) (initialForm_quotient X c n g)
  rw [TruncatedWordAlgebra.representative_quotientMap,
    TruncatedWordAlgebra.representative_component,
    WordAlgebra.lowPart_eq_self_of_homogeneous ℚ X (initialForm_homogeneous X n _) hn] at h
  exact h.symm

end

end Plotkin.Magnus
