import Plotkin.SubgroupLayers
import Plotkin.GradedBasis

/-! # Independent homogeneous initial forms of subgroup generators -/

namespace Plotkin.Magnus.SubgroupLayers

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LowerCentralGraded
open scoped DirectSum

variable (X : Type*) [Finite X] (N : Subgroup (FreeGroup X))

abbrev AllIndex := Σ n : ℕ, Index X N n

def integralInitial (i : AllIndex X N) : FreeLieAlgebra ℤ X :=
  (freeLieEquiv X).symm
    (DirectSum.of (Layer (FreeGroup X)) i.1 ((basisData X N i.1).2 i.2))

theorem integralInitial_independent : LinearIndependent ℤ (integralInitial X N) := by
  have h : ∀ n, LinearIndependent ℤ
      (fun i : Index X N n => (((basisData X N n).2 i) : Layer (FreeGroup X) n)) :=
    fun n => (basisData X N n).2.linearIndependent.map_injOn
      (image X N n).subtype Subtype.val_injective.injOn
  exact (DFinsupp.linearIndependent_single _ h).map_injOn
    (freeLieEquiv X).symm.toLinearEquiv.toLinearMap (freeLieEquiv X).symm.injective.injOn

def rationalInitial (i : AllIndex X N) : FreeLieAlgebra ℚ X :=
  FreeLieScalars.integerMap ℚ X (integralInitial X N i)

theorem rationalInitial_independent : LinearIndependent ℚ (rationalInitial X N) :=
  FreeLieScalars.rational_independent X (integralInitial_independent X N)

theorem allIndex_pos (i : AllIndex X N) : 0 < i.1 := by
  obtain ⟨n, i⟩ := i
  cases n with
  | zero =>
    have h : (basisData X N 0).2 i = 0 := Subtype.ext (layer_zero _ _)
    exact False.elim ((basisData X N 0).2.ne_zero i h)
  | succ n => exact Nat.zero_lt_succ n

theorem integralInitial_homogeneous (i : AllIndex X N) :
    WordAlgebra.component ℤ X i.1 (WordAlgebra.expansion ℤ X (integralInitial X N i)) =
      WordAlgebra.expansion ℤ X (integralInitial X N i) := by
  apply expansion_component_of_pure X _ _
  change freeLieEquiv X ((freeLieEquiv X).symm _) = _
  exact (freeLieEquiv X).apply_symm_apply _

theorem rationalInitial_homogeneous (i : AllIndex X N) :
    WordAlgebra.component ℚ X i.1 (WordAlgebra.expansion ℚ X (rationalInitial X N i)) =
      WordAlgebra.expansion ℚ X (rationalInitial X N i) := by
  rw [rationalInitial, FreeLieScalars.expansion_integerMap,
    ← WordAlgebra.mapCoefficients_component, integralInitial_homogeneous]

theorem integralInitial_quotient (c : ℕ) (i : AllIndex X N) :
    TruncatedWordAlgebra.quotientMap ℤ X c
        (WordAlgebra.expansion ℤ X (integralInitial X N i)) =
      TruncatedWordAlgebra.component ℤ X c i.1
        (valueMap ℤ X c (generator X N i.1 i.2) - 1) := by
  have h := DFunLike.congr_fun (gradedMap_freeLieMap X c) (integralInitial X N i)
  change gradedMap ℤ X c (freeLieEquiv X (integralInitial X N i)) = _ at h
  rw [integralInitial, (freeLieEquiv X).apply_symm_apply] at h
  refine h.symm.trans ?_
  have he : (((basisData X N i.1).2 i.2) : Layer (FreeGroup X) i.1) =
      Additive.ofMul (layerMap (FreeGroup X) i.1 (liftedGenerator X N i.1 i.2).val) :=
    (imageMap_liftedGenerator X N i.1 i.2).symm
  rw [he]
  exact gradedMap_symbol ℤ X c i.1 (liftedGenerator X N i.1 i.2).val

theorem rationalInitial_quotient (c : ℕ) (i : AllIndex X N) :
    TruncatedWordAlgebra.quotientMap ℚ X c
        (WordAlgebra.expansion ℚ X (rationalInitial X N i)) =
      TruncatedWordAlgebra.component ℚ X c i.1
        (valueMap ℚ X c (generator X N i.1 i.2) - 1) := by
  have h := congrArg (TruncatedWordAlgebra.changeCoefficients X (Int.castRingHom ℚ) c)
    (integralInitial_quotient X N c i)
  simpa only [rationalInitial, FreeLieScalars.expansion_integerMap,
    TruncatedWordAlgebra.changeCoefficients_quotientMap,
    TruncatedWordAlgebra.changeCoefficients_component, map_sub, map_one,
    changeCoefficients_valueMap] using h

end

end Plotkin.Magnus.SubgroupLayers
