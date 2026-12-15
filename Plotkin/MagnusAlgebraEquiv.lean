import Plotkin.MagnusScalars
import Plotkin.WordEvaluation
import Plotkin.TruncatedGroupAlgebra

/-! # The Magnus algebra is the truncated group algebra of the free group -/

namespace Plotkin.Magnus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra

variable (R X : Type*) [CommRing R]

def groupAlgebraMap (c : ℕ) : MonoidAlgebra R (FreeGroup X) →ₐ[R] Algebra R X c :=
  MonoidAlgebra.lift R (Algebra R X c) (FreeGroup X) (valueMap R X c)

@[simp]
theorem groupAlgebraMap_of (c : ℕ) (g : FreeGroup X) :
    groupAlgebraMap R X c (MonoidAlgebra.of R (FreeGroup X) g) = valueMap R X c g :=
  MonoidAlgebra.lift_of _ _

theorem groupAlgebraMap_augmentation (c : ℕ) : augmentationIdeal R (FreeGroup X) ≤
    (degreeIdeal R X c 1).comap (groupAlgebraMap R X c).toRingHom := by
  intro z hz
  apply augmentationIdeal_mem_of_generators
    (((degreeIdeal R X c 1).restrictScalars R).comap (groupAlgebraMap R X c).toLinearMap) _ hz
  intro g
  change groupAlgebraMap R X c (MonoidAlgebra.of R (FreeGroup X) g - 1) ∈ degreeIdeal R X c 1
  rw [map_sub, groupAlgebraMap_of, map_one]
  exact valueMap_sub_one_mem R X c g

def fromGroupAlgebra (c : ℕ) : TruncatedGroupAlgebra.Algebra R (FreeGroup X) c →ₐ[R] Algebra R X c :=
  Ideal.Quotient.liftₐ _ (groupAlgebraMap R X c) (by
    intro z hz
    have h := ideal_pow_le_comap (groupAlgebraMap R X c).toRingHom
      (augmentationIdeal R (FreeGroup X)) (degreeIdeal R X c 1)
      (groupAlgebraMap_augmentation R X c) (c + 1) hz
    change groupAlgebraMap R X c z ∈ degreeIdeal R X c 1 ^ (c + 1) at h
    rwa [degreeIdeal_pow_eq_bot, Submodule.mem_bot] at h)

@[simp]
theorem fromGroupAlgebra_groupMap (c : ℕ) (g : FreeGroup X) :
    fromGroupAlgebra R X c (TruncatedGroupAlgebra.groupMap R (FreeGroup X) c g) = valueMap R X c g :=
  groupAlgebraMap_of R X c g

def toGroupAlgebra (c : ℕ) : Algebra R X c →ₐ[R] TruncatedGroupAlgebra.Algebra R (FreeGroup X) c :=
  Ideal.Quotient.liftₐ _
    (WordAlgebra.evaluate fun x : X => TruncatedGroupAlgebra.groupMap R (FreeGroup X) c (FreeGroup.of x) - 1)
    (by
      intro P hP
      have h := WordAlgebra.evaluate_mem_pow (TruncatedGroupAlgebra.positiveIdeal R (FreeGroup X) c)
        (fun x : X => TruncatedGroupAlgebra.groupMap R (FreeGroup X) c (FreeGroup.of x) - 1)
        (fun x => TruncatedGroupAlgebra.groupMap_sub_one_mem R (FreeGroup X) c (FreeGroup.of x)) hP
      rwa [TruncatedGroupAlgebra.positiveIdeal_pow_eq_bot, Submodule.mem_bot] at h)

@[simp]
theorem toGroupAlgebra_generator (c : ℕ) (x : X) :
    toGroupAlgebra R X c (quotientMap R X c (WordAlgebra.generator R X x)) =
      TruncatedGroupAlgebra.groupMap R (FreeGroup X) c (FreeGroup.of x) - 1 :=
  WordAlgebra.evaluate_generator _ _

@[simp]
theorem toGroupAlgebra_valueMap (c : ℕ) (g : FreeGroup X) :
    toGroupAlgebra R X c (valueMap R X c g) = TruncatedGroupAlgebra.groupMap R (FreeGroup X) c g := by
  have he : (toGroupAlgebra R X c).toMonoidHom.comp (valueMap R X c) =
      TruncatedGroupAlgebra.groupMap R (FreeGroup X) c := by
    apply FreeGroup.ext_hom
    intro x
    change toGroupAlgebra R X c (valueMap R X c (FreeGroup.of x)) = _
    rw [valueMap_of, map_add, map_one, toGroupAlgebra_generator]
    abel
  exact DFunLike.congr_fun he g

theorem fromGroupAlgebra_comp_toGroupAlgebra (c : ℕ) :
    (fromGroupAlgebra R X c).comp (toGroupAlgebra R X c) = AlgHom.id R (Algebra R X c) := by
  apply Ideal.Quotient.algHom_ext
  apply WordAlgebra.hom_ext
  intro x
  change fromGroupAlgebra R X c
      (toGroupAlgebra R X c (quotientMap R X c (WordAlgebra.generator R X x))) =
    quotientMap R X c (WordAlgebra.generator R X x)
  rw [toGroupAlgebra_generator, map_sub, fromGroupAlgebra_groupMap, map_one, valueMap_of]
  abel

theorem toGroupAlgebra_comp_fromGroupAlgebra (c : ℕ) :
    (toGroupAlgebra R X c).comp (fromGroupAlgebra R X c) =
      AlgHom.id R (TruncatedGroupAlgebra.Algebra R (FreeGroup X) c) := by
  apply Ideal.Quotient.algHom_ext
  apply MonoidAlgebra.algHom_ext
  intro g
  change toGroupAlgebra R X c
      (fromGroupAlgebra R X c (TruncatedGroupAlgebra.groupMap R (FreeGroup X) c g)) = _
  rw [fromGroupAlgebra_groupMap, toGroupAlgebra_valueMap]
  rfl

def groupAlgebraEquiv (c : ℕ) :
    TruncatedGroupAlgebra.Algebra R (FreeGroup X) c ≃ₐ[R] Algebra R X c :=
  AlgEquiv.ofAlgHom (fromGroupAlgebra R X c) (toGroupAlgebra R X c)
    (fromGroupAlgebra_comp_toGroupAlgebra R X c) (toGroupAlgebra_comp_fromGroupAlgebra R X c)

@[simp]
theorem groupAlgebraEquiv_groupMap (c : ℕ) (g : FreeGroup X) :
    groupAlgebraEquiv R X c (TruncatedGroupAlgebra.groupMap R (FreeGroup X) c g) = valueMap R X c g :=
  fromGroupAlgebra_groupMap R X c g

@[simp]
theorem groupAlgebraEquiv_symm_valueMap (c : ℕ) (g : FreeGroup X) :
    (groupAlgebraEquiv R X c).symm (valueMap R X c g) =
      TruncatedGroupAlgebra.groupMap R (FreeGroup X) c g := toGroupAlgebra_valueMap R X c g

theorem span_valueMap_eq_top (c : ℕ) : Submodule.span R (Set.range (valueMap R X c)) = ⊤ := by
  let e := groupAlgebraEquiv R X c
  let S := Submodule.span R (Set.range (valueMap R X c))
  have h : Submodule.span R (Set.range (TruncatedGroupAlgebra.groupMap R (FreeGroup X) c)) ≤
      S.comap e.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change e (TruncatedGroupAlgebra.groupMap R (FreeGroup X) c g) ∈ S
    exact Submodule.subset_span ⟨g, (groupAlgebraEquiv_groupMap R X c g).symm⟩
  rw [TruncatedGroupAlgebra.span_groupMap_eq_top] at h
  apply top_unique
  rintro a -
  have ha := h (Submodule.mem_top (x := e.symm a))
  change e (e.symm a) ∈ S at ha
  simpa only [e.apply_symm_apply] using ha

theorem valueMap_sub_one_pow (c : ℕ) (g : FreeGroup X) :
    (valueMap R X c g - 1) ^ (c + 1) = 0 := by
  have h := Ideal.pow_mem_pow (valueMap_sub_one_mem R X c g) (c + 1)
  rwa [degreeIdeal_pow_eq_bot, Submodule.mem_bot] at h

def logarithm (c : ℕ) : Algebra ℚ X c →ₗ[ℚ] Algebra ℚ X c :=
  (groupAlgebraEquiv ℚ X c).toLinearMap.comp
    ((TruncatedGroupAlgebra.logarithm (FreeGroup X) c).comp (groupAlgebraEquiv ℚ X c).symm.toLinearMap)

@[simp]
theorem logarithm_valueMap (c : ℕ) (g : FreeGroup X) :
    logarithm X c (valueMap ℚ X c g) = truncatedLog c (valueMap ℚ X c g - 1) := by
  change groupAlgebraEquiv ℚ X c
      (TruncatedGroupAlgebra.logarithm (FreeGroup X) c
        ((groupAlgebraEquiv ℚ X c).symm (valueMap ℚ X c g))) = _
  rw [groupAlgebraEquiv_symm_valueMap, TruncatedGroupAlgebra.logarithm_groupMap]
  change (groupAlgebraEquiv ℚ X c).toAlgHom (truncatedLog c _) = _
  rw [map_truncatedLog, map_sub, map_one]
  exact congrArg (fun z => truncatedLog c (z - 1)) (groupAlgebraEquiv_groupMap ℚ X c g)

end

end Plotkin.Magnus
