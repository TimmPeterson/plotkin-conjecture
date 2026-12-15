import Plotkin.MagnusScalars
import Mathlib.RingTheory.Localization.Module

/-! # Integral generators and rational scalars in the free Lie algebra -/

namespace Plotkin.FreeLieScalars

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R]
variable {L M : Type*} [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]

def restrictInt (f : L →ₗ⁅R⁆ M) : L →ₗ⁅ℤ⁆ M where
  toLinearMap := f.toLinearMap.toAddMonoidHom.toIntLinearMap
  map_lie' := by intro x y; exact f.map_lie x y

variable (K X : Type*) [CommRing K]

def integerMap : FreeLieAlgebra ℤ X →ₗ⁅ℤ⁆ FreeLieAlgebra K X :=
  FreeLieAlgebra.lift ℤ (FreeLieAlgebra.of K)

@[simp]
theorem integerMap_of (x : X) :
    integerMap K X (FreeLieAlgebra.of ℤ x) = FreeLieAlgebra.of K x :=
  FreeLieAlgebra.lift_of_apply _ _

theorem expansion_integerMap (x : FreeLieAlgebra ℤ X) :
    WordAlgebra.expansion K X (integerMap K X x) =
      MonoidAlgebra.mapRingHom (FreeMonoid X) (Int.castRingHom K) (WordAlgebra.expansion ℤ X x) := by
  have he : (restrictInt (WordAlgebra.expansion K X)).comp (integerMap K X) =
      (MonoidAlgebra.mapRingHom (FreeMonoid X) (Int.castRingHom K)).toIntAlgHom.toLieHom.comp
        (WordAlgebra.expansion ℤ X) := by
    apply FreeLieAlgebra.hom_ext
    intro a
    change WordAlgebra.expansion K X (integerMap K X (FreeLieAlgebra.of ℤ a)) = _
    simp only [integerMap_of, WordAlgebra.expansion_of, LieHom.comp_apply,
      AlgHom.toLieHom_apply, RingHom.toIntAlgHom_apply, WordAlgebra.mapCoefficients_generator]
  exact DFunLike.congr_fun he x

theorem integerMap_injective [CharZero K] : Function.Injective (integerMap K X) := by
  intro x y h
  apply WordAlgebra.expansion_injective X
  apply WordAlgebra.mapCoefficients_injective X (Int.castRingHom K) Int.cast_injective
  rw [← expansion_integerMap, ← expansion_integerMap, h]

theorem eq_top_of_contains_of (S : LieSubalgebra K (FreeLieAlgebra K X))
    (hS : ∀ x, FreeLieAlgebra.of K x ∈ S) : S = ⊤ := by
  let f : FreeLieAlgebra K X →ₗ⁅K⁆ S := FreeLieAlgebra.lift K fun x => ⟨FreeLieAlgebra.of K x, hS x⟩
  have he : S.incl.comp f = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro x
    simp [f]
  apply top_unique
  rintro x -
  have hm : S.incl (f x) ∈ S := (f x).property
  change (S.incl.comp f) x ∈ S at hm
  simpa only [he, LieHom.id_apply] using hm

theorem span_integerMap : Submodule.span K (Set.range (integerMap K X)) = ⊤ := by
  let S := Submodule.span K (Set.range (integerMap K X))
  have hlie {x y : FreeLieAlgebra K X} (hx : x ∈ S) (hy : y ∈ S) : ⁅x, y⁆ ∈ S := by
    induction hx using Submodule.span_induction generalizing y with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, rfl⟩ := hy
        rw [← (integerMap K X).map_lie a b]
        exact Submodule.subset_span ⟨⁅a, b⁆, rfl⟩
      | zero => rw [lie_zero]; exact S.zero_mem
      | add y z _ _ hy hz => rw [lie_add]; exact S.add_mem hy hz
      | smul r y _ hy => rw [lie_smul]; exact S.smul_mem r hy
    | zero => rw [zero_lie]; exact S.zero_mem
    | add x z _ _ hx hz => rw [add_lie]; exact S.add_mem (hx hy) (hz hy)
    | smul r x _ hx => rw [smul_lie]; exact S.smul_mem r (hx hy)
  let T : LieSubalgebra K (FreeLieAlgebra K X) := { S with lie_mem' := hlie }
  have ht : T = ⊤ := eq_top_of_contains_of K X T fun x =>
    Submodule.subset_span ⟨FreeLieAlgebra.of ℤ x, integerMap_of K X x⟩
  exact congrArg LieSubalgebra.toSubmodule ht

theorem rational_independent {ι : Type*} {v : ι → FreeLieAlgebra ℤ X}
    (hv : LinearIndependent ℤ v) : LinearIndependent ℚ (integerMap ℚ X ∘ v) := by
  have hi := hv.map_injOn (integerMap ℚ X).toLinearMap
    (integerMap_injective ℚ X).injOn
  exact hi.localization ℚ (nonZeroDivisors ℤ)

def rationalBasis {ι : Type*} (b : Module.Basis ι ℤ (FreeLieAlgebra ℤ X)) :
    Module.Basis ι ℚ (FreeLieAlgebra ℚ X) :=
  Module.Basis.mk (rational_independent X b.linearIndependent) (by
    rw [← span_integerMap ℚ X]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact (Submodule.span ℚ (Set.range (integerMap ℚ X ∘ b))).toAddSubgroup.zsmul_mem
      (Submodule.subset_span ⟨i, rfl⟩) _)

@[simp]
theorem rationalBasis_apply {ι : Type*} (b : Module.Basis ι ℤ (FreeLieAlgebra ℤ X)) (i : ι) :
    rationalBasis X b i = integerMap ℚ X (b i) := by
  simp [rationalBasis]

end

end Plotkin.FreeLieScalars
