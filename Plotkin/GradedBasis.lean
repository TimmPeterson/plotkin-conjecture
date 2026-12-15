import Plotkin.FreeLieScalars
import Mathlib.LinearAlgebra.DirectSum.Basis

/-! # Positive homogeneous bases of the free Lie ring and algebra -/

namespace Plotkin.Magnus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LowerCentralGraded
open scoped DirectSum

variable (X : Type*) [Finite X]

abbrev BasisIndex := Σ n : ℕ, Fin (layerBasisData X n).1

def gradedBasis : Module.Basis (BasisIndex X) ℤ (Graded (FreeGroup X)) :=
  Module.Basis.mk
    (DFinsupp.linearIndependent_single (fun n => (layerBasisData X n).2)
      (fun n => (layerBasisData X n).2.linearIndependent)) (by
    rintro z -
    let S := Submodule.span ℤ (Set.range fun i : BasisIndex X =>
      DirectSum.of (Layer (FreeGroup X)) i.1 ((layerBasisData X i.1).2 i.2))
    change z ∈ S
    induction z using DirectSum.induction_on with
    | zero => exact S.zero_mem
    | of n z =>
      have hz : z ∈ Submodule.span ℤ (Set.range (layerBasisData X n).2) := by
        rw [(layerBasisData X n).2.span_eq]
        trivial
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span ⟨⟨n, i⟩, rfl⟩
      | zero => rw [map_zero]; exact S.zero_mem
      | add y z _ _ hy hz => rw [map_add]; exact S.add_mem hy hz
      | smul r y _ hy => rw [map_zsmul]; exact S.smul_mem r hy
    | add x y hx hy => exact S.add_mem hx hy)

@[simp]
theorem gradedBasis_apply (i : BasisIndex X) :
    gradedBasis X i = DirectSum.of (Layer (FreeGroup X)) i.1 ((layerBasisData X i.1).2 i.2) := by
  simp [gradedBasis]
  rfl

def integralBasis : Module.Basis (BasisIndex X) ℤ (FreeLieAlgebra ℤ X) :=
  (gradedBasis X).map (freeLieEquiv X).symm.toLinearEquiv

@[simp]
theorem freeLieMap_integralBasis (i : BasisIndex X) :
    freeLieMap X (integralBasis X i) =
      DirectSum.of (Layer (FreeGroup X)) i.1 ((layerBasisData X i.1).2 i.2) := by
  change freeLieEquiv X ((gradedBasis X).map (freeLieEquiv X).symm.toLinearEquiv i) = _
  simp

theorem basisIndex_pos (i : BasisIndex X) : 0 < i.1 := by
  obtain ⟨n, i⟩ := i
  cases n with
  | zero => exact False.elim ((layerBasisData X 0).2.ne_zero i (layer_zero _ _))
  | succ n => exact Nat.zero_lt_succ n

theorem expansion_component_of_pure {n : ℕ} (a : FreeLieAlgebra ℤ X)
    (y : Layer (FreeGroup X) n)
    (ha : freeLieMap X a = DirectSum.of (Layer (FreeGroup X)) n y) :
    WordAlgebra.component ℤ X n (WordAlgebra.expansion ℤ X a) = WordAlgebra.expansion ℤ X a := by
  apply TruncatedWordAlgebra.quotientMap_jointly_injective ℤ X
  intro c
  have hmap : TruncatedWordAlgebra.quotientMap ℤ X c (WordAlgebra.expansion ℤ X a) =
      gradedMap ℤ X c (freeLieMap X a) :=
    (DFunLike.congr_fun (gradedMap_freeLieMap X c) a).symm
  rw [← TruncatedWordAlgebra.component_quotientMap, hmap, ha]
  obtain ⟨g, hg⟩ := layerMap_surjective (FreeGroup X) n y.toMul
  have he : y = Additive.ofMul (layerMap (FreeGroup X) n g) := congrArg Additive.ofMul hg.symm
  rw [he]
  simp only [← symbol_apply (FreeGroup X) n g, gradedMap_symbol,
    TruncatedWordAlgebra.component_idempotent]

theorem integralBasis_homogeneous (i : BasisIndex X) :
    WordAlgebra.component ℤ X i.1 (WordAlgebra.expansion ℤ X (integralBasis X i)) =
      WordAlgebra.expansion ℤ X (integralBasis X i) :=
  expansion_component_of_pure X _ _ (freeLieMap_integralBasis X i)

def rationalBasis : Module.Basis (BasisIndex X) ℚ (FreeLieAlgebra ℚ X) :=
  FreeLieScalars.rationalBasis X (integralBasis X)

@[simp]
theorem rationalBasis_apply (i : BasisIndex X) :
    rationalBasis X i = FreeLieScalars.integerMap ℚ X (integralBasis X i) :=
  FreeLieScalars.rationalBasis_apply X _ i

theorem rationalBasis_homogeneous (i : BasisIndex X) :
    WordAlgebra.component ℚ X i.1 (WordAlgebra.expansion ℚ X (rationalBasis X i)) =
      WordAlgebra.expansion ℚ X (rationalBasis X i) := by
  rw [rationalBasis_apply, FreeLieScalars.expansion_integerMap,
    ← WordAlgebra.mapCoefficients_component, integralBasis_homogeneous]

end

end Plotkin.Magnus
