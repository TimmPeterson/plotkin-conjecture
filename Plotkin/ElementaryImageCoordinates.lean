import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.List.OfFn

/-! # Coordinates and lifted generators for an elementary abelian image -/

namespace Plotkin.ElementaryImageCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {G V : Type*} [Group G] [AddCommGroup V]
variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Finite V]
variable (ρ : G →* Multiplicative V)

def image : Submodule (ZMod p) V :=
  AddSubgroup.toZModSubmodule p ρ.toAdditive.range

abbrev Index := Fin (Module.finrank (ZMod p) (image p ρ))

def basis : Module.Basis (Index p ρ) (ZMod p) (image p ρ) := Module.finBasis _ _

def projection : V →ₗ[ZMod p] image p ρ := (image p ρ).subtype.leftInverse

theorem projection_coe (x : image p ρ) : projection p ρ x = x :=
  LinearMap.leftInverse_apply_of_inj (image p ρ).ker_subtype x

def coordinate (i : Index p ρ) : V →ₗ[ZMod p] ZMod p :=
  ((basis p ρ).coord i).comp (projection p ρ)

theorem coordinate_basis (i k : Index p ρ) :
    coordinate p ρ i (basis p ρ k) = if i = k then 1 else 0 := by
  classical
  simp [coordinate, projection_coe, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

theorem coordinate_eq_zero_of_mem {x : V} (hx : x ∈ image p ρ)
    (h : ∀ i, coordinate p ρ i x = 0) : x = 0 := by
  have he : projection p ρ x = 0 := by
    apply (basis p ρ).repr.injective
    ext i
    exact (h i).trans (by simp)
  have hp := projection_coe p ρ ⟨x, hx⟩
  have hz : (⟨x, hx⟩ : image p ρ) = 0 := hp.symm.trans he
  exact congrArg Subtype.val hz

def generator (i : Index p ρ) : G :=
  ((basis p ρ i).property.choose).toMul

theorem generator_image (i : Index p ρ) :
    (ρ (generator p ρ i)).toAdd = (basis p ρ i).val :=
  (basis p ρ i).property.choose_spec

theorem coordinate_generator (i k : Index p ρ) :
    coordinate p ρ i (ρ (generator p ρ k)).toAdd = if i = k then 1 else 0 := by
  rw [generator_image, coordinate_basis]

def correction (e : Index p ρ → ℤ) : G :=
  (List.ofFn fun i => generator p ρ i ^ e i).prod

theorem correction_image (e : Index p ρ → ℤ) :
    (ρ (correction p ρ e)).toAdd = ∑ i, e i • (basis p ρ i).val := by
  change Additive.ofMul (ρ (correction p ρ e)) = _
  simp only [correction, map_list_prod, List.map_ofFn, map_zpow, ofMul_list_prod,
    List.map_ofFn, ofMul_zpow, List.sum_ofFn, Function.comp_def]
  change (∑ i, e i • (ρ (generator p ρ i)).toAdd) = _
  simp only [generator_image]

theorem coordinate_correction (i : Index p ρ) (e : Index p ρ → ℤ) :
    coordinate p ρ i (ρ (correction p ρ e)).toAdd = (e i : ZMod p) := by
  classical
  rw [correction_image, map_sum]
  simp only [map_zsmul, coordinate_basis]
  simp

theorem coordinate_correction_eq (x : V) (e : Index p ρ → ℤ)
    (he : ∀ i, (e i : ZMod p) = -coordinate p ρ i x) :
    ∀ i, coordinate p ρ i (x + (ρ (correction p ρ e)).toAdd) = 0 := by
  intro i
  rw [map_add, coordinate_correction, he i, add_neg_cancel]

end

end Plotkin.ElementaryImageCoordinates
