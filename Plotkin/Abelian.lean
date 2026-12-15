import Plotkin.Reduction
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.GroupTheory.Abelianization.Defs

/-! # The initial case: `D₂(G) = γ₂(G)` -/

namespace Plotkin

noncomputable section

section CommGroup

variable (G : Type*) [CommGroup G]

local instance : Module ℤᵐᵒᵖ (Additive G) :=
  Module.compHom (Additive G) (RingEquiv.toOpposite ℤ).symm.toRingHom

local instance : IsCentralScalar ℤ (Additive G) := ⟨fun _ _ => rfl⟩

/-- An abelian group embeds in the units of a square-zero extension of `ℤ`. -/
private def squareZeroRepresentation : G →* TrivSqZeroExt ℤ (Additive G) where
  toFun g := ⟨1, Additive.ofMul g⟩
  map_one' := by ext <;> rfl
  map_mul' g h := by ext <;> simp [mul_comm]

theorem dimensionSubgroup_two_eq_bot_of_commGroup : dimensionSubgroup ℤ G 2 = ⊥ := by
  let f := MonoidAlgebra.lift ℤ (TrivSqZeroExt ℤ (Additive G)) G
    (squareZeroRepresentation G)
  have he : (TrivSqZeroExt.fstHom ℤ ℤ (Additive G)).comp f =
      MonoidAlgebra.lift ℤ ℤ G 1 := by
    ext g
    simp [f, squareZeroRepresentation]
  have hf : augmentationIdeal ℤ G ≤
      (TrivSqZeroExt.kerIdeal ℤ (Additive G)).comap f.toRingHom := by
    intro x hx
    change (TrivSqZeroExt.fstHom ℤ ℤ (Additive G)) (f x) = 0
    change MonoidAlgebra.lift ℤ ℤ G 1 x = 0 at hx
    exact (DFunLike.congr_fun he x).trans hx
  apply le_antisymm _ bot_le
  intro g hg
  rw [mem_dimensionSubgroup] at hg
  have hm := ideal_pow_le_comap f.toRingHom _ _ hf 2 hg
  change f (MonoidAlgebra.of ℤ G g - 1) ∈
    TrivSqZeroExt.kerIdeal ℤ (Additive G) ^ 2 at hm
  rw [TrivSqZeroExt.kerIdeal_sq, Submodule.mem_bot] at hm
  have hs := congrArg TrivSqZeroExt.snd hm
  simpa [f, MonoidAlgebra.lift_of, squareZeroRepresentation] using hs

end CommGroup

variable {G : Type*} [Group G]

theorem dimensionSubgroup_two_eq_commutator : dimensionSubgroup ℤ G 2 = commutator G := by
  apply le_antisymm _ (lowerCentralSeries_le_dimensionSubgroup 1)
  intro g hg
  have hm := map_mem_dimensionSubgroup (Abelianization.of (G := G)) hg
  rw [dimensionSubgroup_two_eq_bot_of_commGroup, Subgroup.mem_bot] at hm
  have hk : g ∈ (Abelianization.of (G := G)).ker := hm
  simpa using hk

theorem dimensionOmega_le_commutator : dimensionOmega G ≤ commutator G := by
  rw [← dimensionSubgroup_two_eq_commutator]
  exact iInf_le _ 2

end

end Plotkin
