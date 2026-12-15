import Plotkin.RelationIdeal
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Spans of subgroup images and change of representations -/

namespace Plotkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R A B G : Type*} [CommRing R] [Ring A] [Algebra R A]
variable [Ring B] [Algebra R B] [Group G]

def subgroupSpan (R : Type*) [CommRing R] [Algebra R A] (ρ : G →* A) (N : Subgroup G) :
    Submodule R A := Submodule.span R (Set.range (ρ.comp N.subtype))

def subgroupAlgebra (ρ : G →* A) (N : Subgroup G) : Subalgebra R A :=
  Algebra.adjoin R (MonoidHom.mrange (ρ.comp N.subtype) : Set A)

theorem subgroupAlgebra_toSubmodule (ρ : G →* A) (N : Subgroup G) :
    (subgroupAlgebra (R := R) ρ N).toSubmodule = subgroupSpan R ρ N := by
  rw [subgroupAlgebra, Algebra.adjoin_eq_span, Submonoid.closure_eq]
  rfl

theorem mem_subgroupAlgebra (ρ : G →* A) (N : Subgroup G) {g : G} (hg : g ∈ N) :
    ρ g ∈ subgroupAlgebra (R := R) ρ N :=
  Algebra.subset_adjoin ⟨⟨g, hg⟩, rfl⟩

theorem mem_subgroupSpan (ρ : G →* A) (N : Subgroup G) {g : G} (hg : g ∈ N) :
    ρ g ∈ subgroupSpan R ρ N := Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩

theorem subgroupSpan_one_mem (ρ : G →* A) (N : Subgroup G) : 1 ∈ subgroupSpan R ρ N := by
  simpa only [map_one] using mem_subgroupSpan (R := R) ρ N N.one_mem

theorem subgroupSpan_mul_mem (ρ : G →* A) (N : Subgroup G) {a b : A}
    (ha : a ∈ subgroupSpan R ρ N) (hb : b ∈ subgroupSpan R ρ N) :
    a * b ∈ subgroupSpan R ρ N := by
  rw [← subgroupAlgebra_toSubmodule] at ha hb ⊢
  exact (subgroupAlgebra (R := R) ρ N).mul_mem ha hb

theorem subgroupSpan_map (φ : A →ₐ[R] B) (ρ : G →* A) (N : Subgroup G) :
    (subgroupSpan R ρ N).map φ.toLinearMap = subgroupSpan R (φ.toMonoidHom.comp ρ) N := by
  simp only [subgroupSpan, Submodule.map_span, ← Set.range_comp]
  rfl

theorem subgroupSpan_mem_of_map (φ : A →ₐ[R] B) (hφ : Function.Injective φ)
    (ρ : G →* A) (N : Subgroup G) {a : A}
    (ha : φ a ∈ subgroupSpan R (φ.toMonoidHom.comp ρ) N) : a ∈ subgroupSpan R ρ N := by
  rw [← subgroupSpan_map] at ha
  obtain ⟨b, hb, he⟩ := Submodule.mem_map.mp ha
  exact hφ he ▸ hb

theorem relationSpan_map_mem (φ : A →ₐ[R] B) (ρ : G →* A) (N : Subgroup G)
    {a : A} (ha : a ∈ relationSpan R ρ N) : φ a ∈ relationSpan R (φ.toMonoidHom.comp ρ) N := by
  have h : relationSpan R ρ N ≤
      (relationSpan R (φ.toMonoidHom.comp ρ) N).comap φ.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro a ⟨x, y, hxy, rfl⟩
    apply Submodule.subset_span
    exact ⟨x, y, hxy, map_sub φ _ _⟩
  exact h ha

end

end Plotkin
