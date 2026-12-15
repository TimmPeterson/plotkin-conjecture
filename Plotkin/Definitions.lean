import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Maps

/-!
# Dimension subgroups and the two intersections

The definitions of the augmentation ideal and dimension subgroups are those of
`dim-tor/DimTor/Grp/Definitions.lean`. They are included here so that this project
depends only on Mathlib. Mathlib indexes the lower central series starting at zero:
`lowerCentralSeries G n` is the usual `γₙ₊₁(G)`.
-/

namespace Plotkin

noncomputable section

universe u v

variable (R : Type u) (G : Type v) [CommRing R] [Group G]

/-- The augmentation ideal of the group ring. -/
def augmentationIdeal : Ideal (MonoidAlgebra R G) :=
  RingHom.ker (MonoidAlgebra.lift R R G 1).toRingHom

instance augmentationIdeal_isTwoSided : (augmentationIdeal R G).IsTwoSided :=
  show (RingHom.ker _).IsTwoSided from inferInstance

/-- The kernel of the canonical map to the group ring modulo `Iⁿ`. -/
def dimensionSubgroup (n : ℕ) : Subgroup G :=
  ((Ideal.Quotient.mk (augmentationIdeal R G ^ n)).toMonoidHom.comp
    (MonoidAlgebra.of R G)).ker

instance dimensionSubgroup_normal (n : ℕ) : (dimensionSubgroup R G n).Normal :=
  show (MonoidHom.ker _).Normal from inferInstance

/-- The intersection of the integral dimension subgroups. -/
def dimensionOmega : Subgroup G := ⨅ n, dimensionSubgroup ℤ G n

/-- The intersection of Mathlib's lower central series. -/
def lowerCentralOmega : Subgroup G := ⨅ n, lowerCentralSeries G n

@[simp]
theorem mem_dimensionSubgroup {n : ℕ} {g : G} :
    g ∈ dimensionSubgroup R G n ↔
      MonoidAlgebra.of R G g - 1 ∈ augmentationIdeal R G ^ n :=
  Ideal.Quotient.mk_eq_one_iff_sub_mem _

theorem of_sub_one_mem_augmentationIdeal (g : G) :
    MonoidAlgebra.of R G g - 1 ∈ augmentationIdeal R G := by
  change MonoidAlgebra.lift R R G 1 (MonoidAlgebra.of R G g - 1) = 0
  simp

@[simp]
theorem dimensionSubgroup_zero : dimensionSubgroup R G 0 = ⊤ := by
  apply top_unique
  intro g _
  rw [mem_dimensionSubgroup, Submodule.pow_zero, Ideal.one_eq_top]
  trivial

@[simp]
theorem dimensionSubgroup_one : dimensionSubgroup R G 1 = ⊤ := by
  apply top_unique
  intro g _
  rw [mem_dimensionSubgroup, Submodule.pow_one]
  exact of_sub_one_mem_augmentationIdeal R G g

theorem dimensionSubgroup_antitone : Antitone (dimensionSubgroup R G) := by
  intro m n h g hg
  rw [mem_dimensionSubgroup] at hg ⊢
  exact (augmentationIdeal R G).pow_le_pow_right h hg

@[simp]
theorem mem_dimensionOmega {g : G} :
    g ∈ dimensionOmega G ↔ ∀ n, g ∈ dimensionSubgroup ℤ G n :=
  Subgroup.mem_iInf

@[simp]
theorem mem_lowerCentralOmega {g : G} :
    g ∈ lowerCentralOmega G ↔ ∀ n, g ∈ lowerCentralSeries G n :=
  Subgroup.mem_iInf

end

end Plotkin
