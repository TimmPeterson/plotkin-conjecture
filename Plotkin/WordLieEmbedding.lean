import Plotkin.WordAlgebra
import Plotkin.LieRings.PBW.HigginsEmbedding
import Plotkin.LieRings.PBW.Reduction
import Plotkin.LieRings.PBW.Basis

/-! # The integral embedding of the free Lie ring in word polynomials -/

namespace Plotkin.WordAlgebra

noncomputable section

variable (R X : Type*) [CommRing R]

def expansion : FreeLieAlgebra R X →ₗ⁅R⁆ Algebra R X :=
  FreeLieAlgebra.lift R (generator R X)

@[simp]
theorem expansion_of (x : X) : expansion R X (FreeLieAlgebra.of R x) = generator R X x :=
  FreeLieAlgebra.lift_of_apply _ _

theorem expansion_eq : expansion R X =
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom.toLieHom.comp
      (LieRings.PBW.freeLieToFreeAlgebra R X) := by
  apply FreeLieAlgebra.hom_ext
  intro x
  simp [expansion, LieRings.PBW.freeLieToFreeAlgebra,
    FreeAlgebra.equivMonoidAlgebraFreeMonoid, generator]

theorem expansion_injective : Function.Injective (expansion ℤ X) := by
  rw [expansion_eq]
  exact FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective.comp
    ((LieRings.PBW.freeLie_canonicalMap_injective_iff_magnusWitt ℤ X).mp
      (LieRings.PBW.canonicalMap_injective_int (FreeLieAlgebra ℤ X)))

theorem expansion_injective_field (K : Type*) [Field K] : Function.Injective (expansion K X) := by
  rw [expansion_eq]
  exact FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective.comp
    ((LieRings.PBW.freeLie_canonicalMap_injective_iff_magnusWitt K X).mp
      (LieRings.PBW.canonicalMap_injective_of_moduleFree (FreeLieAlgebra K X)))

end

end Plotkin.WordAlgebra
