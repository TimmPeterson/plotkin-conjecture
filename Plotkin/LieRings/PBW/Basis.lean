import Plotkin.LieRings.PBW.FreeModule
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # The ordered PBW basis and the canonical embedding -/

namespace Plotkin.LieRings.PBW

noncomputable section

variable {R : Type*} [CommRing R]
variable (L : Type*) [LieRing L] [LieAlgebra R L]
variable (ι : Type*) [LinearOrder ι] (b : Module.Basis ι R L)

def orderedBasis : Module.Basis (ι →₀ ℕ) R (UEA R L) :=
  (MvPolynomial.basisMonomials ι R).map
    (LinearEquiv.ofBijective (orderedPBWMap R L ι b) (freeModulePBW L ι b))

@[simp]
theorem orderedBasis_apply (e : ι →₀ ℕ) : orderedBasis L ι b e = orderedMonomial R L ι b e := by
  simp [orderedBasis]

theorem canonicalMap_injective_of_moduleFree [Module.Free R L] :
    Function.Injective (UniversalEnvelopingAlgebra.ι R : L → UEA R L) := by
  classical
  letI : LinearOrder (Module.Free.ChooseBasisIndex R L) := linearOrderOfSTO WellOrderingRel
  exact canonicalMap_injective_of_freeModulePBW R L _ (Module.Free.chooseBasis R L)
    (freeModulePBW L _ (Module.Free.chooseBasis R L))

end

end Plotkin.LieRings.PBW
