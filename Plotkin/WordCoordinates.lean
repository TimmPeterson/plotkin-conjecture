import Plotkin.MagnusLayers
import Plotkin.WeightedTruncation
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Coefficient coordinates in the truncated word algebra -/

namespace Plotkin.TruncatedWordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (R X : Type*) [CommRing R]

def wordCoordinate (c : ℕ) (u : FreeMonoid X) : Algebra R X c →ₗ[R] R :=
  (Finsupp.lapply u).comp (representative R X c)

theorem wordCoordinate_apply (c : ℕ) (u : FreeMonoid X) (a : Algebra R X c) :
    wordCoordinate R X c u a = representative R X c a u := rfl

theorem wordCoordinate_single [DecidableEq (FreeMonoid X)] (c : ℕ) (u v : FreeMonoid X) (r : R)
    (hv : v.toList.length ≤ c) :
    wordCoordinate R X c v (quotientMap R X c (MonoidAlgebra.single u r)) =
      if u = v then r else 0 := by
  classical
  rw [wordCoordinate_apply, representative_quotientMap, WordAlgebra.lowPart_apply, if_pos hv]
  exact MonoidAlgebra.single_apply

instance algebra_finite [Finite R] [Finite X] (c : ℕ) : Finite (Algebra R X c) :=
  Module.finite_of_finite R

end

end Plotkin.TruncatedWordAlgebra
