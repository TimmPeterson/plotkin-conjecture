import Plotkin.WordEvaluation
import Plotkin.TruncatedWordAlgebra
import Mathlib.Algebra.CharP.Algebra

/-! # Constants and characteristic in a truncated word algebra -/

namespace Plotkin.TruncatedWordAlgebra

noncomputable section

variable (R X : Type*) [CommRing R]

def constantTerm (c : ℕ) : Algebra R X c →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (WordAlgebra.evaluate (R := R) (fun _ : X => (0 : R))) (by
    intro P hP
    have h := WordAlgebra.evaluate_mem_pow (⊥ : Ideal R) (fun _ : X => (0 : R))
      (fun _ => Submodule.zero_mem _) hP
    simpa using h)

theorem algebraMap_injective (c : ℕ) : Function.Injective (algebraMap R (Algebra R X c)) := by
  intro a b h
  have he := congrArg (constantTerm R X c) h
  simpa using he

instance nontrivial [Nontrivial R] (c : ℕ) : Nontrivial (Algebra R X c) :=
  Function.Injective.nontrivial (algebraMap_injective R X c)

instance charP (p c : ℕ) [CharP R p] : CharP (Algebra R X c) p :=
  charP_of_injective_algebraMap (algebraMap_injective R X c) p

end

end Plotkin.TruncatedWordAlgebra
