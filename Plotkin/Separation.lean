import Plotkin.Definitions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Separation by polynomial functions

An additive map on `ℤ[G]` killing `Iⁿ` gives a function on `G` of degree less
than `n`. This file isolates the exact conclusion needed from the construction
in the paper, without including that conclusion as an assumption of the final
theorem.
-/

namespace Plotkin

noncomputable section

variable {G A : Type*} [Group G] [AddCommGroup A]

theorem map_sub_one_eq_zero_of_mem_dimensionSubgroup
    (f : MonoidAlgebra ℤ G →+ A) {n : ℕ}
    (hf : ∀ x ∈ augmentationIdeal ℤ G ^ n, f x = 0)
    {g : G} (hg : g ∈ dimensionSubgroup ℤ G n) :
    f (MonoidAlgebra.of ℤ G g) = f 1 := by
  have hz := hf _ ((mem_dimensionSubgroup ℤ G).mp hg)
  rwa [map_sub, sub_eq_zero] at hz

theorem dimensionSubgroup_eq_bot_of_separating_addHom
    (f : MonoidAlgebra ℤ G →+ A) {n : ℕ}
    (hf : ∀ x ∈ augmentationIdeal ℤ G ^ n, f x = 0)
    (hsep : ∀ g, f (MonoidAlgebra.of ℤ G g) = f 1 → g = 1) :
    dimensionSubgroup ℤ G n = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  exact hsep g (map_sub_one_eq_zero_of_mem_dimensionSubgroup f hf hg)

/-- This is the identity-separation criterion for the polynomial function `v`
in the paper. Its additive extension is the existing `Finsupp.linearCombination`. -/
theorem dimensionSubgroup_eq_bot_of_separating_function
    (v : G → A) {n : ℕ}
    (hv : ∀ x ∈ augmentationIdeal ℤ G ^ n,
      Finsupp.linearCombination ℤ v x = 0)
    (hsep : ∀ g, v g = v 1 → g = 1) : dimensionSubgroup ℤ G n = ⊥ := by
  apply dimensionSubgroup_eq_bot_of_separating_addHom
    (Finsupp.linearCombination ℤ v).toAddMonoidHom hv
  intro g hg
  apply hsep
  change Finsupp.linearCombination ℤ v (Finsupp.single g 1) =
    Finsupp.linearCombination ℤ v (Finsupp.single 1 1) at hg
  simpa only [Finsupp.linearCombination_single, one_smul] using hg

end

end Plotkin
