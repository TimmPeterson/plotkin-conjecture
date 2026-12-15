import Plotkin.Separation
import Plotkin.AugmentationWords
import Plotkin.BooleanDegree
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Dimension subgroups are invisible to bounded-degree coset functions -/

namespace Plotkin

noncomputable section

open BooleanCube

variable {G H A : Type*} [Group G] [Group H] [AddCommGroup A]

theorem function_eq_one_of_mem_dimensionSubgroup (v : G → A) (d : ℕ)
    (hv : ∀ x : Fin (d + 1) → G, DegreeLE d (fun t => v (BooleanCube.product 1 x t)))
    {g : G} (hg : g ∈ dimensionSubgroup ℤ G (d + 1)) : v g = v 1 := by
  have hkill : ∀ z ∈ augmentationIdeal ℤ G ^ (d + 1), Finsupp.linearCombination ℤ v z = 0 := by
    intro z hz
    apply kills_augmentationIdeal_pow_of_cubes v (Nat.succ_pos d) _ hz
    intro x
    apply (hv x).alternating_eq_zero
    simp [degreeFiltration]
  have he := map_sub_one_eq_zero_of_mem_dimensionSubgroup
    (Finsupp.linearCombination ℤ v).toAddMonoidHom hkill hg
  change Finsupp.linearCombination ℤ v (Finsupp.single g 1) =
    Finsupp.linearCombination ℤ v (Finsupp.single 1 1) at he
  simpa only [Finsupp.linearCombination_single, one_smul] using he

theorem function_eq_one_of_surjective (q : G →* H) (hq : Function.Surjective q)
    (v : H → A) (d : ℕ)
    (hv : ∀ x : Fin (d + 1) → G, DegreeLE d (fun t => v (q (BooleanCube.product 1 x t))))
    {g : H} (hg : g ∈ dimensionSubgroup ℤ H (d + 1)) : v g = v 1 := by
  apply function_eq_one_of_mem_dimensionSubgroup v d _ hg
  intro x
  choose y hy using fun i => hq (x i)
  convert hv y using 1
  ext t
  congr 1
  symm
  simpa only [map_one, hy] using congrFun (BooleanCube.map_product q 1 y) t

def cosetFunction (N : Subgroup G) (v : G → A)
    (hv : ∀ a b, a⁻¹ * b ∈ N → v a = v b) : G ⧸ N → A :=
  Quotient.lift v (fun a b h => hv a b (QuotientGroup.leftRel_apply.mp h))

theorem cosetFunction_mk (N : Subgroup G) (v : G → A)
    (hv : ∀ a b, a⁻¹ * b ∈ N → v a = v b) (g : G) : cosetFunction N v hv (g : G ⧸ N) = v g := rfl

theorem cosetFunction_eq_one_of_mem_dimensionSubgroup (N : Subgroup G) [N.Normal]
    (v : G → A) (hcoset : ∀ a b, a⁻¹ * b ∈ N → v a = v b) (d : ℕ)
    (hv : ∀ x : Fin (d + 1) → G, DegreeLE d (fun t => v (BooleanCube.product 1 x t)))
    {g : G} (hg : QuotientGroup.mk' N g ∈ dimensionSubgroup ℤ (G ⧸ N) (d + 1)) : v g = v 1 := by
  exact function_eq_one_of_surjective (QuotientGroup.mk' N) QuotientGroup.mk_surjective
    (cosetFunction N v hcoset) d hv hg

end

end Plotkin
