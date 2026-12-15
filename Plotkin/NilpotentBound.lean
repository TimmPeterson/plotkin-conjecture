import Plotkin.FreeQuotientBound
import Plotkin.FiniteSupport

/-! # Uniform vanishing of the dimension filtration in nilpotent groups -/

namespace Plotkin

noncomputable section

universe u

theorem dimensionSubgroup_eq_bot_of_free_quotient_bound (c d : ℕ)
    (hfree : ∀ (X : Type u) [Finite X] (N : Subgroup (FreeGroup X)) [N.Normal],
      lowerCentralSeries (FreeGroup X) c ≤ N → dimensionSubgroup ℤ (FreeGroup X ⧸ N) d = ⊥)
    (G : Type u) [Group G] [Group.FG G] (hG : lowerCentralSeries G c = ⊥) :
    dimensionSubgroup ℤ G d = ⊥ := by
  obtain ⟨S, hS, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp (inferInstance : Group.FG G)
  letI : Finite S := hS
  have hker : lowerCentralSeries (FreeGroup S) c ≤ f.ker := by
    intro g hg
    have hm := Subgroup.mem_map_of_mem f hg
    rw [lowerCentralSeries_map_eq f hf, hG, Subgroup.mem_bot] at hm
    exact hm
  have hquot := hfree S f.ker hker
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  apply bot_unique
  intro g hg
  have hm := map_mem_dimensionSubgroup e.symm.toMonoidHom hg
  rw [hquot, Subgroup.mem_bot] at hm
  change e.symm g = 1 at hm
  change g = 1
  simpa only [e.apply_symm_apply, map_one] using congrArg e hm

/-- The bound is uniform in the number of generators and hence applies to all
groups of the specified nilpotence class. -/
theorem exists_nilpotent_dimension_bound (c : ℕ) :
    ∃ d : ℕ, ∀ (G : Type u) [Group G], lowerCentralSeries G c = ⊥ →
      dimensionSubgroup ℤ G d = ⊥ := by
  obtain ⟨d, hd⟩ := Magnus.exists_free_quotient_dimension_bound.{u} (c + 1) (Nat.succ_pos c)
  refine ⟨d, ?_⟩
  intro G _ hG
  apply dimensionSubgroup_eq_bot_of_fg_bound (c + 1) d
    (fun H _ _ hH => dimensionSubgroup_eq_bot_of_free_quotient_bound (c + 1) d hd H hH)
  apply bot_unique
  calc
    lowerCentralSeries G (c + 1) ≤ lowerCentralSeries G c := lowerCentralSeries_antitone (Nat.le_succ c)
    _ = ⊥ := hG

end

end Plotkin
