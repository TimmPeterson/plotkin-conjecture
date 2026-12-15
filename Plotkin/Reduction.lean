import Plotkin.Naturality

/-!
# Reduction of the omega statement to nilpotent groups

All statements in this file are implications with explicit hypotheses. In
particular, the nilpotent vanishing assertion used below is not postulated.
-/

namespace Plotkin

noncomputable section

universe u

variable {G H : Type u} [Group G] [Group H]

theorem lowerCentralOmega_le_dimensionOmega :
    lowerCentralOmega G ≤ dimensionOmega G := by
  intro g hg
  rw [mem_lowerCentralOmega] at hg
  rw [mem_dimensionOmega]
  intro n
  cases n with
  | zero => simp
  | succ n => exact lowerCentralSeries_le_dimensionSubgroup n (hg n)

theorem map_mem_dimensionOmega (f : G →* H) {g : G}
    (hg : g ∈ dimensionOmega G) : f g ∈ dimensionOmega H := by
  rw [mem_dimensionOmega] at hg ⊢
  exact fun n => map_mem_dimensionSubgroup f (hg n)

theorem lowerCentralSeries_quotient_eq_bot (n : ℕ) :
    lowerCentralSeries (G ⧸ lowerCentralSeries G n) n = ⊥ := by
  rw [← lowerCentralSeries_map_eq (QuotientGroup.mk' (lowerCentralSeries G n))
    QuotientGroup.mk_surjective n]
  exact (Subgroup.map_eq_bot_iff _).mpr (by simp)

theorem isNilpotent_quotient_lowerCentralSeries (n : ℕ) :
    Group.IsNilpotent (G ⧸ lowerCentralSeries G n) :=
  nilpotent_iff_lowerCentralSeries.mpr ⟨n, lowerCentralSeries_quotient_eq_bot n⟩

theorem lowerCentralOmega_eq_bot_of_isNilpotent [Group.IsNilpotent G] :
    lowerCentralOmega G = ⊥ := by
  apply le_antisymm _ bot_le
  obtain ⟨n, hn⟩ := nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent G›
  exact (iInf_le (lowerCentralSeries G) n).trans hn.le

/-- It suffices to separate the identity by integral dimension subgroups in
every nilpotent group. No bound on the separating index is needed here. -/
theorem dimensionOmega_eq_lowerCentralOmega_of_nilpotent
    (h : ∀ (N : Type u) [Group N] [Group.IsNilpotent N], dimensionOmega N = ⊥) :
    dimensionOmega G = lowerCentralOmega G := by
  apply le_antisymm _ lowerCentralOmega_le_dimensionOmega
  intro g hg
  rw [mem_lowerCentralOmega]
  intro n
  letI := isNilpotent_quotient_lowerCentralSeries (G := G) n
  have hm := map_mem_dimensionOmega (QuotientGroup.mk' (lowerCentralSeries G n)) hg
  rw [h (G ⧸ lowerCentralSeries G n), Subgroup.mem_bot] at hm
  exact (QuotientGroup.eq_one_iff g).mp hm

/-- The general omega statement is equivalent to its nilpotent special case. -/
theorem dimensionOmega_eq_lowerCentralOmega_iff_nilpotent :
    (∀ (G : Type u) [Group G], dimensionOmega G = lowerCentralOmega G) ↔
      (∀ (N : Type u) [Group N] [Group.IsNilpotent N], dimensionOmega N = ⊥) := by
  constructor
  · intro h N _ _
    rw [h N, lowerCentralOmega_eq_bot_of_isNilpotent]
  · intro h G _
    exact dimensionOmega_eq_lowerCentralOmega_of_nilpotent h

/-- Any finite bound for each nilpotent group is enough for the final statement;
the bound need not be the particular numerical one in the paper. -/
theorem dimensionOmega_eq_lowerCentralOmega_of_eventual_vanishing
    (h : ∀ (N : Type u) [Group N] [Group.IsNilpotent N],
      ∃ n, dimensionSubgroup ℤ N n = ⊥) :
    dimensionOmega G = lowerCentralOmega G := by
  apply dimensionOmega_eq_lowerCentralOmega_of_nilpotent
  intro N _ _
  obtain ⟨n, hn⟩ := h N
  exact le_antisymm ((iInf_le _ n).trans hn.le) bot_le

/-- A bound for nilpotent quotients gives the corresponding containment in any
group. Mathlib's term `c` is the usual `γ_{c+1}`. -/
theorem dimensionSubgroup_le_lowerCentralSeries_of_nilpotent_bound (c n : ℕ)
    (h : ∀ (N : Type u) [Group N], lowerCentralSeries N c = ⊥ →
      dimensionSubgroup ℤ N n = ⊥) :
    dimensionSubgroup ℤ G n ≤ lowerCentralSeries G c := by
  intro g hg
  have hm := map_mem_dimensionSubgroup (QuotientGroup.mk' (lowerCentralSeries G c)) hg
  rw [h _ (lowerCentralSeries_quotient_eq_bot c), Subgroup.mem_bot] at hm
  exact (QuotientGroup.eq_one_iff g).mp hm

end

end Plotkin
