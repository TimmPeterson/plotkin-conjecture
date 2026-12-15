import Plotkin.Definitions

/-! # Commutator bounds for the lower central series -/

namespace Plotkin

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The three-subgroups lemma with a normal subgroup as target. -/
theorem commutator_commutator_le_of_rotate (A B C N : Subgroup G) [N.Normal]
    (h₁ : ⁅⁅B, C⁆, A⁆ ≤ N) (h₂ : ⁅⁅C, A⁆, B⁆ ≤ N) : ⁅⁅A, B⁆, C⁆ ≤ N := by
  let q := QuotientGroup.mk' N
  have hz (S : Subgroup G) (h : S ≤ N) : S.map q = ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mpr (h hx)
  have h₁' : ⁅⁅B.map q, C.map q⁆, A.map q⁆ = ⊥ := by
    simpa only [Subgroup.map_commutator] using hz _ h₁
  have h₂' : ⁅⁅C.map q, A.map q⁆, B.map q⁆ = ⊥ := by
    simpa only [Subgroup.map_commutator] using hz _ h₂
  have h : (⁅⁅A, B⁆, C⁆ : Subgroup G).map q = ⊥ := by
    simpa only [Subgroup.map_commutator] using
      Subgroup.commutator_commutator_eq_bot_of_rotate h₁' h₂'
  intro x hx
  apply (QuotientGroup.eq_one_iff x).mp
  have hm := Subgroup.mem_map_of_mem q hx
  rwa [h, Subgroup.mem_bot] at hm

/-- Mathlib's zero-based lower central series satisfies `[γₘ₊₁,γₙ₊₁] ≤ γₘ₊ₙ₊₂`. -/
theorem commutator_lowerCentralSeries_le (m n : ℕ) :
    ⁅lowerCentralSeries G m, lowerCentralSeries G n⁆ ≤
      lowerCentralSeries G (m + n + 1) := by
  induction m generalizing n with
  | zero =>
    rw [lowerCentralSeries_zero, Subgroup.commutator_comm]
    simpa only [Nat.zero_add] using (le_refl (lowerCentralSeries G (n + 1)))
  | succ m ih =>
    change ⁅⁅lowerCentralSeries G m, ⊤⁆, lowerCentralSeries G n⁆ ≤
      lowerCentralSeries G (m + 1 + n + 1)
    apply commutator_commutator_le_of_rotate
    · rw [Subgroup.commutator_comm (⊤ : Subgroup G), Subgroup.commutator_comm]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n + 1)
    · rw [Subgroup.commutator_comm (lowerCentralSeries G n)]
      exact (Subgroup.commutator_mono (ih n) le_rfl).trans (by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (le_refl (lowerCentralSeries G (m + n + 1 + 1))))

theorem commutator_mem_lowerCentralSeries {m n : ℕ} {x y : G}
    (hx : x ∈ lowerCentralSeries G m) (hy : y ∈ lowerCentralSeries G n) :
    ⁅x, y⁆ ∈ lowerCentralSeries G (m + n + 1) :=
  commutator_lowerCentralSeries_le m n (Subgroup.commutator_mem_commutator hx hy)

end Plotkin
