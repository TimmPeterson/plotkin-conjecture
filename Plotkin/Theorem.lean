import Plotkin.Abelian
import Plotkin.NilpotentBound
import Plotkin.Sharp.Bound

namespace Plotkin

/-- The intersection of the integral dimension subgroups equals the
intersection of the lower central series, for every group. -/
theorem dimensionOmega_eq_lowerCentralOmega (G : Type*) [Group G] :
    dimensionOmega G = lowerCentralOmega G := by
  apply dimensionOmega_eq_lowerCentralOmega_of_eventual_vanishing
  intro N _ _
  obtain ⟨c, hc⟩ := nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent N)
  obtain ⟨d, hd⟩ := exists_nilpotent_dimension_bound c
  exact ⟨d, hd N hc⟩

/-! ## The explicit bounds

Mathlib starts the lower central series with `lowerCentralSeries G 0 = ⊤`.
Thus its term at `c` is the group usually denoted by `γ_{c+1}(G)`.
-/

/-- The bound using prime powers strictly below `c`, for every group. -/
theorem dimensionSubgroup_le_lowerCentralSeries_explicit (G : Type*) [Group G]
    (c : ℕ) (hc : 2 ≤ c) :
    dimensionSubgroup ℤ G (plotkinBound c) ≤ lowerCentralSeries G c := by
  apply dimensionSubgroup_le_lowerCentralSeries_of_nilpotent_bound
  intro H _ hH
  apply dimensionSubgroup_eq_bot_of_fg_bound c _ _ hH
  intro K _ _ hK
  apply dimensionSubgroup_eq_bot_of_free_quotient_bound c _ _ K hK
  intro X _ N _ hN
  exact Sharp.free_quotient_bound N c hc hN

/-- The explicit index is at most `1 + ⌊3(c - 1)² / 2⌋` for `c ≥ 3`. -/
theorem plotkinBound_le_quadratic (c : ℕ) (hc : 3 ≤ c) :
    plotkinBound c ≤ 1 + 3 * (c - 1) ^ 2 / 2 := by
  apply plotkinBound_le_iff.mpr
  refine ⟨?_, fun _ _ hp hs h => Sharp.prime_power_le_quadratic hp hs h⟩
  have h : 2 * c ≤ 3 * (c - 1) ^ 2 := by
    have hc' : 2 ≤ c - 1 := by omega
    have he : c = (c - 1) + 1 := by omega
    nlinarith
  omega

/-- The quadratic dimension-subgroup bound for every group. -/
theorem dimensionSubgroup_le_lowerCentralSeries_quadratic (G : Type*) [Group G]
    (c : ℕ) (hc : 3 ≤ c) :
    dimensionSubgroup ℤ G (1 + 3 * (c - 1) ^ 2 / 2) ≤ lowerCentralSeries G c :=
  (dimensionSubgroup_antitone ℤ G (plotkinBound_le_quadratic c hc)).trans
    (dimensionSubgroup_le_lowerCentralSeries_explicit G c (by omega))

/-- For classes one above a positive power of two, the index reaches the
quadratic upper bound. -/
theorem plotkinBound_pow_two_add_one (a : ℕ) (ha : 1 ≤ a) :
    plotkinBound (2 ^ a + 1) = 1 + 3 * (2 ^ a) ^ 2 / 2 := by
  have h₂ : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega : a ≠ 0) 2
  apply le_antisymm
  · simpa only [Nat.add_sub_cancel] using plotkinBound_le_quadratic (2 ^ a + 1) (by omega)
  · have h := plotkinBound_prime_power Nat.prime_two ha (lt_add_one (2 ^ a))
    rw [Nat.add_sub_cancel] at h
    have he : 2 ^ (a - 1) * 2 = 2 ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha]
    have he' : (2 ^ a * (2 ^ a + 2 ^ (a - 1))) * 2 = 3 * (2 ^ a) ^ 2 := by
      nlinarith [congrArg (fun x => 2 ^ a * x) he]
    omega

/-- The initial case `D₂(G) = γ₂(G)`. -/
theorem dimensionSubgroup_two_eq_lowerCentralSeries (G : Type*) [Group G] :
    dimensionSubgroup ℤ G 2 = lowerCentralSeries G 1 :=
  dimensionSubgroup_two_eq_commutator

end Plotkin
