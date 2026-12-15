import Plotkin.MagnusLogBound
import Plotkin.SubgroupSpanIntersection

/-! # A uniform integral relation modulus detecting subgroup membership -/

namespace Plotkin.Magnus

noncomputable section

open TruncatedWordAlgebra

/-- The modulus depends only on the nilpotence class, including when the
normal subgroup has infinite index. -/
theorem exists_relation_bound (c : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ (X : Type*) [Finite X]
      (N : Subgroup (FreeGroup X)) [N.Normal],
      lowerCentralSeries (FreeGroup X) c ≤ N →
      ∀ (g : FreeGroup X) (z : Algebra ℤ X c),
      z ∈ relationSpan ℤ (valueMap ℤ X c) N →
      valueMap ℤ X c g - 1 = k • z → g ∈ N := by
  by_cases hc : c = 0
  · subst c
    refine ⟨1, Nat.zero_lt_one, ?_⟩
    intro X _ N _ hN g _ _ _
    exact hN (Subgroup.mem_top g)
  · obtain ⟨k, hk, h⟩ := exists_integral_relationSpan_bound c (Nat.pos_of_ne_zero hc)
    refine ⟨k, hk, ?_⟩
    intro X _ N _ hN g z hz he
    exact (SubgroupLayers.valueMap_mem_integral_span_iff X N c hN g).mp (h X N g z hz he)

end

end Plotkin.Magnus
