import Plotkin.NilpotentBound

/-! # Plotkin's conjecture for every group -/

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

end Plotkin
