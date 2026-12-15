import Plotkin.TorsionUnipotent
import Plotkin.PrimeSaturation
import Plotkin.MagnusRelationBound

/-! # From integral relation congruences to powers lying in the subgroup -/

namespace Plotkin.Magnus

noncomputable section

open TruncatedWordAlgebra

variable (X : Type*) (c k : ℕ) (N : Subgroup (FreeGroup X))
variable (I : Ideal (Algebra ℤ X c)) [I.IsTwoSided]
variable (hdetect : ∀ g : FreeGroup X, valueMap ℤ X c g - 1 ∈ multipleIdeal k I → g ∈ N)

include hdetect in
theorem pow_mem_of_relation (g : FreeGroup X) (hg : valueMap ℤ X c g - 1 ∈ I) :
    g ^ (k ^ c) ∈ N := by
  apply hdetect
  have h := unit_power_sub_one_mem_multiple I (degreeIdeal ℤ X c 1) k k c
    (degreeIdeal_pow_eq_bot ℤ X c) (freeMap ℤ X c g) (valueMap_sub_one_mem ℤ X c g)
    (nsmul_mem_multipleIdeal k I hg)
  simpa only [valueMap, MonoidHom.comp_apply, Units.coeHom_apply, map_pow] using h

include hdetect in
theorem exists_prime_to_power_mem_of_saturated (p : ℕ) [Fact p.Prime] (hk : k ≠ 0)
    (g : FreeGroup X)
    (hg : valueMap ℤ X c g - 1 ∈ multipleIdeal (p ^ padicValNat p k) (primeSaturationIdeal p I)) :
    ∃ q : ℕ, q.Coprime p ∧ g ^ q ∈ N := by
  obtain ⟨q, hq, hqg⟩ := multiple_primeSaturationIdeal_annihilator p k hk I hg
  refine ⟨q ^ c, hq.pow_left c, hdetect _ ?_⟩
  have h := unit_power_sub_one_mem_multiple I (degreeIdeal ℤ X c 1) k q c
    (degreeIdeal_pow_eq_bot ℤ X c) (freeMap ℤ X c g) (valueMap_sub_one_mem ℤ X c g) hqg
  simpa only [valueMap, MonoidHom.comp_apply, Units.coeHom_apply, map_pow] using h

end

end Plotkin.Magnus
