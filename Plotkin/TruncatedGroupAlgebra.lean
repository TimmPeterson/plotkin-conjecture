import Plotkin.LogLinearity
import Plotkin.Naturality

/-! # The truncated group algebra and its logarithm -/

namespace Plotkin.TruncatedGroupAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (R G : Type*) [CommRing R] [Group G]

abbrev Algebra (c : ℕ) := MonoidAlgebra R G ⧸ augmentationIdeal R G ^ (c + 1)

def quotientMap (c : ℕ) : MonoidAlgebra R G →ₐ[R] Algebra R G c :=
  Ideal.Quotient.mkₐ R _

def groupMap (c : ℕ) : G →* Algebra R G c :=
  (quotientMap R G c).toMonoidHom.comp (MonoidAlgebra.of R G)

def positiveIdeal (c : ℕ) : Ideal (Algebra R G c) :=
  (augmentationIdeal R G).map (quotientMap R G c).toRingHom

instance positiveIdeal_isTwoSided (c : ℕ) : (positiveIdeal R G c).IsTwoSided := by
  letI : RingHomSurjective (quotientMap R G c).toRingHom := ⟨Ideal.Quotient.mk_surjective⟩
  exact inferInstanceAs ((augmentationIdeal R G).map (quotientMap R G c).toRingHom).IsTwoSided

theorem positiveIdeal_pow_eq_bot (c : ℕ) : positiveIdeal R G c ^ (c + 1) = ⊥ := by
  rw [positiveIdeal, ← ideal_map_pow_of_surjective (quotientMap R G c).toRingHom
    Ideal.Quotient.mk_surjective (augmentationIdeal R G) (c + 1)]
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective
    (quotientMap R G c).toRingHom Ideal.Quotient.mk_surjective).mp hz
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hw

theorem groupMap_sub_one_mem (c : ℕ) (g : G) :
    groupMap R G c g - 1 ∈ positiveIdeal R G c := by
  change quotientMap R G c (MonoidAlgebra.of R G g) - 1 ∈ _
  rw [← map_one (quotientMap R G c), ← map_sub]
  exact Ideal.mem_map_of_mem _ (of_sub_one_mem_augmentationIdeal R G g)

theorem groupMap_sub_one_pow (c : ℕ) (g : G) :
    (groupMap R G c g - 1) ^ (c + 1) = 0 := by
  have h := Ideal.pow_mem_pow (groupMap_sub_one_mem R G c g) (c + 1)
  rwa [positiveIdeal_pow_eq_bot, Submodule.mem_bot] at h

theorem span_groupMap_eq_top (c : ℕ) :
    Submodule.span R (Set.range (groupMap R G c)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mkₐ_surjective R
    (augmentationIdeal R G ^ (c + 1)) z
  rw [← sum_smul_of w]
  change quotientMap R G c (w.sum fun g r => r • MonoidAlgebra.of R G g) ∈ _
  rw [show w.sum (fun g r => r • MonoidAlgebra.of R G g) =
    ∑ g ∈ w.coeff.support, w.coeff g • MonoidAlgebra.of R G g from rfl, map_sum]
  apply Submodule.sum_mem
  intro g _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

def logarithm (c : ℕ) : Algebra ℚ G c →ₗ[ℚ] Algebra ℚ G c :=
  quotientLog (positiveIdeal ℚ G c) (groupMap ℚ G c)
    (groupMap_sub_one_mem ℚ G c) (positiveIdeal_pow_eq_bot ℚ G c)

@[simp]
theorem logarithm_groupMap (c : ℕ) (g : G) :
    logarithm G c (groupMap ℚ G c g) = truncatedLog c (groupMap ℚ G c g - 1) := by
  exact quotientLog_of _ _ _ _ g

@[simp]
theorem logarithm_one (c : ℕ) : logarithm G c 1 = 0 := by
  simpa only [map_one, sub_self, truncatedLog_zero] using logarithm_groupMap G c 1

end

end Plotkin.TruncatedGroupAlgebra
