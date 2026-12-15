import Plotkin.MagnusDimensionDetection
import Plotkin.MagnusPowerDetection
import Plotkin.PrimePowerSeparation
import Mathlib.Data.Finset.Lattice.Fold

/-! # A uniform dimension bound for finite-rank nilpotent presentations -/

namespace Plotkin.Magnus

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open TruncatedWordAlgebra

universe u

theorem exists_free_quotient_dimension_bound (c : ℕ) (hc : 0 < c) :
    ∃ d : ℕ, ∀ (X : Type u) [Finite X] (N : Subgroup (FreeGroup X)) [N.Normal],
      lowerCentralSeries (FreeGroup X) c ≤ N →
      dimensionSubgroup ℤ (FreeGroup X ⧸ N) d = ⊥ := by
  classical
  obtain ⟨k, hk, hbound⟩ := exists_relation_bound c
  let d := max (c + 1) ((Finset.range (k + 1)).sup
    (fun p => localDetectionDegree c p (padicValNat p k) + 1))
  refine ⟨d, ?_⟩
  intro X _ N _ hN
  let I := relationIdeal (valueMap ℤ X c) N (span_valueMap_eq_top ℤ X c)
  have hI : ∀ g ∈ N, valueMap ℤ X c g - 1 ∈ I := by
    intro g hg
    apply Submodule.subset_span
    exact ⟨g, 1, by simpa only [inv_one, mul_one] using hg, by rw [map_one]⟩
  have hdetect : ∀ g : FreeGroup X, valueMap ℤ X c g - 1 ∈ multipleIdeal k I → g ∈ N := by
    rintro g ⟨z, hz, he⟩
    exact hbound X N hN g z hz he.symm
  apply bot_unique
  intro g hg
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N g
  change QuotientGroup.mk' N a = 1
  apply eq_one_of_prime_to_powers (QuotientGroup.mk' N a) k c
  · have haI := valueMap_sub_one_mem_of_dimension X c N I hI a
      (dimensionSubgroup_antitone ℤ _ (Nat.le_max_left _ _) hg)
    have hpow := pow_mem_of_relation X c k N I hdetect a haI
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hpow
  · intro p hp hpk
    letI : Fact p.Prime := ⟨hp⟩
    have hs : 0 < padicValNat p k := by
      apply Nat.pos_of_ne_zero
      intro hz
      rcases padicValNat.eq_zero_iff.mp hz with h | h | h
      · exact hp.ne_one h
      · exact hk.ne' h
      · exact h hpk
    have hpd : localDetectionDegree c p (padicValNat p k) + 1 ≤ d := by
      apply le_trans (Finset.le_sup (f := fun p => localDetectionDegree c p (padicValNat p k) + 1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hk hpk))))
      exact Nat.le_max_right _ _
    let Ip := primeSaturationIdeal p I
    have hIp : ∀ g ∈ N, valueMap ℤ X c g - 1 ∈ Ip :=
      fun g hg => le_primeSaturationIdeal p I (hI g hg)
    have hsat : ∀ (q : ℕ), q.Coprime p → ∀ x : Algebra ℤ X c, q • x ∈ Ip → x ∈ Ip :=
      fun q hq _ hx => primeSaturation_of_nsmul_mem p (I.restrictScalars ℤ) q hq hx
    obtain ⟨l, n, b⟩ := idealSmithData Ip
    obtain ⟨v, hv, hvm⟩ := exists_congruent_of_dimension X c N Ip hIp p (padicValNat p k) b hsat hc hs a
      (dimensionSubgroup_antitone ℤ _ hpd hg)
    obtain ⟨q, hq, hvq⟩ := exists_prime_to_power_mem_of_saturated X c k N I hdetect p hk.ne' v hvm
    refine ⟨q, hq, ?_⟩
    have he : (QuotientGroup.mk' N v) ^ q = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hvq
    rwa [hv] at he

end

end Plotkin.Magnus
