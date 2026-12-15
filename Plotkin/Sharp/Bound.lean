import Plotkin.Sharp.Index
import Plotkin.Sharp.Presentation
import Plotkin.Sharp.NewtonSum
import Plotkin.Sharp.Detection

/-! # The strict prime-power bound for finitely generated nilpotent quotients

This file joins the two parts of the proof in `paper/dimension-sharper.pdf`.
Fix a presentation `F/N`, a prime `p` and the largest power `q = p^s < c`.
Write `K` for the relation ideal in the integral Magnus algebra truncated at
degree `c`, and `S` for the integral span of the image of `N` over the rationals.

* In §§3–6, `exists_congruent` in `Detection` constructs a representative
  `f` with `f - 1 ∈ q K`. For `q = 1` this follows directly from `D_{c+1}`.
* In §§1–2, `adjust_relations` in `Presentation` makes the degree-one
  relations divisible by `p` without changing the coset. Then
  `Equation.local_integrality` in `NewtonSum` puts `f` in the localization
  of `S` at `p`. The case `c = p q` uses `Equation.newton_congruence` to
  cancel the two exceptional denominators in `exp_newton_mem`.
* By `exists_pow_mem_subgroup` in `Intersection`, some power of `f` with
  exponent prime to `p` belongs to `N`. Taking a prime divisor of the order
  of the coset proves triviality. This works even for an infinite quotient
  because Lean assigns order zero to an element of infinite order.
-/

namespace Plotkin.Sharp

noncomputable section

open Magnus TruncatedWordAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X : Type*} [Finite X] (N : Subgroup (FreeGroup X)) [N.Normal]

/-- Local relation detection. The inequality for the next power is
non-strict, including the exceptional case in the exponential estimate. -/
theorem local_relation {c p s : ℕ} (hc : 2 ≤ c) (hp : p.Prime) (hpow : c ≤ p ^ (s + 1))
    (hN : lowerCentralSeries (FreeGroup X) c ≤ N)
    (f : FreeGroup X) {z : TruncatedWordAlgebra.Algebra ℤ X c}
    (hz : z ∈ relationSpan ℤ (valueMap ℤ X c) N)
    (he : valueMap ℤ X c f - 1 = p ^ s • z) :
    ∃ r : ℕ, r.Coprime p ∧ (QuotientGroup.mk' N f) ^ r = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, n, h⟩ := equation_of_relation N hz he
  obtain ⟨σ, hσ, hrel⟩ := adjust_relations p N
  have hi := (h.map σ).local_integrality hc hp hpow N
    (fun i => (hrel _ _ i.property).1) (fun i => (hrel _ _ i.property).2)
  obtain ⟨r, hr, hmem⟩ := exists_pow_mem_subgroup p N hN hi
  refine ⟨r, hr, ?_⟩
  have hq : QuotientGroup.mk' N (σ f) = QuotientGroup.mk' N f := DFunLike.congr_fun hσ f
  rw [← hq, ← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr hmem

theorem local_vanishing (b : ℕ) (hb : 0 < b)
    (hN : lowerCentralSeries (FreeGroup X) (b + 1) ≤ N)
    (g : FreeGroup X) (hg : QuotientGroup.mk' N g ∈
      dimensionSubgroup ℤ (FreeGroup X ⧸ N) (plotkinBound (b + 1)))
    (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, r.Coprime p ∧ (QuotientGroup.mk' N g) ^ r = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let s := Nat.log p b
  have hsmall : p ^ s < b + 1 := Nat.lt_succ_of_le (Nat.pow_log_le_self p hb.ne')
  have hlarge : b + 1 ≤ p ^ (s + 1) := Nat.lt_pow_succ_log_self hp.one_lt b
  let I := relationIdeal (valueMap ℤ X (b + 1)) N (span_valueMap_eq_top ℤ X (b + 1))
  have hI : I ≤ degreeIdeal ℤ X (b + 1) 1 := by
    intro x hx
    apply (show relationSpan ℤ (valueMap ℤ X (b + 1)) N ≤
        (degreeIdeal ℤ X (b + 1) 1).restrictScalars ℤ from ?_) hx
    apply Submodule.span_le.mpr
    rintro z ⟨u, v, _, rfl⟩
    simpa only [sub_sub_sub_cancel_right] using
      (degreeIdeal ℤ X (b + 1) 1).sub_mem
        (valueMap_sub_one_mem ℤ X _ u) (valueMap_sub_one_mem ℤ X _ v)
  have hrel : ∀ u ∈ N, valueMap ℤ X (b + 1) u - 1 ∈ I := by
    intro u hu
    apply Submodule.subset_span
    exact ⟨u, 1, by simpa only [inv_one, mul_one] using hu, by rw [map_one]⟩
  by_cases hs : 0 < s
  · have hindex := plotkinBound_prime_power hp hs hsmall
    rw [Nat.add_sub_cancel, Nat.mul_add] at hindex
    obtain ⟨f, hf, z, hz, he⟩ := exists_congruent X b p s N I hI hrel hb hs g
      (dimensionSubgroup_antitone ℤ _ hindex hg)
    rw [← hf]
    exact local_relation N (by omega) hp hlarge hN f hz he.symm
  · have hmem := valueMap_sub_one_mem_of_dimension X (b + 1) N I hrel g
      (dimensionSubgroup_antitone ℤ _ (plotkinBound_class _) hg)
    exact local_relation N (by omega) hp hlarge hN g hmem
      (by rw [show s = 0 by omega, pow_zero, one_smul])

theorem free_quotient_bound (c : ℕ) (hc : 2 ≤ c)
    (hN : lowerCentralSeries (FreeGroup X) c ≤ N) :
    dimensionSubgroup ℤ (FreeGroup X ⧸ N) (plotkinBound c) = ⊥ := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
  apply bot_unique
  intro g hg
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N g
  apply Subgroup.mem_bot.mpr
  apply orderOf_eq_one_iff.mp
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨r, hr, he⟩ := local_vanishing N b (by omega) hN a hg p hp
  exact (hp.coprime_iff_not_dvd.mp hr.symm) (hd.trans (orderOf_dvd_of_pow_eq_one he))

end

end Plotkin.Sharp
