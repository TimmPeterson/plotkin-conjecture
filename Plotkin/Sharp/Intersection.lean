import Plotkin.Sharp.Exponential
import Plotkin.SubgroupSpanIntersection

/-! # Intersection with the subgroup algebra localized at a prime

Improve a congruence with an integral subgroup-algebra element one degree
at a time by taking powers prime to `p`. This lets us use the integral
intersection theorem without a finiteness assumption on the quotient.
-/

namespace Plotkin.Sharp

noncomputable section

open TruncatedWordAlgebra Magnus

set_option backward.isDefEq.respectTransparency false

variable {X : Type*} {c : ℕ}

local notation "T" => TruncatedWordAlgebra.Algebra ℚ X c

def relationRing (X : Type*) (N : Subgroup (FreeGroup X)) (c : ℕ) :
    Subring (TruncatedWordAlgebra.Algebra ℚ X c) :=
  (subgroupAlgebra (R := ℤ) (valueMap ℚ X c) N).toSubring

theorem mem_relationRing {N : Subgroup (FreeGroup X)} {x : T} :
    x ∈ relationRing X N c ↔ x ∈ subgroupSpan ℤ (valueMap ℚ X c) N := by
  rw [← subgroupAlgebra_toSubmodule]
  rfl

theorem pow_congruence {x a : T} {i : ℕ} (hi : 1 ≤ i)
    (hx : x - 1 ∈ degreeIdeal ℚ X c 1)
    (ha : x - a ∈ degreeIdeal ℚ X c i) (m : ℕ) :
    x ^ m - (a ^ m + m • (x - a)) ∈ degreeIdeal ℚ X c (i + 1) := by
  have ha₁ : a - 1 ∈ degreeIdeal ℚ X c 1 := by
    simpa only [sub_sub_sub_cancel_left] using
      (degreeIdeal ℚ X c 1).sub_mem hx (degreeIdeal_antitone ℚ X c hi ha)
  induction m with
  | zero => simp
  | succ m ih =>
    have hx' : x ^ m - 1 ∈ degreeIdeal ℚ X c 1 := by
      rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, map_pow,
        (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hx, one_pow]
    have h₁ := mul_mem_degreeIdeal ℚ X hx' ha
    rw [add_comm 1 i] at h₁
    have h₂ := mul_mem_degreeIdeal ℚ X ((degreeIdeal ℚ X c i).toAddSubgroup.nsmul_mem ha m) ha₁
    rw [pow_succ, pow_succ, succ_nsmul,
      show x ^ m * x - (a ^ m * a + (m • (x - a) + (x - a))) =
        (x ^ m - (a ^ m + m • (x - a))) * a + (x ^ m - 1) * (x - a) +
        (m • (x - a)) * (a - 1) by noncomm_ring]
    exact (degreeIdeal ℚ X c (i + 1)).add_mem
      ((degreeIdeal ℚ X c (i + 1)).add_mem (Ideal.mul_mem_right a _ ih) h₁) h₂

theorem exists_pow_mem (p : ℕ) (S : Subring T) {x : T}
    (hx : x - 1 ∈ degreeIdeal ℚ X c 1) (hxS : x ∈ localRing p S) :
    ∃ r : ℕ, r.Coprime p ∧ x ^ r ∈ S := by
  have h : ∀ i : ℕ, ∃ r : ℕ, r.Coprime p ∧
      ∃ a ∈ S, x ^ r - a ∈ degreeIdeal ℚ X c (i + 1) := by
    intro i
    induction i with
    | zero =>
      exact ⟨1, Nat.coprime_one_left p, 1, S.one_mem, by simpa only [pow_one]⟩
    | succ i ih =>
      obtain ⟨r, hr, a, ha, he⟩ := ih
      obtain ⟨m, hm, hmem⟩ := (mem_localRing p S _).mp ((localRing p S).pow_mem hxS r)
      have hd : m • (x ^ r - a) ∈ S := by
        rw [smul_sub]
        exact S.sub_mem hmem (S.nsmul_mem ha m)
      refine ⟨r * m, hr.mul_left hm, a ^ m + m • (x ^ r - a),
        S.add_mem (S.pow_mem ha m) hd, ?_⟩
      rw [pow_mul]
      apply pow_congruence (Nat.succ_pos _) _ he
      rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, map_pow,
        (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hx, one_pow]
  obtain ⟨r, hr, a, ha, he⟩ := h c
  rw [degreeIdeal_top_eq_bot, Ideal.mem_bot, sub_eq_zero] at he
  exact ⟨r, hr, he.symm ▸ ha⟩

theorem exists_pow_mem_subgroup [Finite X] (p : ℕ) (N : Subgroup (FreeGroup X))
    (hN : lowerCentralSeries (FreeGroup X) c ≤ N) {g : FreeGroup X}
    (hg : valueMap ℚ X c g ∈ localRing p (relationRing X N c)) :
    ∃ r : ℕ, r.Coprime p ∧ g ^ r ∈ N := by
  obtain ⟨r, hr, h⟩ := exists_pow_mem p _ (valueMap_sub_one_mem ℚ X c g) hg
  rw [← map_pow, mem_relationRing] at h
  exact ⟨r, hr, SubgroupLayers.mem_of_valueMap_mem_span X N c hN h⟩

end

end Plotkin.Sharp
