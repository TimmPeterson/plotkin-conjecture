import Plotkin.PrimeSaturation
import Mathlib.NumberTheory.Wilson

/-! # The denominators of the exponential of a Newton sum

Remove a smallest index at each step. This pairs the current length with
that index without permuting the noncommutative factors. Equality in the
weight bound forces a constant index. Legendre's inequality then leaves only
lengths one and `p` to be treated together.
-/

namespace Plotkin.Sharp

open Finset

variable (p : ℕ) [Fact p.Prime] (s : ℕ)

theorem val_lt_power {n : ℕ} (hn : 0 < n) (h : n < p ^ (s + 1)) :
    padicValNat p n ≤ s := by
  have hh : p ^ padicValNat p n < p ^ (s + 1) :=
    (Nat.le_of_dvd hn pow_padicValNat_dvd).trans_lt h
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp hh)

theorem val_constant {k d : ℕ} (h : k * d = p ^ (s + 1)) (hk : k ≠ 1) (hkp : k ≠ p) :
    padicValNat p (k.factorial * d ^ k) ≤ s * k := by
  have hp := (Fact.out : p.Prime)
  have hpos : 0 < k * d := h.symm ▸ pow_pos hp.pos _
  have hk0 := Nat.pos_of_mul_pos_right hpos
  have hd0 := Nat.pos_of_mul_pos_left hpos
  have hkd : k ∣ p ^ (s + 1) := ⟨d, h.symm⟩
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow hp).mp hkd
  have hl₂ : 2 ≤ l := by
    by_contra! hlt
    interval_cases l <;> simp_all
  have hlv : padicValNat p k = l := by rw [hl, padicValNat.prime_pow]
  have hv := congrArg (padicValNat p) h
  rw [padicValNat.mul hk0.ne' hd0.ne', hlv, padicValNat.prime_pow] at hv
  rw [padicValNat.mul (Nat.factorial_ne_zero _) (pow_ne_zero _ hd0.ne'),
    padicValNat.pow k hd0.ne']
  calc
    _ ≤ k + k * padicValNat p d := Nat.add_le_add_right (padicValNat_factorial_le p k) _
    _ = (padicValNat p d + 1) * k := by rw [Nat.add_mul, one_mul, Nat.mul_comm k, Nat.add_comm]
    _ ≤ s * k := Nat.mul_le_mul_right _ (by omega)

theorem val_denominator {ι : Type*} (S : Finset ι) (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (hw : ∑ i ∈ S, d i ≤ p ^ (s + 1)) :
    padicValNat p (S.card.factorial * ∏ i ∈ S, d i) ≤ s * S.card ∨
      S.card = 1 ∧ (∀ i ∈ S, d i = p ^ (s + 1)) ∨
      S.card = p ∧ (∀ i ∈ S, d i = p ^ s) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image d hS
    have hle : S.card * d a ≤ ∑ i ∈ S, d i := by
      simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hmin
    have hk : 0 < S.card := Finset.card_pos.mpr hS
    rcases (hle.trans hw).eq_or_lt with he | hlt
    · have hconst : ∀ i ∈ S, d i = d a := by
        have hsum : ∑ _i ∈ S, d a = ∑ i ∈ S, d i := by
          rw [Finset.sum_const, smul_eq_mul]
          exact le_antisymm hle (hw.trans he.ge)
        exact fun i hi => ((Finset.sum_eq_sum_iff_of_le hmin).mp hsum i hi).symm
      by_cases hk₁ : S.card = 1
      · rw [hk₁, one_mul] at he
        exact Or.inr (Or.inl ⟨hk₁, fun i hi => (hconst i hi).trans he⟩)
      by_cases hkp : S.card = p
      · rw [hkp, pow_succ'] at he
        exact Or.inr (Or.inr ⟨hkp, fun i hi => (hconst i hi).trans
          (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos he)⟩)
      left
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      exact val_constant p s he hk₁ hkp
    left
    have hsum := Finset.sum_erase_add _ d ha
    have hw' : ∑ i ∈ S.erase a, d i < p ^ (s + 1) := by have := hd a; omega
    have hval : padicValNat p ((S.erase a).card.factorial * ∏ i ∈ S.erase a, d i) ≤
        s * (S.erase a).card := by
      rcases ih (S.erase a) (Finset.erase_ssubset ha) hw'.le with h | ⟨hc, he⟩ | ⟨hc, he⟩
      · exact h
      · rw [Finset.sum_congr rfl he, Finset.sum_const, smul_eq_mul, hc, one_mul] at hw'
        exact False.elim (lt_irrefl _ hw')
      · rw [Finset.sum_congr rfl he, Finset.sum_const, smul_eq_mul, hc, ← pow_succ'] at hw'
        exact False.elim (lt_irrefl _ hw')
    have hcard := Finset.card_erase_add_one ha
    have hfac : S.card.factorial = S.card * (S.erase a).card.factorial := by
      rw [← hcard, Nat.factorial_succ]
    have he : S.card.factorial * ∏ i ∈ S, d i =
        S.card * d a * ((S.erase a).card.factorial * ∏ i ∈ S.erase a, d i) := by
      rw [hfac, ← Finset.mul_prod_erase _ d ha]
      ac_rfl
    have hpos := Nat.mul_pos hk (hd a)
    have hpos' : 0 < (S.erase a).card.factorial * ∏ i ∈ S.erase a, d i :=
      Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos (fun i _ => hd i))
    rw [he, padicValNat.mul hpos.ne' hpos'.ne']
    refine (Nat.add_le_add (val_lt_power p s hpos hlt) hval).trans ?_
    rw [← hcard, Nat.mul_succ, Nat.add_comm]

/-- Clear the denominator with an integer prime to `p`. -/
theorem clear_denominator {k d : ℕ} (hd : d ≠ 0) (hv : padicValNat p d ≤ s * k) :
    ∃ r : ℕ, r.Coprime p ∧ d ∣ r * (p ^ s) ^ k := by
  refine ⟨Nat.divMaxPow d p, ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt hd)).symm, ?_⟩
  rw [← pow_mul]
  have h := mul_dvd_mul_left (Nat.divMaxPow d p) (pow_dvd_pow p hv)
  rwa [Nat.divMaxPow_mul_pow_padicValNat] at h

theorem wilson_cancellation :
    (p : ℤ) ∣ (-1 : ℤ) ^ p - (p - 1).factorial := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  rw [Int.cast_sub, Int.cast_pow, Int.cast_neg, Int.cast_one, ZMod.pow_card,
    Int.cast_natCast, ZMod.wilsons_lemma, sub_self]

theorem pred_factorial_coprime : (p - 1).factorial.Coprime p := by
  apply Nat.Coprime.symm
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
  intro h
  have hh := (ZMod.natCast_eq_zero_iff _ p).mpr h
  rw [ZMod.wilsons_lemma, neg_eq_zero] at hh
  exact one_ne_zero hh

end Plotkin.Sharp
