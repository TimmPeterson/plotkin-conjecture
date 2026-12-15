import Plotkin.Sharp.Denominators
import Plotkin.TruncatedWordAlgebra
import Mathlib.RingTheory.Nilpotent.Exp

/-! # Integrality of the exponential of a Newton sum

Expand the exponential into ordered products. When the truncation degree
equals the next power of the prime, combine the two exceptional products
before clearing denominators.
-/

namespace Plotkin.Sharp

noncomputable section

open Finset TruncatedWordAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Ring

variable {A : Type*} [Ring A]

/-- The subring obtained by clearing denominators prime to `p`. -/
def localRing (p : ℕ) (S : Subring A) : Subring A where
  toAddSubgroup := (primeSaturation p S.toAddSubgroup.toIntSubmodule).toAddSubgroup
  one_mem' := ⟨1, Nat.coprime_one_left p, by simpa only [one_nsmul] using S.one_mem⟩
  mul_mem' := by
    rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
    refine ⟨m * n, hm.mul_left hn, ?_⟩
    change (m * n) • (a * b) ∈ S
    rw [mul_nsmul, ← smul_mul_assoc, ← mul_smul_comm]
    exact S.mul_mem ha hb

theorem mem_localRing (p : ℕ) (S : Subring A) (a : A) :
    a ∈ localRing p S ↔ ∃ r : ℕ, r.Coprime p ∧ r • a ∈ S := Iff.rfl

theorem ordered_pow_sum {ι : Type*} [Fintype ι] (f : ι → A) (k : ℕ) :
    (∑ i, f i) ^ k = ∑ v : Fin k → ι, (List.ofFn fun i => f (v i)).prod := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => ι)),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp [Fin.consEquiv, List.ofFn_succ]

variable [Algebra ℚ A]

theorem ordered_prod_smul {k : ℕ} (f : Fin k → A) (t : Fin k → ℚ) :
    (List.ofFn fun i => t i • f i).prod = (∏ i, t i) • (List.ofFn f).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      ih (fun i => f i.succ) (fun i => t i.succ), Fin.prod_univ_succ,
      smul_mul_assoc, mul_smul_comm, smul_smul]

variable (p : ℕ) [Fact p.Prime] (s : ℕ) (S : Subring A)

theorem local_fraction {k d : ℕ} (hd : d ≠ 0) (hv : padicValNat p d ≤ s * k)
    {a : A} (ha : a ∈ S) :
    ((-((p ^ s : ℕ) : ℚ)) ^ k / d) • a ∈ localRing p S := by
  obtain ⟨r, hr, t, ht⟩ := clear_denominator p s hd hv
  refine (mem_localRing p S _).mpr ⟨r, hr, ?_⟩
  have he : (r : ℚ) * ((-((p ^ s : ℕ) : ℚ)) ^ k / d) = ((-1 : ℤ) ^ k * t : ℤ) := by
    rw [← mul_div_assoc, div_eq_iff (by exact_mod_cast hd)]
    have he := congrArg (Nat.cast : ℕ → ℚ) ht
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul] at he
    push_cast
    rw [neg_pow, ← mul_assoc, mul_comm (r : ℚ), mul_assoc, he]
    ring
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, he, Int.cast_smul_eq_zsmul]
  exact S.zsmul_mem ha _

theorem exceptional_pair {a b : A} (hb : b ∈ S)
    (h : ∃ z ∈ S, a - b = p • z) :
    (-(p : ℚ)⁻¹) • a + ((-1 : ℚ) ^ p / p.factorial) • b ∈ localRing p S := by
  obtain ⟨z, hz, he⟩ := h
  obtain ⟨t, ht⟩ := wilson_cancellation p
  refine (mem_localRing p S _).mpr ⟨(p - 1).factorial, pred_factorial_coprime p, ?_⟩
  have hp := (Fact.out : p.Prime).pos
  have hpn : (p : ℚ) ≠ 0 := by positivity
  have hn : ((p - 1).factorial : ℚ) ≠ 0 := by positivity
  have hf : (p.factorial : ℚ) = p * ((p - 1).factorial : ℚ) := by
    exact_mod_cast (show p.factorial = p * (p - 1).factorial by
      conv => lhs; rw [← Nat.succ_pred_eq_of_pos hp, Nat.factorial_succ]
      rw [Nat.pred_eq_sub_one, Nat.sub_add_cancel hp])
  have ht' : (-1 : ℚ) ^ p - (p - 1).factorial = p * (t : ℚ) := by exact_mod_cast ht
  have hcoef : ((p - 1).factorial : ℚ) * (-(p : ℚ)⁻¹) +
      (p - 1).factorial * ((-1 : ℚ) ^ p / p.factorial) = (t : ℚ) := by
    rw [hf]
    field_simp
    linarith
  rw [sub_eq_iff_eq_add.mp he, ← Nat.cast_smul_eq_nsmul ℚ p,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_add, smul_smul, smul_smul, smul_add,
    smul_smul, add_assoc, ← add_smul, hcoef, Int.cast_smul_eq_zsmul]
  rw [show ((p - 1).factorial : ℚ) * -(p : ℚ)⁻¹ * p = -((p - 1).factorial : ℚ) by
    field_simp, neg_smul, Nat.cast_smul_eq_nsmul]
  exact S.add_mem (S.neg_mem (S.nsmul_mem hz _)) (S.zsmul_mem hb _)

end Ring

section Newton

variable {X : Type*} {c : ℕ}
local notation "T" => TruncatedWordAlgebra.Algebra ℚ X c

theorem ordered_prod_degree {k : ℕ} (a : Fin k → T) (d : Fin k → ℕ)
    (ha : ∀ i, a i ∈ degreeIdeal ℚ X c (d i)) :
    (List.ofFn a).prod ∈ degreeIdeal ℚ X c (∑ i, d i) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mem_degreeIdeal_zero ℚ X c _
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact mul_mem_degreeIdeal ℚ X (ha 0)
      (ih (fun i => a i.succ) (fun i => d i.succ) (fun i => ha i.succ))

def newtonTerm (p s : ℕ) (a : ℕ → T) (i : Fin c) : T :=
  (-((p ^ s : ℕ) : ℚ) / ↑(i.val + 1)) • a (i.val + 1)

def expWord (p s : ℕ) (a : ℕ → T) {k : ℕ} (v : Fin k → Fin c) : T :=
  (k.factorial : ℚ)⁻¹ • (List.ofFn fun i => newtonTerm p s a (v i)).prod

variable (p : ℕ) [Fact p.Prime] (s : ℕ) (S : Subring (TruncatedWordAlgebra.Algebra ℚ X c))
  (a : ℕ → TruncatedWordAlgebra.Algebra ℚ X c)
  (hc : c ≤ p ^ (s + 1)) (ha : ∀ j, 1 ≤ j → j ≤ c → a j ∈ S)
  (hf : ∀ j, 1 ≤ j → j ≤ c → a j ∈ degreeIdeal ℚ X c j)

omit [Fact p.Prime] in
theorem expWord_sum (k : ℕ) :
    (k.factorial : ℚ)⁻¹ • (∑ i, newtonTerm p s a i) ^ k =
      ∑ v : Fin k → Fin c, expWord p s a v := by
  rw [ordered_pow_sum, Finset.smul_sum]
  rfl

include hc ha hf in
theorem expWord_mem_or {k : ℕ} (v : Fin k → Fin c) :
    expWord p s a v ∈ localRing p S ∨
      c = p ^ (s + 1) ∧ ((k = 1 ∧ ∀ i, (v i).val + 1 = c) ∨
                         (k = p ∧ ∀ i, (v i).val + 1 = p ^ s)) := by
  let d : Fin k → ℕ := fun i => (v i).val + 1
  have hd : ∀ i, 0 < d i := fun i => Nat.succ_pos _
  have hdc : ∀ i, d i ≤ c := fun i => (v i).isLt
  have he : expWord p s a v =
      ((-((p ^ s : ℕ) : ℚ)) ^ k / ((k.factorial * ∏ i, d i : ℕ) : ℚ)) •
        (List.ofFn fun i => a (d i)).prod := by
    unfold expWord newtonTerm
    rw [ordered_prod_smul (fun i => a (d i)) (fun i => -((p ^ s : ℕ) : ℚ) / (d i : ℚ)),
      smul_smul, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_prod, div_mul_eq_div_div,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    congr 1
    ring
  by_cases hw : ∑ i, d i ≤ c
  · have h := val_denominator p s univ d hd (hw.trans hc)
    simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, forall_const] at h
    rcases h with hv | ⟨h₁, hv⟩ | ⟨hp, hv⟩
    · left
      rw [he]
      apply local_fraction p s S
        (Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos (fun i _ => hd i))).ne' hv
      apply S.list_prod_mem
      intro b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact ha _ (hd i) (hdc i)
    · rw [show d = fun _ => p ^ (s + 1) from funext hv, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, h₁, one_smul] at hw
      have h := hc.antisymm hw
      exact .inr ⟨h, .inl ⟨h₁, fun i => (hv i).trans h.symm⟩⟩
    · rw [show d = fun _ => p ^ s from funext hv, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, hp, smul_eq_mul, ← pow_succ'] at hw
      exact .inr ⟨hc.antisymm hw, .inr ⟨hp, hv⟩⟩
  left
  have h := ordered_prod_degree (fun i => a (d i)) d (fun i => hf _ (hd i) (hdc i))
  have hz := degreeIdeal_antitone ℚ X c (Nat.lt_of_not_ge hw : c + 1 ≤ ∑ i, d i) h
  rw [degreeIdeal_top_eq_bot, Ideal.mem_bot] at hz
  rw [he, hz, smul_zero]
  exact Subring.zero_mem _

include hc ha hf in
theorem exp_sub_const_mem {k j : ℕ} (hj : 0 < j) (hjc : j ≤ c)
    (hkj : (k = 1 ∧ j = c) ∨ (k = p ∧ j = p ^ s)) :
    (k.factorial : ℚ)⁻¹ • (∑ i, newtonTerm p s a i) ^ k -
      ((k.factorial : ℚ)⁻¹ * (-((p ^ s : ℕ) : ℚ) / j) ^ k) • (a j) ^ k ∈ localRing p S := by
  classical
  let v : Fin k → Fin c := fun _ => ⟨j - 1, by omega⟩
  have he : expWord p s a v =
      ((k.factorial : ℚ)⁻¹ * (-((p ^ s : ℕ) : ℚ) / j) ^ k) • (a j) ^ k := by
    simp only [expWord, newtonTerm, v, Nat.sub_add_cancel hj,
      List.ofFn_const, List.prod_replicate, smul_pow, smul_smul]
  rw [expWord_sum, ← he, ← Finset.add_sum_erase univ _ (Finset.mem_univ v), add_sub_cancel_left]
  apply Subring.sum_mem
  intro u hu
  rcases expWord_mem_or p s S a hc ha hf u with h | ⟨_, h⟩
  · exact h
  have hp := (Fact.out : p.Prime).one_lt
  apply False.elim
  apply (Finset.mem_erase.mp hu).1
  funext i
  apply Fin.ext
  change (u i).val = j - 1
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> specialize h' i <;> omega

include hc ha hf in
/-- The extra congruence is only needed at the last possible weight. -/
theorem exp_newton_mem (hcong : c = p ^ (s + 1) →
    ∃ z ∈ S, a c - a (p ^ s) ^ p = p • z)
    {x : T} (hx : x ^ (c + 1) = 0) (he : x = ∑ i, newtonTerm p s a i) :
    IsNilpotent.exp x ∈ localRing p S := by
  classical
  rw [IsNilpotent.exp_eq_sum hx, he]
  have hgood : ∀ k : ℕ, (c = p ^ (s + 1) → k ≠ 1 ∧ k ≠ p) →
      (k.factorial : ℚ)⁻¹ • (∑ i, newtonTerm p s a i) ^ k ∈ localRing p S := by
    intro k hk
    rw [expWord_sum]
    apply Subring.sum_mem
    intro v _
    rcases expWord_mem_or p s S a hc ha hf v with h | ⟨h, (⟨h₁, _⟩ | ⟨hp, _⟩)⟩
    · exact h
    · exact False.elim ((hk h).1 h₁)
    · exact False.elim ((hk h).2 hp)
  by_cases hc' : c = p ^ (s + 1)
  swap
  · exact Subring.sum_mem _ (fun k _ => hgood k (fun h => False.elim (hc' h)))
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ s := pow_pos hp.pos _
  have hpq : c = p ^ s * p := hc'.trans (pow_succ p s)
  have hqc : p ^ s ≤ c := by rw [hpq]; exact Nat.le_mul_of_pos_right _ hp.pos
  have hpc : p ≤ c := by rw [hpq]; exact Nat.le_mul_of_pos_left _ hq
  have hc0 := hp.one_lt.trans_le hpc
  have h₁ := exp_sub_const_mem p s S a hc ha hf (k := 1) (j := c)
    (by omega) le_rfl (.inl ⟨rfl, rfl⟩)
  have h₂ := exp_sub_const_mem p s S a hc ha hf (k := p) (j := p ^ s)
    hq hqc (.inr ⟨rfl, rfl⟩)
  have hd : -((p ^ s : ℕ) : ℚ) / c = -(p : ℚ)⁻¹ := by
    rw [hpq, Nat.cast_mul]
    have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hqn : ((p ^ s : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  have hq' : -((p ^ s : ℕ) : ℚ) / ((p ^ s : ℕ) : ℚ) = -1 := by
    rw [neg_div, div_self (by positivity)]
  simp only [hd, pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul] at h₁
  rw [hq', mul_comm (p.factorial : ℚ)⁻¹, ← div_eq_mul_inv] at h₂
  have h₃ := exceptional_pair p S (S.pow_mem (ha _ hq hqc) p) (hcong hc')
  have hpair := (localRing p S).add_mem ((localRing p S).add_mem h₁ h₂) h₃
  rw [sub_add_sub_comm, sub_add_cancel] at hpair
  have hp_mem : p ∈ (range (c + 1)).erase 1 :=
    Finset.mem_erase.mpr ⟨hp.ne_one, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 1 < c + 1)),
    ← Finset.add_sum_erase _ _ hp_mem, ← add_assoc, pow_one, Nat.factorial_one,
    Nat.cast_one, inv_one]
  apply Subring.add_mem _ hpair
  apply Subring.sum_mem
  intro k hk
  exact hgood k (fun _ => ⟨(mem_erase.mp (mem_erase.mp hk).2).1, (mem_erase.mp hk).1⟩)

end Newton

end

end Plotkin.Sharp
