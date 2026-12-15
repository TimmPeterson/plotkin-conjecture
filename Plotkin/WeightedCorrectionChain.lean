import Plotkin.WeightedSubgroupCoordinates
import Plotkin.FilteredUnitPowers

/-! # Sequences of polynomial corrections with a uniform weight bound -/

namespace Plotkin.WeightedSubgroupCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra BooleanCube

variable {G X : Type*} [Group G]
variable (c p s : ℕ) (ρ : G →* (Algebra (ZMod (p ^ s)) X c)ˣ) (N : Subgroup G)

theorem weighted_filtered_degree [Fact p.Prime] (hs : 0 < s) {n : ℕ}
    (f : Cube (Algebra (ZMod (p ^ s)) X c) n)
    (hf : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0 f) :
    DegreeLE (c * p ^ (s - 1)) f := by
  apply Filtered.mono _ hf
  intro j a ha
  by_cases hj : j ≤ c * p ^ (s - 1)
  · simp [degreeFiltration, hj]
  · simp only [degreeFiltration, if_neg hj, AddSubgroup.mem_bot]
    have hz := weightedHigh_antitone (ZMod (p ^ s)) X c p
      (by omega : c * p ^ (s - 1) + 1 ≤ j) ha
    rwa [weightedHigh_top_eq_bot _ _ c p s (Fact.out : p.Prime).pos hs
      (by rw [← Nat.cast_pow, ZMod.natCast_self]), Submodule.mem_bot] at hz

inductive CorrectionChain {n : ℕ} (w : ℕ) : Cube G n → Prop
  | one : CorrectionChain w (fun _ => 1)
  | mul {r : Cube G n} (hr : CorrectionChain w r) (u : G) (hu : u ∈ N)
      (j : ℕ) (hj : 0 < j) (hjw : j ≤ w)
      (huw : (ρ u : Algebra (ZMod (p ^ s)) X c) - 1 ∈ weightedHigh (ZMod (p ^ s)) X c p j)
      (e : Cube ℤ n) (he : DegreeLE j e) :
      CorrectionChain w (fun t => r t * u ^ e t)

theorem CorrectionChain.mem {n w : ℕ} {r : Cube G n}
    (hr : CorrectionChain c p s ρ N w r) : ∀ t, r t ∈ N := by
  induction hr with
  | one => exact fun _ => N.one_mem
  | mul hr u hu j hj hjw huw e he ih => exact fun t => N.mul_mem (ih t) (N.zpow_mem hu _)

theorem CorrectionChain.mul_chain {n w : ℕ} {r t : Cube G n}
    (hr : CorrectionChain c p s ρ N w r) (ht : CorrectionChain c p s ρ N w t) :
    CorrectionChain c p s ρ N w (fun e => r e * t e) := by
  induction ht with
  | one => simpa only [mul_one] using hr
  | mul ht u hu j hj hjw huw e he ih =>
    simpa only [mul_assoc] using ih.mul u hu j hj hjw huw e he

theorem CorrectionChain.inv {n w : ℕ} {r : Cube G n}
    (hr : CorrectionChain c p s ρ N w r) :
    CorrectionChain c p s ρ N w (fun e => (r e)⁻¹) := by
  induction hr with
  | one => simpa only [inv_one] using (CorrectionChain.one (c := c) (p := p) (s := s) (ρ := ρ) (N := N) (n := n) (w := w))
  | mul hr u hu j hj hjw huw e he ih =>
    have hfirst : CorrectionChain c p s ρ N w (fun t => u ^ (-e t)) := by
      simpa only [one_mul, Pi.neg_apply] using
        (CorrectionChain.one (c := c) (p := p) (s := s) (ρ := ρ) (N := N) (n := n) (w := w)).mul
          u hu j hj hjw huw (-e) he.neg
    simpa only [mul_inv_rev, zpow_neg] using hfirst.mul_chain c p s ρ N ih

theorem unit_nilpotent_of_weighted {j : ℕ} (hj : 0 < j) (u : (Algebra (ZMod (p ^ s)) X c)ˣ)
    (hu : (u : Algebra (ZMod (p ^ s)) X c) - 1 ∈ weightedHigh (ZMod (p ^ s)) X c p j) :
    ((u : Algebra (ZMod (p ^ s)) X c) - 1) ^ (c + 1) = 0 := by
  have h1 := (mem_weightedHigh_one_iff _ _ c p _).mp
    (weightedHigh_antitone _ _ _ _ hj hu)
  have hh := Ideal.pow_mem_pow h1 (c + 1)
  rw [degreeIdeal_pow_eq_bot, Submodule.mem_bot] at hh
  exact hh

theorem CorrectionChain.filtered [Fact p.Prime] {n w : ℕ} {r : Cube G n}
    (hr : CorrectionChain c p s ρ N w r) :
    Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0
      (fun t => (ρ (r t) : Algebra (ZMod (p ^ s)) X c)) := by
  let F := fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup
  have hF : Antitone F := fun _ _ h => weightedHigh_antitone _ _ _ _ h
  have hm : ∀ {i j : ℕ} {a b : Algebra (ZMod (p ^ s)) X c},
      a ∈ F i → b ∈ F j → a * b ∈ F (i + j) :=
    fun {_ _} {_ _} ha hb => mul_mem_weightedHigh _ _ p (Fact.out : p.Prime).pos ha hb
  have h1 : (1 : Algebra (ZMod (p ^ s)) X c) ∈ F 0 := by
    change 1 ∈ weightedHigh (ZMod (p ^ s)) X c p 0
    rw [weightedHigh_zero]
    trivial
  induction hr with
  | one => simpa only [map_one, Units.val_one] using filtered_const F n 0 h1
  | mul hr u hu j hj hjw huw e he ih =>
    have he' := he.unit_zpow_filtered hF hm h1 (ρ u) c
      (unit_nilpotent_of_weighted c p s hj (ρ u) huw) huw
    convert ih.mul hF hm he' using 1
    ext t
    simp only [map_mul, map_zpow, Units.val_mul, Pi.mul_apply]

theorem CorrectionChain.mul_powers {n w : ℕ} {r : Cube G n}
    (hr : CorrectionChain c p s ρ N w r) (j : ℕ) (hj : 0 < j) (hjw : j ≤ w)
    (m : ℕ) (u : Fin m → G) (hu : ∀ i, u i ∈ N)
    (huw : ∀ i, (ρ (u i) : Algebra (ZMod (p ^ s)) X c) - 1 ∈
      weightedHigh (ZMod (p ^ s)) X c p j)
    (e : Fin m → Cube ℤ n) (he : ∀ i, DegreeLE j (e i)) :
    CorrectionChain c p s ρ N w (fun t => r t * (List.ofFn fun i => u i ^ e i t).prod) := by
  induction m generalizing r with
  | zero => simpa only [List.ofFn_zero, List.prod_nil, mul_one] using hr
  | succ m ih =>
    have hfirst := hr.mul (u 0) (hu 0) j hj hjw (huw 0) (e 0) (he 0)
    have hrest := ih hfirst (fun i => u i.succ) (fun i => hu i.succ)
      (fun i => huw i.succ) (fun i => e i.succ) (fun i => he i.succ)
    simpa only [List.ofFn_succ, List.prod_cons, mul_assoc] using hrest

theorem CorrectionChain.mul_correction [Finite X] [Fact p.Prime]
    {n w j : ℕ} [Fact (0 < j)] {r : Cube G n}
    (hr : CorrectionChain c p s ρ N w r) (hjw : j ≤ w)
    (e : Cube (Index c p s j ρ N → ℤ) n) (he : ∀ i, DegreeLE j (fun t => e t i)) :
    CorrectionChain c p s ρ N w (fun t => r t * correction c p s j ρ N (e t)) := by
  simp_rw [correction_eq_list]
  exact hr.mul_powers c p s ρ N j (Fact.out : 0 < j) hjw _ (generator c p s j ρ N)
    (generator_mem c p s j ρ N) (generator_weighted c p s j ρ N) (fun i t => e t i) he

end

end Plotkin.WeightedSubgroupCoordinates
