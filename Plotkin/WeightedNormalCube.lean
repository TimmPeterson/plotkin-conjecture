import Plotkin.WeightedNormalForm
import Plotkin.WeightedCorrectionChain

/-! # Normalizing an entire Boolean cube by polynomial subgroup corrections -/

namespace Plotkin.WeightedSubgroupCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra BooleanCube

variable {G X : Type*} [Group G] [Finite X]
variable (c p s : ℕ) [Fact p.Prime]
variable (ρ : G →* (Algebra (ZMod (p ^ s)) X c)ˣ) (N : Subgroup G)

theorem CorrectionChain.mul_input_filtered {n w : ℕ} {r : Cube G n}
    (hr : CorrectionChain c p s ρ N w r) (f : Cube G n)
    (hf : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0
      (fun t => (ρ (f t) : Algebra (ZMod (p ^ s)) X c))) :
    Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0
      (fun t => (ρ (f t * r t) : Algebra (ZMod (p ^ s)) X c)) := by
  convert hf.mul (fun _ _ h => weightedHigh_antitone _ _ _ _ h)
    (fun {_ _} {_ _} ha hb => mul_mem_weightedHigh _ _ p (Fact.out : p.Prime).pos ha hb)
    (hr.filtered c p s ρ N) using 1
  ext t
  simp only [map_mul, Units.val_mul, Pi.mul_apply]

variable (hρ : ∀ g, (ρ g : Algebra (ZMod (p ^ s)) X c) - 1 ∈
  weightedHigh (ZMod (p ^ s)) X c p 1)

include hρ

theorem exists_normalizedCube {n : ℕ} (f : Cube G n)
    (hf : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0
      (fun t => (ρ (f t) : Algebra (ZMod (p ^ s)) X c))) (w d : ℕ) (hdw : d ≤ w) :
    ∃ r : Cube G n, CorrectionChain c p s ρ N w r ∧
      ∀ t, NormalizedUpTo c p s ρ N d (f t * r t) := by
  induction d with
  | zero =>
    refine ⟨fun _ => 1, CorrectionChain.one, ?_⟩
    intro t j hj hj0
    omega
  | succ d ih =>
    obtain ⟨r, hr, hnormal⟩ := ih (by omega)
    letI : Fact (0 < d + 1) := ⟨by omega⟩
    have hcurrent := hr.mul_input_filtered c p s ρ N f hf
    have hdiff : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0
        (fun t => (ρ (f t * r t) : Algebra (ZMod (p ^ s)) X c) - 1) :=
      hcurrent.sub (filtered_const _ n 0 (by rw [weightedHigh_zero]; trivial))
    have hexp : ∀ i : Index c p s (d + 1) ρ N, ∃ E : Cube ℤ n,
        DegreeLE (d + 1) E ∧ ∀ t, (E t : ZMod p) =
          -coordinate c p s (d + 1) ρ N i ((ρ (f t * r t) : Algebra (ZMod (p ^ s)) X c) - 1) := by
      intro i
      exact exists_integer_degree_lift p _ (coordinate_degree c p s (d + 1) ρ N _ hdiff i).neg
    choose E hE he using hexp
    let e : Cube (Index c p s (d + 1) ρ N → ℤ) n := fun t i => E i t
    let q : Cube G n := fun t => correction c p s (d + 1) ρ N (e t)
    refine ⟨fun t => r t * q t, hr.mul_correction c p s ρ N hdw e hE, ?_⟩
    intro t j hj hjd
    letI : Fact (0 < j) := ⟨hj⟩
    by_cases hje : j = d + 1
    · subst j
      simpa only [mul_assoc] using
        coordinate_mul_correction c p s (d + 1) ρ N (f t * r t) (e t)
          (hρ (f t * r t)) (fun i => he i t)
    · intro i
      have hkeep := coordinate_mul_deeper c p s j ρ N (f t * r t) (q t) (hρ (f t * r t))
        (weightedHigh_antitone _ _ _ _ (by omega : j + 1 ≤ d + 1)
          (correction_weighted c p s (d + 1) ρ N (e t))) i
      rw [mul_assoc] at hkeep
      exact hkeep.trans (hnormal t j hj (by omega) i)

theorem normalValue_eq_of_normalized (hs : 0 < s) (g r : G) (hr : r ∈ N)
    (hn : NormalizedUpTo c p s ρ N (c * p ^ (s - 1)) (g * r)) :
    ρ (g * r) = normalValue c p s ρ N hρ g := by
  apply eq_of_normalized c p s ρ N hρ hs hn (normalCorrection_normalized c p s ρ N hρ g)
  have he : (g * r)⁻¹ * (g * normalCorrection c p s ρ N hρ g) =
      r⁻¹ * normalCorrection c p s ρ N hρ g := by group
  rw [he]
  exact N.mul_mem (N.inv_mem hr) (normalCorrection_mem c p s ρ N hρ g)

theorem normalValue_filtered (hs : 0 < s) {n : ℕ} (f : Cube G n)
    (hf : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0
      (fun t => (ρ (f t) : Algebra (ZMod (p ^ s)) X c))) :
    Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0
      (fun t => (normalValue c p s ρ N hρ (f t) : Algebra (ZMod (p ^ s)) X c)) := by
  obtain ⟨r, hr, hn⟩ := exists_normalizedCube c p s ρ N hρ f hf
    (c * p ^ (s - 1)) (c * p ^ (s - 1)) le_rfl
  have h := hr.mul_input_filtered c p s ρ N f hf
  convert h using 1
  ext t
  exact congrArg Units.val (normalValue_eq_of_normalized c p s ρ N hρ hs (f t) (r t)
    (hr.mem c p s ρ N t) (hn t)).symm

theorem normalValue_degree (hs : 0 < s) {n : ℕ} (f : Cube G n)
    (hf : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0
      (fun t => (ρ (f t) : Algebra (ZMod (p ^ s)) X c))) :
    DegreeLE (c * p ^ (s - 1))
      (fun t => (normalValue c p s ρ N hρ (f t) : Algebra (ZMod (p ^ s)) X c)) := by
  apply Filtered.mono _ (normalValue_filtered c p s ρ N hρ hs f hf)
  intro j a ha
  by_cases hj : j ≤ c * p ^ (s - 1)
  · simp [degreeFiltration, hj]
  · simp only [degreeFiltration, if_neg hj, AddSubgroup.mem_bot]
    have hz := weightedHigh_antitone (ZMod (p ^ s)) X c p
      (by omega : c * p ^ (s - 1) + 1 ≤ j) ha
    rwa [weightedHigh_top_eq_bot _ _ c p s (Fact.out : p.Prime).pos hs
      (by rw [← Nat.cast_pow, ZMod.natCast_self]), Submodule.mem_bot] at hz

end

end Plotkin.WeightedSubgroupCoordinates
