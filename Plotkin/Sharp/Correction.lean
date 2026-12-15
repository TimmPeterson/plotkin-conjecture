import Plotkin.WeightedCorrectionChain
import Plotkin.MultipleIdeal

/-! # The bound `2w` on a chain of corrections

The filtration remembers membership in the relation ideal in every positive
weight. Above weight `w` the reduction vanishes, so multiplication by another
positive-weight factor lands in the required multiple of the ideal.
-/

namespace Plotkin.Sharp

noncomputable section

open BooleanCube TruncatedWordAlgebra WeightedSubgroupCoordinates

variable {A D : Type*} [Ring A] [Ring D]
variable (I : Ideal A) (φ : A →+* D)

/-- The kernel of reduction annihilates the relation ideal on both sides
modulo its `m`-fold multiple. -/
structure Annihilates (m : ℕ) : Prop where
  left : ∀ a, φ a = 0 → ∀ b ∈ I, a * b ∈ multipleIdeal m I
  right : ∀ a ∈ I, ∀ b, φ b = 0 → a * b ∈ multipleIdeal m I

variable {G X : Type*} [Group G] {c s : ℕ} (p : ℕ)

variable (φr : A →+* Algebra (ZMod (p ^ s)) X c) (w : ℕ)

def correctionFiltration (j : ℕ) : AddSubgroup A :=
  ((weightedHigh (ZMod (p ^ s)) X c p j).toAddSubgroup.comap φr.toAddMonoidHom) ⊓
    (if j = 0 then ⊤ else I.toAddSubgroup) ⊓
    (if j ≤ w + w then ⊤ else (multipleIdeal (p ^ s) I).toAddSubgroup)

theorem mem_correctionFiltration {j : ℕ} {a : A} :
    a ∈ correctionFiltration I p φr w j ↔
      φr a ∈ weightedHigh (ZMod (p ^ s)) X c p j ∧ (0 < j → a ∈ I) ∧
        (w + w < j → a ∈ multipleIdeal (p ^ s) I) := by
  by_cases hj : j = 0
  · subst j
    simp [correctionFiltration]; rfl
  by_cases hk : j ≤ w + w <;>
    simp [correctionFiltration, hj, hk, Nat.pos_of_ne_zero hj, ← not_le, and_assoc] <;>
    intros <;> rfl

theorem correctionFiltration_anti : Antitone (correctionFiltration I p φr w) := by
  intro i j hij a ha
  obtain ⟨hw, hI, hm⟩ := (mem_correctionFiltration I p φr w).mp ha
  exact (mem_correctionFiltration I p φr w).mpr
    ⟨weightedHigh_antitone _ _ _ _ hij hw, fun h => hI (h.trans_le hij),
      fun h => hm (h.trans_le hij)⟩

theorem correctionFiltration_one : (1 : A) ∈ correctionFiltration I p φr w 0 := by
  rw [mem_correctionFiltration, weightedHigh_zero]
  simp

variable [I.IsTwoSided] [Fact p.Prime] (hφr : Annihilates I φr (p ^ s))
variable (hw : c * p ^ (s - 1) ≤ w) (hs : 0 < s)

include hφr hw hs

theorem correctionFiltration_mul {i j : ℕ} {a b : A}
    (ha : a ∈ correctionFiltration I p φr w i) (hb : b ∈ correctionFiltration I p φr w j) :
    a * b ∈ correctionFiltration I p φr w (i + j) := by
  rw [mem_correctionFiltration] at ha hb ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul]
    exact mul_mem_weightedHigh _ _ p (Fact.out : p.Prime).pos ha.1 hb.1
  · intro h
    by_cases hi : 0 < i
    · exact Ideal.mul_mem_right _ _ (ha.2.1 hi)
    exact I.mul_mem_left _ (hb.2.1 (by omega))
  · intro h
    have vanish {u : A} {k : ℕ} (hk : w < k) (hu : φr u ∈ weightedHigh (ZMod (p ^ s)) X c p k) :
        φr u = 0 := by
      have hh := weightedHigh_antitone _ X c p (by omega : c * p ^ (s - 1) + 1 ≤ k) hu
      rwa [weightedHigh_top_eq_bot _ X c p s (Fact.out : p.Prime).pos hs
        (by rw [← Nat.cast_pow, ZMod.natCast_self]), Submodule.mem_bot] at hh
    by_cases hi : 0 < i
    · by_cases hj : 0 < j
      · by_cases hiw : w < i
        · exact hφr.left a (vanish hiw ha.1) b (hb.2.1 hj)
        exact hφr.right a (ha.2.1 hi) b (vanish (by omega) hb.1)
      exact Ideal.mul_mem_right _ _ (ha.2.2 (by omega))
    exact (multipleIdeal _ I).mul_mem_left _ (hb.2.2 (by omega))

theorem correction_degree (ρ : G →* (Algebra (ZMod (p ^ s)) X c)ˣ) (N : Subgroup G) (τ : G →* Aˣ)
    (hτ : ∀ g, φr (τ g : A) = (ρ g : Algebra (ZMod (p ^ s)) X c))
    (hI : ∀ u ∈ N, (τ u : A) - 1 ∈ I) (b : ℕ)
    (hnil : ∀ u, ((τ u : A) - 1) ^ (b + 1) = 0)
    {n : ℕ} {r : Cube G n} (hr : CorrectionChain c p s ρ N w r) :
    DegreeLE (w + w) (fun t => Ideal.Quotient.mk (multipleIdeal (p ^ s) I) (τ (r t) : A)) := by
  let F := correctionFiltration I p φr w
  have hF := correctionFiltration_anti I p φr w
  have hmul : ∀ {i j : ℕ} {a b : A}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j) :=
    fun {_ _} {_ _} => correctionFiltration_mul I p φr w hφr hw hs
  have hf : Filtered F 0 (fun t => (τ (r t) : A)) := by
    induction hr with
    | one => simpa only [map_one, Units.val_one] using
        filtered_const F n 0 (correctionFiltration_one I p φr w)
    | mul hr u hu j hj hjw huw e he ih =>
      have hd : (τ u : A) - 1 ∈ F j := by
        apply (mem_correctionFiltration I p φr w).mpr
        rw [map_sub, hτ, map_one]
        exact ⟨huw, fun _ => hI u hu, by omega⟩
      have he' := he.unit_zpow_filtered hF hmul (correctionFiltration_one I p φr w) (τ u) b
        (hnil u) hd
      convert ih.mul hF hmul he' using 1
      funext t
      simp only [map_mul, map_zpow, Units.val_mul, Pi.mul_apply]
  apply hf.map (Ideal.Quotient.mk (multipleIdeal (p ^ s) I)).toAddMonoidHom
  intro j u hu
  by_cases hj : j ≤ w + w
  · simp [degreeFiltration, hj]
  simp only [degreeFiltration, if_neg hj, AddSubgroup.mem_bot]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (((mem_correctionFiltration I p φr w).mp hu).2.2 (by omega))

end

end Plotkin.Sharp
