import Plotkin.WeightedSubgroupCoordinates

/-! # Existence and uniqueness of normal forms in the finite weighted algebra -/

namespace Plotkin.WeightedSubgroupCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra

attribute [local instance] WeightedDigits.layerModule

variable {G X : Type*} [Group G] [Finite X]
variable (c p s : ℕ) [Fact p.Prime]
variable (ρ : G →* (Algebra (ZMod (p ^ s)) X c)ˣ) (N : Subgroup G)

def NormalizedUpTo (d : ℕ) (g : G) : Prop :=
  ∀ j (hj : 0 < j), j ≤ d →
    letI : Fact (0 < j) := ⟨hj⟩
    ∀ i : Index c p s j ρ N,
      coordinate c p s j ρ N i ((ρ g : Algebra (ZMod (p ^ s)) X c) - 1) = 0

theorem NormalizedUpTo.mono {d e : ℕ} (hde : d ≤ e) {g : G}
    (hg : NormalizedUpTo c p s ρ N e g) : NormalizedUpTo c p s ρ N d g :=
  fun j hj hjd => hg j hj (hjd.trans hde)

variable (hρ : ∀ g, (ρ g : Algebra (ZMod (p ^ s)) X c) - 1 ∈
  weightedHigh (ZMod (p ^ s)) X c p 1)

include hρ

theorem exists_normalizedUpTo (d : ℕ) (g : G) :
    ∃ r ∈ N, NormalizedUpTo c p s ρ N d (g * r) := by
  induction d with
  | zero =>
    refine ⟨1, N.one_mem, ?_⟩
    intro j hj hjd
    omega
  | succ d ih =>
    obtain ⟨r, hr, hnormal⟩ := ih
    letI : Fact (0 < d + 1) := ⟨by omega⟩
    let e : Index c p s (d + 1) ρ N → ℤ := fun i =>
      -(coordinate c p s (d + 1) ρ N i ((ρ (g * r) : Algebra (ZMod (p ^ s)) X c) - 1)).val
    have he : ∀ i, (e i : ZMod p) =
        -coordinate c p s (d + 1) ρ N i ((ρ (g * r) : Algebra (ZMod (p ^ s)) X c) - 1) := by
      intro i
      simp [e]
    let t := correction c p s (d + 1) ρ N e
    refine ⟨r * t, N.mul_mem hr (correction_mem c p s (d + 1) ρ N e), ?_⟩
    intro j hj hjd
    letI : Fact (0 < j) := ⟨hj⟩
    by_cases hje : j = d + 1
    · subst j
      simpa only [mul_assoc] using
        coordinate_mul_correction c p s (d + 1) ρ N (g * r) e (hρ (g * r)) he
    · intro i
      have hkeep := coordinate_mul_deeper c p s j ρ N (g * r) t (hρ (g * r))
        (weightedHigh_antitone _ _ _ _ (by omega : j + 1 ≤ d + 1)
          (correction_weighted c p s (d + 1) ρ N e)) i
      rw [mul_assoc] at hkeep
      exact hkeep.trans (hnormal j hj (by omega) i)

theorem eq_of_normalized (hs : 0 < s) {a b : G}
    (ha : NormalizedUpTo c p s ρ N (c * p ^ (s - 1)) a)
    (hb : NormalizedUpTo c p s ρ N (c * p ^ (s - 1)) b)
    (hab : a⁻¹ * b ∈ N) : ρ a = ρ b := by
  have hhigh : ∀ k, k ≤ c * p ^ (s - 1) + 1 →
      (ρ (a⁻¹ * b) : Algebra (ZMod (p ^ s)) X c) - 1 ∈
        weightedHigh (ZMod (p ^ s)) X c p k := by
    intro k
    induction k with
    | zero => intro _; rw [weightedHigh_zero]; trivial
    | succ k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst k
        exact hρ (a⁻¹ * b)
      · have hkpos : 0 < k := by omega
        letI : Fact (0 < k) := ⟨hkpos⟩
        let z : atLayer c p s k ρ N := ⟨a⁻¹ * b, hab,
          (mem_weightedGroup_iff _ _ _ _ _ _ _).mpr (ih (by omega))⟩
        apply mem_next_of_coordinate_zero c p s k ρ N z
        intro i
        have he := coordinate_mul_of_high c p s k ρ N a z (hρ a) i
        have hab' : a * z.val = b := by simp [z]
        rw [hab', ha k hkpos (by omega) i, hb k hkpos (by omega) i, zero_add] at he
        exact he.symm
  have hz := hhigh (c * p ^ (s - 1) + 1) le_rfl
  rw [weightedHigh_top_eq_bot _ _ c p s (Fact.out : p.Prime).pos hs
    (by rw [← Nat.cast_pow, ZMod.natCast_self]), Submodule.mem_bot] at hz
  have hu : ρ (a⁻¹ * b) = 1 := Units.ext (sub_eq_zero.mp hz)
  rw [map_mul, map_inv, inv_mul_eq_one] at hu
  exact hu

def normalCorrection (g : G) : G :=
  (exists_normalizedUpTo c p s ρ N hρ (c * p ^ (s - 1)) g).choose

theorem normalCorrection_mem (g : G) : normalCorrection c p s ρ N hρ g ∈ N :=
  (exists_normalizedUpTo c p s ρ N hρ (c * p ^ (s - 1)) g).choose_spec.1

theorem normalCorrection_normalized (g : G) :
    NormalizedUpTo c p s ρ N (c * p ^ (s - 1)) (g * normalCorrection c p s ρ N hρ g) :=
  (exists_normalizedUpTo c p s ρ N hρ (c * p ^ (s - 1)) g).choose_spec.2

def normalValue (g : G) : (Algebra (ZMod (p ^ s)) X c)ˣ :=
  ρ (g * normalCorrection c p s ρ N hρ g)

omit hρ in
theorem normalizedUpTo_one (d : ℕ) : NormalizedUpTo c p s ρ N d 1 := by
  intro j hj _ i
  simp only [map_one, Units.val_one, sub_self, coordinate, WeightedDigits.read_zero, map_zero]

theorem normalValue_one (hs : 0 < s) : normalValue c p s ρ N hρ 1 = 1 := by
  have he := eq_of_normalized c p s ρ N hρ hs
    (normalCorrection_normalized c p s ρ N hρ 1) (normalizedUpTo_one c p s ρ N _)
    (by simpa only [one_mul, mul_one] using N.inv_mem (normalCorrection_mem c p s ρ N hρ 1))
  simpa only [normalValue, map_one] using he

theorem normalValue_eq (hs : 0 < s) {a b : G} (hab : a⁻¹ * b ∈ N) :
    normalValue c p s ρ N hρ a = normalValue c p s ρ N hρ b := by
  apply eq_of_normalized c p s ρ N hρ hs
    (normalCorrection_normalized c p s ρ N hρ a)
    (normalCorrection_normalized c p s ρ N hρ b)
  have he : (a * normalCorrection c p s ρ N hρ a)⁻¹ *
      (b * normalCorrection c p s ρ N hρ b) =
        (normalCorrection c p s ρ N hρ a)⁻¹ * (a⁻¹ * b) *
          normalCorrection c p s ρ N hρ b := by group
  rw [he]
  exact N.mul_mem (N.mul_mem (N.inv_mem (normalCorrection_mem c p s ρ N hρ a)) hab)
    (normalCorrection_mem c p s ρ N hρ b)

end

end Plotkin.WeightedSubgroupCoordinates
