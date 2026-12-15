import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Group.Subgroup.Basic

/-! # The relation ideal as a span of differences in the same coset -/

namespace Plotkin

noncomputable section

variable {R A G : Type*} [CommRing R] [Ring A] [Algebra R A] [Group G]

def relationSpan (R : Type*) [CommRing R] [Algebra R A] (ρ : G →* A) (N : Subgroup G) :
    Submodule R A :=
  Submodule.span R {w : A | ∃ a b : G, a * b⁻¹ ∈ N ∧ w = ρ a - ρ b}

theorem relationSpan_mul_left (ρ : G →* A) (N : Subgroup G) [hN : N.Normal]
    (hspan : Submodule.span R (Set.range ρ) = ⊤) (a : A) {x : A}
    (hx : x ∈ relationSpan R ρ N) : a * x ∈ relationSpan R ρ N := by
  let K := relationSpan R ρ N
  have hg (g : G) : K ≤ K.comap (LinearMap.mulLeft R (ρ g)) := by
    apply Submodule.span_le.mpr
    rintro w ⟨u, v, huv, rfl⟩
    change ρ g * (ρ u - ρ v) ∈ K
    apply Submodule.subset_span
    refine ⟨g * u, g * v, ?_, ?_⟩
    · simpa only [mul_inv_rev, mul_assoc] using hN.conj_mem _ huv g
    · simp only [map_mul, mul_sub]
  have hleft : Submodule.span R (Set.range ρ) ≤ K.comap (LinearMap.mulRight R x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact hg g hx
  apply hleft
  rw [hspan]
  trivial

theorem relationSpan_mul_right (ρ : G →* A) (N : Subgroup G)
    (hspan : Submodule.span R (Set.range ρ) = ⊤) {x : A}
    (hx : x ∈ relationSpan R ρ N) (a : A) : x * a ∈ relationSpan R ρ N := by
  let K := relationSpan R ρ N
  have hg (g : G) : K ≤ K.comap (LinearMap.mulRight R (ρ g)) := by
    apply Submodule.span_le.mpr
    rintro w ⟨u, v, huv, rfl⟩
    change (ρ u - ρ v) * ρ g ∈ K
    apply Submodule.subset_span
    refine ⟨u * g, v * g, ?_, ?_⟩
    · simpa only [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] using huv
    · simp only [map_mul, sub_mul]
  have hright : Submodule.span R (Set.range ρ) ≤ K.comap (LinearMap.mulLeft R x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact hg g hx
  apply hright
  rw [hspan]
  trivial

def relationIdeal (ρ : G →* A) (N : Subgroup G) [N.Normal]
    (hspan : Submodule.span R (Set.range ρ) = ⊤) : Ideal A where
  carrier := relationSpan R ρ N
  zero_mem' := (relationSpan R ρ N).zero_mem
  add_mem' := (relationSpan R ρ N).add_mem
  smul_mem' a _ hx := relationSpan_mul_left ρ N hspan a hx

instance relationIdeal_isTwoSided (ρ : G →* A) (N : Subgroup G) [N.Normal]
    (hspan : Submodule.span R (Set.range ρ) = ⊤) : (relationIdeal ρ N hspan).IsTwoSided where
  mul_mem_of_left a hx := relationSpan_mul_right ρ N hspan hx a

theorem relationIdeal_eq_span (ρ : G →* A) (N : Subgroup G) [hN : N.Normal]
    (hspan : Submodule.span R (Set.range ρ) = ⊤) :
    relationIdeal ρ N hspan = Ideal.span {w : A | ∃ g ∈ N, w = ρ g - 1} := by
  apply le_antisymm
  · intro x hx
    change x ∈ relationSpan R ρ N at hx
    have h : relationSpan R ρ N ≤
        (Ideal.span {w : A | ∃ g ∈ N, w = ρ g - 1}).restrictScalars R := by
      apply Submodule.span_le.mpr
      rintro w ⟨a, b, hab, rfl⟩
      have he : ρ a - ρ b = ρ b * (ρ (b⁻¹ * a) - 1) := by
        rw [mul_sub, map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, mul_one]
      rw [he]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b⁻¹ * a, hN.mem_comm hab, rfl⟩)
    exact h hx
  · apply Ideal.span_le.mpr
    rintro w ⟨g, hg, rfl⟩
    apply Submodule.subset_span
    exact ⟨g, 1, by simpa using hg, by simp⟩

end

end Plotkin
