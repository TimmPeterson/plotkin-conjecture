import Plotkin.Definitions
import Mathlib.Tactic.NoncommRing

/-! # Group commutators and the augmentation filtration -/

namespace Plotkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped commutatorElement

variable {R G : Type*} [CommRing R] [Group G]

/-- The group commutator differs from one by an associative commutator of differences. -/
theorem map_commutator_sub_one {A : Type*} [Ring A] (f : G →* A) (x y : G) :
    f ⁅x, y⁆ - 1 = ((f x - 1) * (f y - 1) - (f y - 1) * (f x - 1)) * f x⁻¹ * f y⁻¹ := by
  have he : (f x - 1) * (f y - 1) - (f y - 1) * (f x - 1) =
      f x * f y - f y * f x := by noncomm_ring
  rw [he, sub_mul, sub_mul]
  simp only [← map_mul, commutatorElement_def, mul_inv_cancel_right, mul_inv_cancel,
    map_one]

theorem map_commutator_sub_one_mem {A : Type*} [Ring A] (f : G →* A)
    (I : Ideal A) [I.IsTwoSided] {m n : ℕ} {x y : G}
    (hx : f x - 1 ∈ I ^ m) (hy : f y - 1 ∈ I ^ n) :
    f ⁅x, y⁆ - 1 ∈ I ^ (m + n) := by
  rw [map_commutator_sub_one]
  apply Ideal.mul_mem_right
  apply Ideal.mul_mem_right
  apply Ideal.sub_mem
  · rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hx hy
  · rw [Nat.add_comm m n, Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hy hx

theorem commutator_mem_dimensionSubgroup {m n : ℕ} {x y : G}
    (hx : x ∈ dimensionSubgroup R G m) (hy : y ∈ dimensionSubgroup R G n) :
    ⁅x, y⁆ ∈ dimensionSubgroup R G (m + n) := by
  rw [mem_dimensionSubgroup] at hx hy ⊢
  exact map_commutator_sub_one_mem (MonoidAlgebra.of R G) (augmentationIdeal R G) hx hy

theorem commutator_dimensionSubgroup_le (m n : ℕ) :
    ⁅dimensionSubgroup R G m, dimensionSubgroup R G n⁆ ≤ dimensionSubgroup R G (m + n) :=
  Subgroup.commutator_le.mpr fun _ hx _ hy => commutator_mem_dimensionSubgroup hx hy

/-- The standard inclusion `γₙ₊₁(G) ≤ Dₙ₊₁(G)`. -/
theorem lowerCentralSeries_le_dimensionSubgroup (n : ℕ) :
    lowerCentralSeries G n ≤ dimensionSubgroup R G (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change ⁅lowerCentralSeries G n, ⊤⁆ ≤ _
    apply Subgroup.commutator_le.mpr
    intro x hx y _
    exact commutator_mem_dimensionSubgroup (ih hx)
      (show y ∈ dimensionSubgroup R G 1 by simp)

/-- A group representation near one sends lower central terms into powers of the ideal. -/
theorem lowerCentralSeries_map_sub_one {A : Type*} [Ring A] (f : G →* A)
    (I : Ideal A) [I.IsTwoSided] (hf : ∀ g, f g - 1 ∈ I) (n : ℕ)
    {g : G} (hg : g ∈ lowerCentralSeries G n) : f g - 1 ∈ I ^ (n + 1) := by
  induction n generalizing g with
  | zero => simpa only [Nat.zero_add, Submodule.pow_one] using hf g
  | succ n ih =>
    let K := ((Ideal.Quotient.mk (I ^ (n + 1 + 1))).toMonoidHom.comp f).ker
    have hle : ⁅lowerCentralSeries G n, ⊤⁆ ≤ K := by
      apply Subgroup.commutator_le.mpr
      intro x hx y _
      change Ideal.Quotient.mk (I ^ (n + 1 + 1)) (f ⁅x, y⁆) = 1
      rw [Ideal.Quotient.mk_eq_one_iff_sub_mem]
      exact map_commutator_sub_one_mem f I (ih hx)
        (by simpa only [Submodule.pow_one] using hf y)
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp (hle hg)

end

end Plotkin
