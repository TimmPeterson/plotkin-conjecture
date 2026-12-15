import Plotkin.GradedGeneration
import Plotkin.TruncatedWordAlgebra

/-! # The leading homogeneous terms of a group representation form a Lie map -/

namespace Plotkin.TruncatedWordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LowerCentralGraded
open scoped commutatorElement DirectSum

variable {R X G : Type*} [CommRing R] [Group G] {c : ℕ}
variable (ρ : G →* Algebra R X c)
variable (hρ : ∀ g, ρ g - 1 ∈ degreeIdeal R X c 1)

include hρ

theorem representation_mem_term (n : ℕ) {g : G} (hg : g ∈ term G n) :
    ρ g - 1 ∈ degreeIdeal R X c n := by
  cases n with
  | zero => exact mem_degreeIdeal_zero R X c _
  | succ n =>
    exact degreeIdeal_pow_le R X c (n + 1)
      (lowerCentralSeries_map_sub_one ρ (degreeIdeal R X c 1) hρ n hg)

theorem representation_commutator_error {i j : ℕ} {x y : G}
    (hx : x ∈ term G i) (hy : y ∈ term G j) :
    ρ ⁅x, y⁆ - 1 - ⁅ρ x - 1, ρ y - 1⁆ ∈ degreeIdeal R X c (i + j + 1) := by
  let B := (ρ x - 1) * (ρ y - 1) - (ρ y - 1) * (ρ x - 1)
  have hB : B ∈ degreeIdeal R X c (i + j) := by
    apply Ideal.sub_mem
    · exact mul_mem_degreeIdeal R X (representation_mem_term ρ hρ i hx)
        (representation_mem_term ρ hρ j hy)
    · simpa only [Nat.add_comm] using
        mul_mem_degreeIdeal R X (representation_mem_term ρ hρ j hy)
          (representation_mem_term ρ hρ i hx)
  have hmul (g : G) : B * (ρ g - 1) ∈ degreeIdeal R X c (i + j + 1) :=
    mul_mem_degreeIdeal R X hB (hρ g)
  rw [map_commutator_sub_one]
  change B * ρ x⁻¹ * ρ y⁻¹ - B ∈ _
  have he : B * ρ x⁻¹ * ρ y⁻¹ - B =
      B * (ρ x⁻¹ - 1) * ρ y⁻¹ + B * (ρ y⁻¹ - 1) := by noncomm_ring
  rw [he]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hmul x⁻¹)) (hmul y⁻¹)

def leadingRep (n : ℕ) : term G n →* Multiplicative (Algebra R X c) where
  toFun g := Multiplicative.ofAdd (component R X c n (ρ g - 1))
  map_one' := by simp
  map_mul' x y := by
    change component R X c n (ρ ((x : G) * (y : G)) - 1) =
      component R X c n (ρ x - 1) + component R X c n (ρ y - 1)
    rw [← map_add]
    apply component_eq_of_sub_mem R X
    have he : ρ ((x : G) * (y : G)) - 1 - ((ρ x - 1) + (ρ y - 1)) =
        (ρ x - 1) * (ρ y - 1) := by rw [map_mul]; noncomm_ring
    rw [he]
    exact mul_mem_degreeIdeal R X (representation_mem_term ρ hρ n x.property) (hρ y)

def leadingQuotient (n : ℕ) : LayerGroup G n →* Multiplicative (Algebra R X c) :=
  QuotientGroup.lift _ (leadingRep ρ hρ n) (by
    intro g hg
    change component R X c n (ρ g - 1) = 0
    exact component_eq_zero_of_mem R X
      (representation_mem_term ρ hρ (n + 1) hg) (Nat.lt_succ_self n))

def leadingLayer (n : ℕ) : Layer G n →+ Algebra R X c :=
  (leadingQuotient ρ hρ n).toAdditive

@[simp]
theorem leadingLayer_layerMap (n : ℕ) (g : term G n) :
    leadingLayer ρ hρ n (Additive.ofMul (layerMap G n g)) =
      component R X c n (ρ g - 1) := rfl

theorem leading_commutator (i j : ℕ) (x : term G i) (y : term G j) :
    component R X c (i + j) (ρ ⁅(x : G), (y : G)⁆ - 1) =
      ⁅component R X c i (ρ x - 1), component R X c j (ρ y - 1)⁆ := by
  rw [component_eq_of_sub_mem R X (representation_commutator_error ρ hρ x.property y.property)]
  have hx := representation_mem_term ρ hρ i x.property
  have hy := representation_mem_term ρ hρ j y.property
  have hrev := component_mul R X hy hx
  rw [Nat.add_comm j i] at hrev
  simp only [LieRing.of_associative_ring_bracket, map_sub, component_mul R X hx hy, hrev]

theorem leadingLayer_bracket (i j : ℕ) (x : Layer G i) (y : Layer G j) :
    leadingLayer ρ hρ (i + j) (additiveBracket G i j x y) =
      ⁅leadingLayer ρ hρ i x, leadingLayer ρ hρ j y⁆ := by
  obtain ⟨a, ha⟩ := layerMap_surjective G i x.toMul
  obtain ⟨b, hb⟩ := layerMap_surjective G j y.toMul
  have hxa : x = Additive.ofMul (layerMap G i a) := congrArg Additive.ofMul ha.symm
  have hyb : y = Additive.ofMul (layerMap G j b) := congrArg Additive.ofMul hb.symm
  subst x y
  exact leading_commutator ρ hρ i j a b

def gradedLinear : Graded G →ₗ[ℤ] Algebra R X c :=
  (DirectSum.toAddMonoid (leadingLayer ρ hρ)).toIntLinearMap

@[simp]
theorem gradedLinear_of (n : ℕ) (x : Layer G n) :
    gradedLinear ρ hρ (DirectSum.of (Layer G) n x) = leadingLayer ρ hρ n x := by
  simp [gradedLinear]

def gradedLieMap : Graded G →ₗ⁅ℤ⁆ Algebra R X c where
  toLinearMap := gradedLinear ρ hρ
  map_lie' := by
    intro x y
    change gradedLinear ρ hρ ⁅x, y⁆ = ⁅gradedLinear ρ hρ x, gradedLinear ρ hρ y⁆
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | of j y =>
        change gradedLinear ρ hρ (sumBracket G _ _) = _
        rw [sumBracket_of, gradedLinear_of, gradedLinear_of, gradedLinear_of]
        exact leadingLayer_bracket ρ hρ i j x y
      | add y z hy hz => simp only [lie_add, map_add, hy, hz]
    | add x z hx hz => simp only [add_lie, map_add, hx, hz]

@[simp]
theorem gradedLieMap_symbol (n : ℕ) (g : term G n) :
    gradedLieMap ρ hρ (symbol G n (Additive.ofMul g)) =
      component R X c n (ρ g - 1) := by
  exact gradedLinear_of ρ hρ n (Additive.ofMul (layerMap G n g))

end

end Plotkin.TruncatedWordAlgebra
