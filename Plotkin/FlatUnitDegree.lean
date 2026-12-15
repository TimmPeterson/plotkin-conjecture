import Plotkin.FlatUnitValue

/-! # Degree of the flat correction after polynomial normalization -/

namespace Plotkin

noncomputable section

variable {A B : Type*} [Ring A] [Ring B]
variable (m : ℕ) (I : Ideal A) [I.IsTwoSided] (φ : A →+* B)
variable (hker : ∀ a, φ a = 0 → ∃ b, m • b = a)
variable (S : A → A) (hS : ∀ x, φ (S x) = φ x)

include hker hS in
theorem flatUnitValue_mul (u r : Aˣ) (hr : (r : A) - 1 ∈ I) :
    Ideal.Quotient.mk (multipleIdeal m I) (flatUnitValue S (u * r)) =
      Ideal.Quotient.mk (multipleIdeal m I)
        ((u : A) * (1 + S (((u * r)⁻¹ : Aˣ) - 1)) - 1 -
          (u : A) * ((r⁻¹ : Aˣ) - 1) * ↑u⁻¹) := by
  let q := Ideal.Quotient.mk (multipleIdeal m I)
  have he : φ (1 + S (((u * r)⁻¹ : Aˣ) - 1)) = φ (((u * r)⁻¹ : Aˣ) : A) := by
    rw [map_add, hS, map_sub, map_one]
    abel
  have hm := quotient_mul_right_eq_of_reduction m I φ hker he hr
  have hc : ((r : A) - 1) * ↑(u * r)⁻¹ = (↑u⁻¹ : A) - ↑r⁻¹ * ↑u⁻¹ := by
    rw [mul_inv_rev, Units.val_mul, ← mul_assoc, sub_mul, Units.mul_inv, one_mul, sub_mul, one_mul]
  rw [hc] at hm
  have hunit : q (u : A) * q (↑u⁻¹ : A) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  change q (flatUnitValue S (u * r)) = q _
  calc
    q (flatUnitValue S (u * r)) =
        (q (u : A) * (1 + q (S (((u * r)⁻¹ : Aˣ) - 1))) - 1) +
          q (u : A) * q (((r : A) - 1) * (1 + S (((u * r)⁻¹ : Aˣ) - 1))) := by
      simp only [flatUnitValue, Units.val_mul, map_sub, map_mul, map_add, map_one]
      noncomm_ring
    _ = (q (u : A) * (1 + q (S (((u * r)⁻¹ : Aˣ) - 1))) - 1) +
          q (u : A) * q ((↑u⁻¹ : A) - ↑r⁻¹ * ↑u⁻¹) := by rw [hm]
    _ = _ := by
      simp only [map_sub, map_mul, map_add, map_one]
      noncomm_ring [hunit]

open BooleanCube in
include hker hS in
theorem flatUnitValue_mul_degree {n d e b : ℕ} (u r : Cube Aˣ n)
    (hr : ∀ t, (r t : A) - 1 ∈ I)
    (hu : DegreeLE d (fun t => (u t : A)))
    (hui : DegreeLE d (fun t => ((u t)⁻¹ : Aˣ).val))
    (hri : DegreeLE e (fun t => Ideal.Quotient.mk (multipleIdeal m I) (((r t)⁻¹ : Aˣ) - 1)))
    (hSl : DegreeLE b (fun t => Ideal.Quotient.mk (multipleIdeal m I)
      (S (((u t * r t)⁻¹ : Aˣ) - 1)))) :
    DegreeLE (max (d + b) (d + e + d)) (fun t =>
      Ideal.Quotient.mk (multipleIdeal m I) (flatUnitValue S (u t * r t))) := by
  let q := Ideal.Quotient.mk (multipleIdeal m I)
  have hqu := hu.map q.toAddMonoidHom
  have hqui := hui.map q.toAddMonoidHom
  have hfirst : DegreeLE (d + b) (fun t => q (u t : A) * (1 + q (S (((u t * r t)⁻¹ : Aˣ) - 1))) - 1) :=
    (DegreeLE.mul hqu ((degree_const b n 1).add hSl)).sub (degree_const (d + b) n 1)
  have hsecond := DegreeLE.mul (DegreeLE.mul hqu hri) hqui
  have htotal : DegreeLE (max (d + b) (d + e + d)) (fun t =>
      q (u t : A) * (1 + q (S (((u t * r t)⁻¹ : Aˣ) - 1))) - 1 -
        q (u t : A) * q (((r t)⁻¹ : Aˣ) - 1) * q ((u t)⁻¹ : Aˣ)) :=
    (hfirst.mono (Nat.le_max_left _ _)).sub (hsecond.mono (Nat.le_max_right _ _))
  convert htotal using 1
  ext t
  rw [flatUnitValue_mul m I φ hker S hS (u t) (r t) (hr t)]
  simp only [q, map_sub, map_mul, map_add, map_one]

end

end Plotkin
