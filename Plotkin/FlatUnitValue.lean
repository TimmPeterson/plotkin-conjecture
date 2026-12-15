import Plotkin.CongruenceLinearization

/-! # The correction of a unit by a flat lift of its inverse -/

namespace Plotkin

noncomputable section

variable {A B : Type*} [Ring A] [Ring B]

def flatUnitValue (S : A → A) (u : Aˣ) : A :=
  (u : A) * (1 + S ((u⁻¹ : Aˣ) - 1)) - 1

theorem unit_inverse_congr (φ : A →+* B) (u v : Aˣ) (huv : φ (u : A) = φ (v : A)) :
    φ ((u⁻¹ : Aˣ) : A) = φ ((v⁻¹ : Aˣ) : A) := by
  have he : Units.map φ.toMonoidHom u = Units.map φ.toMonoidHom v := Units.ext huv
  have hi := congrArg (fun w : Bˣ => ((w⁻¹ : Bˣ) : B)) he
  exact hi

theorem unit_inverse_sub_mem (I : Ideal A) [I.IsTwoSided] (u v : Aˣ)
    (huv : (u : A) - v ∈ I) : ((u⁻¹ : Aˣ) : A) - v⁻¹ ∈ I := by
  apply Ideal.Quotient.eq.mp
  exact unit_inverse_congr (Ideal.Quotient.mk I) u v (Ideal.Quotient.eq.mpr huv)

theorem unit_mul_inv_sub_one_mem (I : Ideal A) [I.IsTwoSided] (u v : Aˣ) :
    (u : A) * ↑v⁻¹ - 1 ∈ I ↔ (u : A) - v ∈ I := by
  constructor
  · intro h
    have hm := Ideal.mul_mem_right (v : A) I h
    simpa only [sub_mul, one_mul, mul_assoc, Units.inv_mul, mul_one] using hm
  · intro h
    have hm := Ideal.mul_mem_right (↑v⁻¹ : A) I h
    simpa only [sub_mul, Units.mul_inv] using hm

variable (m : ℕ) (I : Ideal A) [I.IsTwoSided] (φ : A →+* B)
variable (hker : ∀ a, φ a = 0 → ∃ b, m • b = a)
variable (S : A → A) (hS : ∀ x, φ (S x) = φ x)
variable (hflat : ∀ x y, x - y ∈ I → φ x = φ y → S x - S y ∈ multipleIdeal m I)

include hker hS hflat in
theorem flatUnitValue_difference (u v : Aˣ)
    (huv : (v : A) - u ∈ I) (hφ : φ (v : A) = φ (u : A)) :
    Ideal.Quotient.mk (multipleIdeal m I) (flatUnitValue S v - flatUnitValue S u) =
      Ideal.Quotient.mk (multipleIdeal m I) ((v : A) * ↑u⁻¹ - 1) := by
  let q := Ideal.Quotient.mk (multipleIdeal m I)
  have hSinv : q (S ((v⁻¹ : Aˣ) - 1)) = q (S ((u⁻¹ : Aˣ) - 1)) := by
    apply Ideal.Quotient.eq.mpr
    apply hflat
    · simpa only [sub_sub_sub_cancel_right] using unit_inverse_sub_mem I v u huv
    · rw [map_sub, map_sub, unit_inverse_congr φ v u hφ]
  have he : φ (1 + S ((u⁻¹ : Aˣ) - 1)) = φ ((u⁻¹ : Aˣ) : A) := by
    rw [map_add, hS, map_sub, map_one]
    abel
  have hmul := quotient_mul_right_eq_of_reduction m I φ hker he huv
  calc
    q (flatUnitValue S v - flatUnitValue S u) =
        q (((v : A) - u) * (1 + S ((u⁻¹ : Aˣ) - 1))) := by
      simp only [flatUnitValue, map_sub, map_mul, map_add, map_one, hSinv]
      noncomm_ring
    _ = q (((v : A) - u) * ↑u⁻¹) := hmul
    _ = q ((v : A) * ↑u⁻¹ - 1) := by rw [sub_mul, Units.mul_inv]

theorem flatUnitValue_zero (hS0 : S 0 = 0) : flatUnitValue S 1 = 0 := by
  simp [flatUnitValue, hS0]

include hker hS hflat in
theorem flatUnitValue_eq_sub_one (hS0 : S 0 = 0) (u : Aˣ)
    (hu : (u : A) - 1 ∈ I) (hφ : φ (u : A) = 1) :
    Ideal.Quotient.mk (multipleIdeal m I) (flatUnitValue S u) =
      Ideal.Quotient.mk (multipleIdeal m I) ((u : A) - 1) := by
  have h := flatUnitValue_difference m I φ hker S hS hflat 1 u
    (by simpa only [Units.val_one] using hu) (by simpa only [Units.val_one, map_one] using hφ)
  simpa only [flatUnitValue_zero S hS0, sub_zero, inv_one, Units.val_one, mul_one] using h

end

end Plotkin
