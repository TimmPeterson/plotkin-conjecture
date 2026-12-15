import Plotkin.BooleanDegree
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! # Multiples of an ideal and degree estimates modulo those multiples -/

namespace Plotkin

noncomputable section

variable {A B : Type*} [Ring A] [Ring B]

def multipleIdeal (m : ℕ) (I : Ideal A) : Ideal A where
  carrier := {a | ∃ b ∈ I, m • b = a}
  zero_mem' := ⟨0, I.zero_mem, nsmul_zero _⟩
  add_mem' := by
    rintro a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I.add_mem hx hy, nsmul_add _ _ _⟩
  smul_mem' := by
    rintro a b ⟨x, hx, rfl⟩
    exact ⟨a * x, I.mul_mem_left a hx, (map_nsmul (AddMonoidHom.mulLeft a) m x).symm⟩

instance multipleIdeal_isTwoSided (m : ℕ) (I : Ideal A) [I.IsTwoSided] :
    (multipleIdeal m I).IsTwoSided where
  mul_mem_of_left b ha := by
    obtain ⟨x, hx, rfl⟩ := ha
    exact ⟨x * b, Ideal.mul_mem_right b I hx, (map_nsmul (AddMonoidHom.mulRight b) m x).symm⟩

theorem nsmul_mem_multipleIdeal (m : ℕ) (I : Ideal A) {a : A} (ha : a ∈ I) :
    m • a ∈ multipleIdeal m I := ⟨a, ha, rfl⟩

theorem multipleIdeal_le (m : ℕ) (I : Ideal A) : multipleIdeal m I ≤ I := by
  rintro a ⟨b, hb, rfl⟩
  exact I.toAddSubgroup.nsmul_mem hb m

theorem quotient_mul_eq_of_reduction (m : ℕ) (I : Ideal A) [I.IsTwoSided]
    (φ : A →+* B) (hker : ∀ a, φ a = 0 → ∃ b, m • b = a)
    {a b y : A} (hab : φ a = φ b) (hy : y ∈ I) :
    Ideal.Quotient.mk (multipleIdeal m I) (a * y) =
      Ideal.Quotient.mk (multipleIdeal m I) (b * y) := by
  apply Ideal.Quotient.eq.mpr
  obtain ⟨z, hz⟩ := hker (a - b) (by rw [map_sub, hab, sub_self])
  refine ⟨z * y, I.mul_mem_left z hy, ?_⟩
  calc
    m • (z * y) = (m • z) * y := (map_nsmul (AddMonoidHom.mulRight y) m z).symm
    _ = a * y - b * y := by rw [hz, sub_mul]

theorem quotient_mul_right_eq_of_reduction (m : ℕ) (I : Ideal A) [I.IsTwoSided]
    (φ : A →+* B) (hker : ∀ a, φ a = 0 → ∃ b, m • b = a)
    {a b y : A} (hab : φ a = φ b) (hy : y ∈ I) :
    Ideal.Quotient.mk (multipleIdeal m I) (y * a) =
      Ideal.Quotient.mk (multipleIdeal m I) (y * b) := by
  apply Ideal.Quotient.eq.mpr
  obtain ⟨z, hz⟩ := hker (a - b) (by rw [map_sub, hab, sub_self])
  refine ⟨y * z, Ideal.mul_mem_right z I hy, ?_⟩
  calc
    m • (y * z) = y * (m • z) := (map_nsmul (AddMonoidHom.mulLeft y) m z).symm
    _ = y * a - y * b := by rw [hz, mul_sub]

open BooleanCube in
theorem degree_mul_mod_multipleIdeal (m : ℕ) (I : Ideal A) [I.IsTwoSided]
    (φ : A →+* B) (hφ : Function.Surjective φ)
    (hker : ∀ a, φ a = 0 → ∃ b, m • b = a)
    {n d e : ℕ} (f g : Cube A n) (hf : DegreeLE d (fun t => φ (f t)))
    (hg : DegreeLE e g) (hI : ∀ t, g t ∈ I) :
    DegreeLE (d + e) (fun t => Ideal.Quotient.mk (multipleIdeal m I) (f t * g t)) := by
  obtain ⟨a, ha, he⟩ := exists_degree_lift φ.toAddMonoidHom hφ hf
  have h := (DegreeLE.mul ha hg).map (Ideal.Quotient.mk (multipleIdeal m I)).toAddMonoidHom
  convert h using 1
  ext t
  exact quotient_mul_eq_of_reduction m I φ hker (he t).symm (hI t)

end

end Plotkin
