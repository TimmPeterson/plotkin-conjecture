import Plotkin.FlatUnitValue

/-! # A coset invariant from the flat correction -/

namespace Plotkin

noncomputable section

variable {G A B : Type*} [Group G] [Ring A] [Ring B]
variable (ρ : G →* Aˣ) (N : Subgroup G) (φ : A →+* B)
variable (m : ℕ) (I : Ideal A) [I.IsTwoSided]
variable (hI : ∀ g ∈ N, (ρ g : A) - 1 ∈ I)
variable (hker : ∀ a, φ a = 0 → ∃ b, m • b = a)

instance congruenceImage_normal : (congruenceImage ρ N φ m I hI hker).Normal :=
  AddSubgroup.normal_of_comm _

def flatClass (S : A → A) (g : G) :
    (A ⧸ multipleIdeal m I) ⧸ congruenceImage ρ N φ m I hI hker :=
  QuotientAddGroup.mk' _ (Ideal.Quotient.mk (multipleIdeal m I) (flatUnitValue S (ρ g)))

include hI in
theorem representation_sub_mem {a b : G} (hba : b * a⁻¹ ∈ N) : (ρ b : A) - ρ a ∈ I := by
  apply (unit_mul_inv_sub_one_mem I (ρ b) (ρ a)).mp
  simpa only [map_mul, map_inv, Units.val_mul] using hI _ hba

theorem representation_mul_inv_eq_one {a b : G} (hφ : φ (ρ b : A) = φ (ρ a : A)) :
    φ (ρ (b * a⁻¹) : A) = 1 := by
  rw [map_mul, map_inv, Units.val_mul, map_mul, hφ, ← map_mul, Units.mul_inv, map_one]

variable (S : A → A) (hS : ∀ x, φ (S x) = φ x)
variable (hflat : ∀ x y, x - y ∈ I → φ x = φ y → S x - S y ∈ multipleIdeal m I)

include hS hflat in
theorem flatClass_congr {a b : G} (hba : b * a⁻¹ ∈ N)
    (hφ : φ (ρ b : A) = φ (ρ a : A)) :
    flatClass ρ N φ m I hI hker S b = flatClass ρ N φ m I hI hker S a := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply (mem_congruenceImage_iff ρ N φ m I hI hker _).mpr
  refine ⟨b * a⁻¹, hba, representation_mul_inv_eq_one ρ φ hφ, ?_⟩
  rw [← map_sub, flatUnitValue_difference m I φ hker S hS hflat (ρ a) (ρ b)
    (representation_sub_mem ρ N I hI hba) hφ]
  simp only [map_mul, map_inv, Units.val_mul]

theorem flatClass_one (hS0 : S 0 = 0) : flatClass ρ N φ m I hI hker S 1 = 0 := by
  simp only [flatClass, map_one, flatUnitValue_zero S hS0, map_zero]

include hS hflat in
theorem flatClass_separates (hS0 : S 0 = 0) (g : G)
    (hgI : (ρ g : A) - 1 ∈ I) (hgφ : φ (ρ g : A) = 1)
    (hg : flatClass ρ N φ m I hI hker S g = 0) :
    ∃ n ∈ N, φ (ρ n : A) = 1 ∧ (ρ (g * n⁻¹) : A) - 1 ∈ multipleIdeal m I := by
  have hmem : Ideal.Quotient.mk (multipleIdeal m I) (flatUnitValue S (ρ g)) ∈
      congruenceImage ρ N φ m I hI hker := (QuotientAddGroup.eq_zero_iff _).mp hg
  obtain ⟨n, hn, hnφ, he⟩ := (mem_congruenceImage_iff ρ N φ m I hI hker _).mp hmem
  rw [flatUnitValue_eq_sub_one m I φ hker S hS hflat hS0 (ρ g) hgI hgφ] at he
  refine ⟨n, hn, hnφ, ?_⟩
  rw [map_mul, map_inv, Units.val_mul]
  apply (unit_mul_inv_sub_one_mem (multipleIdeal m I) (ρ g) (ρ n)).mpr
  apply Ideal.Quotient.eq.mp
  simpa only [map_sub, map_one, sub_left_inj] using he.symm

end

end Plotkin
