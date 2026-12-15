import Plotkin.MultipleIdeal
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The additive image of a subgroup close to the identity -/

namespace Plotkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {G A B : Type*} [Group G] [Ring A] [Ring B]
variable (ρ : G →* Aˣ) (N : Subgroup G) (φ : A →+* B)

def congruenceSubgroup : Subgroup G :=
  N ⊓ ((Units.map φ.toMonoidHom).comp ρ).ker

theorem mem_congruenceSubgroup_iff (g : G) : g ∈ congruenceSubgroup ρ N φ ↔
    g ∈ N ∧ φ (ρ g : A) = 1 := by
  change (g ∈ N ∧ Units.map φ.toMonoidHom (ρ g) = 1) ↔ _
  constructor
  · rintro ⟨hg, he⟩
    exact ⟨hg, congrArg Units.val he⟩
  · rintro ⟨hg, he⟩
    exact ⟨hg, Units.ext he⟩

variable (m : ℕ) (I : Ideal A) [I.IsTwoSided]
variable (hI : ∀ g ∈ N, (ρ g : A) - 1 ∈ I)
variable (hker : ∀ a, φ a = 0 → ∃ b, m • b = a)

def congruenceLinearization : Additive (congruenceSubgroup ρ N φ) →+
    A ⧸ multipleIdeal m I where
  toFun g := Ideal.Quotient.mk (multipleIdeal m I) ((ρ g.toMul.val : A) - 1)
  map_zero' := by simp
  map_add' g h := by
    change Ideal.Quotient.mk (multipleIdeal m I) ((ρ (g.toMul.val * h.toMul.val) : A) - 1) = _
    rw [map_mul, Units.val_mul, ← map_add]
    apply Ideal.Quotient.eq.mpr
    have hg := (mem_congruenceSubgroup_iff ρ N φ g.toMul.val).mp g.toMul.property
    have hh := (mem_congruenceSubgroup_iff ρ N φ h.toMul.val).mp h.toMul.property
    have he := quotient_mul_eq_of_reduction m I φ hker
      (a := (ρ g.toMul.val : A) - 1) (b := 0)
      (by rw [map_sub, hg.2, map_one, sub_self, map_zero]) (hI _ hh.1)
    have hm : ((ρ g.toMul.val : A) - 1) * ((ρ h.toMul.val : A) - 1) ∈ multipleIdeal m I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [zero_mul, map_zero] using he
    convert hm using 1 <;> noncomm_ring

abbrev congruenceImage : AddSubgroup (A ⧸ multipleIdeal m I) :=
  (congruenceLinearization ρ N φ m I hI hker).range

theorem mem_congruenceImage_iff (a : A ⧸ multipleIdeal m I) :
    a ∈ congruenceImage ρ N φ m I hI hker ↔
      ∃ g ∈ N, φ (ρ g : A) = 1 ∧ Ideal.Quotient.mk (multipleIdeal m I) ((ρ g : A) - 1) = a := by
  constructor
  · rintro ⟨g, hg⟩
    have h := (mem_congruenceSubgroup_iff ρ N φ g.toMul.val).mp g.toMul.property
    exact ⟨g.toMul.val, h.1, h.2, hg⟩
  · rintro ⟨g, hg, hφ, he⟩
    exact ⟨Additive.ofMul ⟨g, (mem_congruenceSubgroup_iff ρ N φ g).mpr ⟨hg, hφ⟩⟩, he⟩

end

end Plotkin
