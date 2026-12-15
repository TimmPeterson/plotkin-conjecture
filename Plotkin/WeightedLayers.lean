import Plotkin.WeightedTruncation
import Mathlib.Algebra.Module.ZMod

/-! # Unipotent congruence subgroups and their elementary abelian weighted layers -/

namespace Plotkin.TruncatedWordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (R X : Type*) [CommRing R]

def weightedIdeal (c p : ℕ) (hp : 0 < p) (j : ℕ) : Ideal (Algebra R X c) where
  carrier := weightedHigh R X c p j
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' a b hb := by
    have ha : a ∈ weightedHigh R X c p 0 := by rw [weightedHigh_zero]; trivial
    simpa only [Nat.zero_add] using mul_mem_weightedHigh R X p hp ha hb

instance weightedIdeal_isTwoSided (c p : ℕ) (hp : 0 < p) (j : ℕ) :
    (weightedIdeal R X c p hp j).IsTwoSided where
  mul_mem_of_left b ha := by
    have hb : b ∈ weightedHigh R X c p 0 := by rw [weightedHigh_zero]; trivial
    simpa only [Nat.add_zero] using mul_mem_weightedHigh R X p hp ha hb

def weightedGroup (c p : ℕ) (hp : 0 < p) (j : ℕ) : Subgroup (Algebra R X c)ˣ :=
  (Units.map (Ideal.Quotient.mk (weightedIdeal R X c p hp j)).toMonoidHom).ker

theorem mem_weightedGroup_iff (c p : ℕ) (hp : 0 < p) (j : ℕ) (u : (Algebra R X c)ˣ) :
    u ∈ weightedGroup R X c p hp j ↔ (u : Algebra R X c) - 1 ∈ weightedHigh R X c p j := by
  change Units.map (Ideal.Quotient.mk (weightedIdeal R X c p hp j)).toMonoidHom u = 1 ↔ _
  rw [← Units.val_inj]
  exact Ideal.Quotient.mk_eq_one_iff_sub_mem _

theorem weightedGroup_antitone (c p : ℕ) (hp : 0 < p) :
    Antitone (weightedGroup R X c p hp) := by
  intro i j hij u hu
  apply (mem_weightedGroup_iff R X c p hp i u).mpr
  exact weightedHigh_antitone R X c p hij ((mem_weightedGroup_iff R X c p hp j u).mp hu)

theorem weightedGroup_eq_bot {c p j : ℕ} (hp : 0 < p)
    (h : weightedHigh R X c p j = ⊥) : weightedGroup R X c p hp j = ⊥ := by
  apply bot_unique
  intro u hu
  have he := (mem_weightedGroup_iff R X c p hp j u).mp hu
  rw [h, Submodule.mem_bot] at he
  exact Units.ext (sub_eq_zero.mp he)

def weightedLayerNext (c p j : ℕ) : Submodule R (weightedHigh R X c p j) :=
  (weightedHigh R X c p (j + 1)).comap (weightedHigh R X c p j).subtype

abbrev WeightedLayer (c p j : ℕ) := (weightedHigh R X c p j) ⧸ weightedLayerNext R X c p j

def weightedLeading (c p : ℕ) (hp : 0 < p) (j : ℕ) (hj : 0 < j) :
    weightedGroup R X c p hp j →* Multiplicative (WeightedLayer R X c p j) where
  toFun u := Multiplicative.ofAdd ((weightedLayerNext R X c p j).mkQ
    ⟨(u.val : Algebra R X c) - 1, (mem_weightedGroup_iff R X c p hp j u.val).mp u.property⟩)
  map_one' := by
    apply congrArg Multiplicative.ofAdd
    change (weightedLayerNext R X c p j).mkQ ⟨1 - 1, _⟩ = 0
    convert map_zero (weightedLayerNext R X c p j).mkQ using 1
    congr 1
    exact Subtype.ext (sub_self _)
  map_mul' u v := by
    apply congrArg Multiplicative.ofAdd
    change (weightedLayerNext R X c p j).mkQ ⟨(u.val : Algebra R X c) * (v.val : Algebra R X c) - 1, _⟩ =
      (weightedLayerNext R X c p j).mkQ ⟨(u.val : Algebra R X c) - 1, _⟩ +
      (weightedLayerNext R X c p j).mkQ ⟨(v.val : Algebra R X c) - 1, _⟩
    rw [← map_add]
    apply (Submodule.Quotient.eq _).mpr
    change (u.val : Algebra R X c) * (v.val : Algebra R X c) - 1 -
      ((u.val : Algebra R X c) - 1 + ((v.val : Algebra R X c) - 1)) ∈
        weightedHigh R X c p (j + 1)
    have he : (u.val : Algebra R X c) * (v.val : Algebra R X c) - 1 -
        ((u.val : Algebra R X c) - 1 + ((v.val : Algebra R X c) - 1)) =
          ((u.val : Algebra R X c) - 1) * ((v.val : Algebra R X c) - 1) := by noncomm_ring
    rw [he]
    exact weightedHigh_antitone R X c p (by omega : j + 1 ≤ j + j)
      (mul_mem_weightedHigh R X p hp
        ((mem_weightedGroup_iff R X c p hp j u.val).mp u.property)
        ((mem_weightedGroup_iff R X c p hp j v.val).mp v.property))

theorem weightedLeading_eq_one_iff (c p : ℕ) (hp : 0 < p) (j : ℕ) (hj : 0 < j)
    (u : weightedGroup R X c p hp j) :
    weightedLeading R X c p hp j hj u = 1 ↔
      (u.val : Algebra R X c) - 1 ∈ weightedHigh R X c p (j + 1) := by
  change (weightedLayerNext R X c p j).mkQ ⟨(u.val : Algebra R X c) - 1, _⟩ = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero _

abbrev weightedLayerZMod (c p j : ℕ) (hp : 2 ≤ p) (hj : 0 < j) :
    Module (ZMod p) (WeightedLayer R X c p j) :=
  AddCommGroup.zmodModule (by
    intro x
    obtain ⟨a, rfl⟩ := (weightedLayerNext R X c p j).mkQ_surjective x
    rw [← map_nsmul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change p • a.val ∈ weightedHigh R X c p (j + 1)
    simpa only [Nat.cast_smul_eq_nsmul] using
      prime_smul_mem_weightedHigh_succ R X c p j hp hj a.property)

end

end Plotkin.TruncatedWordAlgebra
