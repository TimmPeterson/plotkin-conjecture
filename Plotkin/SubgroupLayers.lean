import Plotkin.MagnusLayers

/-! # Integral bases and ordered corrections for subgroup layers -/

namespace Plotkin.Magnus.SubgroupLayers

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LowerCentralGraded

variable (X : Type*) [Finite X] (N : Subgroup (FreeGroup X))

def imageMap (n : ℕ) : Additive (N.subgroupOf (term (FreeGroup X) n)) →+ Layer (FreeGroup X) n :=
  ((layerMap (FreeGroup X) n).comp (N.subgroupOf (term (FreeGroup X) n)).subtype).toAdditive

def image (n : ℕ) : Submodule ℤ (Layer (FreeGroup X) n) := (imageMap X N n).range.toIntSubmodule

def basisData (n : ℕ) : Σ k : ℕ, Module.Basis (Fin k) ℤ (image X N n) :=
  Module.basisOfFiniteTypeTorsionFree'

abbrev Index (n : ℕ) := Fin (basisData X N n).1

def liftedGenerator (n : ℕ) (i : Index X N n) : N.subgroupOf (term (FreeGroup X) n) :=
  (Classical.choose (AddMonoidHom.mem_range.mp ((basisData X N n).2 i).property)).toMul

@[simp]
theorem imageMap_liftedGenerator (n : ℕ) (i : Index X N n) :
    imageMap X N n (Additive.ofMul (liftedGenerator X N n i)) = (basisData X N n).2 i :=
  Classical.choose_spec (AddMonoidHom.mem_range.mp ((basisData X N n).2 i).property)

def generator (n : ℕ) (i : Index X N n) : FreeGroup X := (liftedGenerator X N n i).val.val

theorem generator_mem (n : ℕ) (i : Index X N n) : generator X N n i ∈ N :=
  (liftedGenerator X N n i).property

theorem generator_mem_term (n : ℕ) (i : Index X N n) : generator X N n i ∈ term (FreeGroup X) n :=
  (liftedGenerator X N n i).val.property

def coordinates (n : ℕ) (x : N.subgroupOf (term (FreeGroup X) n)) : Index X N n → ℤ :=
  (basisData X N n).2.repr ⟨imageMap X N n (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩⟩

def correction (n : ℕ) (x : N.subgroupOf (term (FreeGroup X) n)) : N.subgroupOf (term (FreeGroup X) n) :=
  (List.ofFn fun i : Index X N n => liftedGenerator X N n i ^ coordinates X N n x i).prod

theorem imageMap_correction (n : ℕ) (x : N.subgroupOf (term (FreeGroup X) n)) :
    imageMap X N n (Additive.ofMul (correction X N n x)) = imageMap X N n (Additive.ofMul x) := by
  rw [correction, ofMul_list_prod, map_list_sum, List.map_map, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, ofMul_zpow, map_zsmul, imageMap_liftedGenerator]
  simpa only [Submodule.coe_sum, Submodule.coe_smul, coordinates] using
    congrArg Subtype.val ((basisData X N n).2.sum_repr
      ⟨imageMap X N n (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩⟩)

theorem corrected_mem_next (n : ℕ) (x : N.subgroupOf (term (FreeGroup X) n)) :
    (correction X N n x : FreeGroup X)⁻¹ * (x : FreeGroup X) ∈ term (FreeGroup X) (n + 1) := by
  have hz : imageMap X N n (Additive.ofMul ((correction X N n x)⁻¹ * x)) = 0 := by
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, imageMap_correction, neg_add_cancel]
  have he : layerMap (FreeGroup X) n ((correction X N n x)⁻¹ * x).val = 1 :=
    congrArg Additive.toMul hz
  exact (layerMap_eq_one_iff (FreeGroup X) n _).mp he

theorem correction_eq_ordered (n : ℕ) (x : N.subgroupOf (term (FreeGroup X) n)) :
    (correction X N n x : FreeGroup X) =
      (List.ofFn fun i : Index X N n => generator X N n i ^ coordinates X N n x i).prod := by
  change ((term (FreeGroup X) n).subtype.comp (N.subgroupOf (term (FreeGroup X) n)).subtype)
    (List.ofFn fun i : Index X N n => liftedGenerator X N n i ^ coordinates X N n x i).prod = _
  rw [map_list_prod, List.map_ofFn]
  rfl

end

end Plotkin.Magnus.SubgroupLayers
