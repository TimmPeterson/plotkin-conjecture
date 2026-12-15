import Plotkin.Sharp.Invariant
import Plotkin.CoefficientReduction

/-! # Multiplication from the two lower truncations to the full one -/

namespace Plotkin.Sharp

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra Magnus

variable (X : Type*) (b : ℕ)

/-- Forget the last homogeneous component. Here `b = c - 1`. -/
def cut := truncate ℤ X (Nat.le_succ b)

def reduction (m : ℕ) :=
  (changeCoefficients X (Int.castRingHom (ZMod m)) b).comp (cut X b).toRingHom

@[simp]
theorem cut_value (g : FreeGroup X) : cut X b (valueMap ℤ X (b + 1) g) = valueMap ℤ X b g :=
  truncate_valueMap ℤ X _ g

@[simp]
theorem reduction_value (m : ℕ) (g : FreeGroup X) :
    reduction X b m (valueMap ℤ X (b + 1) g) = valueMap (ZMod m) X b g := by
  change changeCoefficients X _ b (cut X b _) = _
  rw [cut_value, changeCoefficients_valueMap]

theorem cut_ker {u : Algebra ℤ X (b + 1)} (hu : cut X b u = 0) :
    u ∈ degreeIdeal ℤ X (b + 1) (b + 1) := by
  obtain ⟨P, rfl⟩ := quotientMap_surjective ℤ X (b + 1) u
  exact (mem_degreeIdeal _ _ _ _ _).mpr ⟨P, Ideal.Quotient.eq_zero_iff_mem.mp hu, rfl⟩

theorem top_mul {u v : Algebra ℤ X (b + 1)} (hu : cut X b u = 0)
    (hv : v ∈ degreeIdeal ℤ X (b + 1) 1) : u * v = 0 := by
  have h := mul_mem_degreeIdeal ℤ X (cut_ker X b hu) hv
  rwa [degreeIdeal_top_eq_bot, Submodule.mem_bot] at h

theorem mul_top {u v : Algebra ℤ X (b + 1)} (hu : u ∈ degreeIdeal ℤ X (b + 1) 1)
    (hv : cut X b v = 0) : u * v = 0 := by
  have h := mul_mem_degreeIdeal ℤ X hu (cut_ker X b hv)
  rwa [Nat.add_comm 1, degreeIdeal_top_eq_bot, Submodule.mem_bot] at h

def extend : Algebra ℤ X b →ₗ[ℤ] Algebra ℤ X (b + 1) :=
  (quotientMap ℤ X (b + 1)).toLinearMap.comp (representative ℤ X b)

theorem cut_extend (u : Algebra ℤ X b) : cut X b (extend X b u) = u :=
  quotientMap_representative ℤ X b u

theorem reduction_ker (m : ℕ) {u : Algebra ℤ X (b + 1)} (hu : reduction X b m u = 0) :
    ∃ a : Algebra ℤ X (b + 1), cut X b (u - m • a) = 0 := by
  obtain ⟨z, hz⟩ := (changeCoefficients_int_zero_iff X m b (cut X b u)).mp hu
  exact ⟨extend X b z, by rw [map_sub, map_nsmul, cut_extend, hz, sub_self]⟩

variable (I : Ideal (Algebra ℤ X (b + 1))) [I.IsTwoSided]
variable (hI : I ≤ degreeIdeal ℤ X (b + 1) 1)

include hI in
theorem reduction_annihilates (m : ℕ) : Annihilates I (reduction X b m) m := by
  constructor
  · intro u hu v hv
    obtain ⟨a, ha⟩ := reduction_ker X b m hu
    have h := top_mul X b ha (hI hv)
    rw [sub_mul, sub_eq_zero] at h
    rw [h, smul_mul_assoc]
    exact nsmul_mem_multipleIdeal m I (I.mul_mem_left a hv)
  · intro u hu v hv
    obtain ⟨a, ha⟩ := reduction_ker X b m hv
    have h := mul_top X b (hI hu) ha
    rw [mul_sub, sub_eq_zero] at h
    rw [h, mul_smul_comm]
    exact nsmul_mem_multipleIdeal m I (Ideal.mul_mem_right a I hu)

def positive : Algebra ℤ X b →ₗ[ℤ] Algebra ℤ X (b + 1) :=
  extend X b - (component ℤ X (b + 1) 0).comp (extend X b)

theorem positive_mem (u : Algebra ℤ X b) :
    positive X b u ∈ degreeIdeal ℤ X (b + 1) 1 := by
  let P := representative ℤ X b u
  refine (mem_degreeIdeal _ _ _ _ _).mpr
    ⟨_, WordAlgebra.sub_component_mem_high ℤ X (WordAlgebra.mem_high_zero ℤ X P), ?_⟩
  rw [map_sub]
  rfl

theorem positive_cut {u : Algebra ℤ X (b + 1)} (hu : u ∈ degreeIdeal ℤ X (b + 1) 1) :
    cut X b (positive X b (cut X b u) - u) = 0 := by
  rw [map_sub, positive, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, cut_extend]
  have h := truncate_component ℤ X (Nat.le_succ b) 0 (extend X b (cut X b u))
  change cut X b _ = component ℤ X b 0 (cut X b _) at h
  rw [h, cut_extend, cut, ← truncate_component, component_eq_zero_of_mem ℤ X hu (by decide),
    map_zero, sub_zero, sub_self]

theorem positive_mul {u : Algebra ℤ X (b + 1)} (hu : u ∈ degreeIdeal ℤ X (b + 1) 1)
    {v : Algebra ℤ X (b + 1)} (hv : v ∈ degreeIdeal ℤ X (b + 1) 1) :
    positive X b (cut X b u) * v = u * v := by
  simpa only [sub_mul, sub_eq_zero] using top_mul X b (positive_cut X b hu) hv

theorem mul_positive {u : Algebra ℤ X (b + 1)} (hu : u ∈ degreeIdeal ℤ X (b + 1) 1)
    {v : Algebra ℤ X (b + 1)} (hv : v ∈ degreeIdeal ℤ X (b + 1) 1) :
    u * positive X b (cut X b v) = u * v := by
  simpa only [mul_sub, sub_eq_zero] using mul_top X b hu (positive_cut X b hv)

def projected : Submodule ℤ (Algebra ℤ X b) :=
  (I.restrictScalars ℤ).map (cut X b).toLinearMap

def productMap (m : ℕ) : Algebra ℤ X b →ₗ[ℤ] Algebra ℤ X b →ₗ[ℤ]
    (Algebra ℤ X (b + 1) ⧸ multipleIdeal m I) :=
  ((LinearMap.mul ℤ _).compl₁₂ (positive X b) (positive X b)).compr₂
    (Ideal.Quotient.mkₐ ℤ (multipleIdeal m I)).toLinearMap

include hI in
theorem productMap_kills (m : ℕ) : Kills (projected X b I) m (productMap X b I m) := by
  constructor
  · rintro x ⟨u, hu, rfl⟩ y
    change m • Ideal.Quotient.mk (multipleIdeal m I)
      (positive X b (cut X b u) * positive X b y) = 0
    rw [positive_mul X b (hI hu) (positive_mem X b y), ← map_nsmul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (nsmul_mem_multipleIdeal m I (Ideal.mul_mem_right _ _ hu))
  · rintro x y ⟨u, hu, rfl⟩
    change m • Ideal.Quotient.mk (multipleIdeal m I)
      (positive X b x * positive X b (cut X b u)) = 0
    rw [mul_positive X b (positive_mem X b x) (hI hu), ← map_nsmul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (nsmul_mem_multipleIdeal m I (I.mul_mem_left _ hu))

def comparison (N : Subgroup (FreeGroup X)) (hN : ∀ u ∈ N, valueMap ℤ X (b + 1) u - 1 ∈ I)
    (m : ℕ) : Comparison N I (projected X b I) (Algebra (ZMod m) X b) m where
  ρ := valueMap ℤ X (b + 1)
  reduce := reduction X b m
  project := (cut X b).toLinearMap
  ann := reduction_annihilates X b I hI m
  rel := hN
  image := fun _ h => Submodule.mem_map_of_mem h
  kernel := fun a ha =>
    mem_times_top.mpr ((changeCoefficients_int_zero_iff X m b (cut X b a)).mp ha)
  pair := productMap X b I m
  kills := productMap_kills X b I hI m
  product := by
    intro g h
    change Ideal.Quotient.mk _ (positive X b (cut X b _) * positive X b (cut X b _)) = _
    rw [positive_mul X b (valueMap_sub_one_mem _ _ _ g) (positive_mem X b _),
      mul_positive X b (valueMap_sub_one_mem _ _ _ g) (valueMap_sub_one_mem _ _ _ h)]

end

end Plotkin.Sharp
