import Plotkin.Sharp.Truncation
import Plotkin.MagnusCubeDegree
import Plotkin.IntegerCoordinateReduction

/-! # Witt precision from the weighted Magnus filtration -/

namespace Plotkin.Sharp

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra Magnus BooleanCube

variable (X : Type*) (b p s : ℕ) [Fact p.Prime]

theorem scalar_cast_zero {i j : ℕ} (hi : i < s) (hj : b * p ^ i < j)
    {x : ZMod (p ^ s)} (hx : x ∈ scalarWeight (ZMod (p ^ s)) p b j) :
    ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ (i + 1))) x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have hik : i < k := by
      by_contra! h
      exact hj.not_ge
        (hk.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h)))
    rw [map_pow, map_natCast, pow_eq_zero_of_le hik]
    rw [← Nat.cast_pow, ZMod.natCast_self]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, zero_add]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

theorem weighted_coordinate_degree {n : ℕ} (z : Cube (Algebra ℤ X b) n)
    (hz : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X b p k).toAddSubgroup) 0
      (fun t => changeCoefficients X (Int.castRingHom (ZMod (p ^ s))) b (z t)))
    (ℓ : Algebra ℤ X b →ₗ[ℤ] ℤ) (i : ℕ) (hi : i < s) :
    DegreeLE (b * p ^ i) (fun t => (ℓ (z t) : ZMod (p ^ (i + 1)))) := by
  obtain ⟨χ, hχ⟩ := exists_reduced_coordinate X b (p ^ s) ℓ
  let ψ := ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ (i + 1)))
  have h := hz.map (H := degreeFiltration _ (b * p ^ i))
    (ψ.toAddMonoidHom.comp χ.toAddMonoidHom) (by
      intro j a ha
      by_cases hj : j ≤ b * p ^ i
      · simp [degreeFiltration, hj]
      simp only [degreeFiltration, if_neg hj, AddSubgroup.mem_bot]
      exact scalar_cast_zero b p s hi (by omega)
        (weightedHigh_linear_coordinate_mem _ _ b p j χ ha))
  unfold DegreeLE
  convert h using 1
  funext e
  change _ = ψ (χ _)
  rw [hχ, map_intCast]

variable (I : Ideal (Algebra ℤ X (b + 1))) [I.IsTwoSided]
variable (hI : I ≤ degreeIdeal ℤ X (b + 1) 1) (N : Subgroup (FreeGroup X))
variable (hN : ∀ u ∈ N, valueMap ℤ X (b + 1) u - 1 ∈ I)

omit [Fact p.Prime] in
theorem comparison_x (g : FreeGroup X) :
    (comparison X b I hI N hN (p ^ s)).x g = valueMap ℤ X b g - 1 := by
  change cut X b (valueMap ℤ X (b + 1) g - 1) = _
  rw [map_sub, map_one, cut_value]

theorem controlled_value {n : ℕ} (f g : Cube (FreeGroup X) n)
    (hf : DegreeLE b (fun t => valueMap ℤ X b (f t))) (hfg : ∀ t, (f t)⁻¹ * g t ∈ N)
    (hg : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X b p k).toAddSubgroup) 0
      (fun t => valueMap (ZMod (p ^ s)) X b (g t))) :
    Controlled (projected X b I) p s b
      (fun t => (comparison X b I hI N hN (p ^ s)).x (g t)) := by
  let C := comparison X b I hI N hN (p ^ s)
  constructor
  · refine ⟨fun t => C.x (f t), ?_, fun t => C.sub_image (C.sub_rel (hfg t))⟩
    simp only [C, comparison_x]
    exact hf.sub (degree_const b n 1)
  · intro ℓ i hi
    apply weighted_coordinate_degree X b p s _ _ ℓ i hi
    simp only [comparison_x, map_sub, map_one, changeCoefficients_valueMap]
    exact hg.sub (filtered_const _ n 0 (a := 1) (by
      change 1 ∈ weightedHigh (ZMod (p ^ s)) X b p 0
      rw [weightedHigh_zero]
      trivial))

end

end Plotkin.Sharp
