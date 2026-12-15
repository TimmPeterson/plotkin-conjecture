import Plotkin.DigitExponential
import Plotkin.ScalarWeight
import Plotkin.ScaledDegree
import Plotkin.FilteredExponential
import Mathlib.Algebra.Module.ZMod

/-! # The uniform degree bound for reading p-adic digits on filtered cubes -/

namespace Plotkin.DigitExponential

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra BooleanCube

variable (p : ℕ) [Fact p.Prime] (s : ℕ)

theorem exponential_sub_one_mem_scaledDegree (i j : ℕ) (hi : 0 < i)
    {a : ZMod (p ^ s)} (ha : a ∈ scalarWeight (ZMod (p ^ s)) p i j) :
    ((exponential p s a).toMul : Target p s) - 1 ∈
      scaledDegree (ZMod p) Unit (p ^ s - 1) i j := by
  let J := scaledDegree (ZMod p) Unit (p ^ s - 1) i j
  let ψ : ZMod (p ^ s) →+ Additive ((Target p s) ⧸ J)ˣ :=
    (Units.map (Ideal.Quotient.mk J).toMonoidHom).toAdditive.comp (exponential p s)
  let S : Submodule (ZMod (p ^ s)) (ZMod (p ^ s)) :=
    AddSubgroup.toZModSubmodule (p ^ s) ψ.ker
  have hS : scalarWeight (ZMod (p ^ s)) p i j ≤ S := by
    apply Submodule.span_le.mpr
    rintro a ⟨k, hk, rfl⟩
    have hpow : ((exponential p s ((p : ZMod (p ^ s)) ^ k)).toMul : Target p s) - 1 ∈ J := by
      rw [← Nat.cast_pow, exponential_natCast, unit_prime_power_sub_one p k]
      apply degreeIdeal_antitone (ZMod p) Unit (p ^ s - 1)
        ((ceilDiv_le_iff_le_mul hi).mpr hk)
      exact degreeIdeal_pow_le (ZMod p) Unit (p ^ s - 1) (p ^ k)
        (Ideal.pow_mem_pow (unit_sub_one_mem p s) (p ^ k))
    change ψ ((p : ZMod (p ^ s)) ^ k) = 0
    apply congrArg Additive.ofMul
    apply Units.ext
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hpow
  have hzero : ψ a = 0 := hS ha
  have he := congrArg (fun z : Additive ((Target p s) ⧸ J)ˣ => (z.toMul : (Target p s) ⧸ J)) hzero
  exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp he

theorem filtered_exponential {i n k : ℕ} (hi : 0 < i) (f : Cube (ZMod (p ^ s)) n)
    (hf : Filtered (fun j => (scalarWeight (ZMod (p ^ s)) p i j).toAddSubgroup) k f) :
    Filtered (fun j => (scaledDegree (ZMod p) Unit (p ^ s - 1) i j).toAddSubgroup) k
      (fun e => ((exponential p s (f e)).toMul : Target p s) - 1) := by
  apply hf.exponential
    (H := fun j => (scaledDegree (ZMod p) Unit (p ^ s - 1) i j).toAddSubgroup)
    (fun _ _ h => scaledDegree_antitone (ZMod p) Unit (p ^ s - 1) i hi h)
    (fun {_ _} {_ _} ha hb => mul_mem_scaledDegree (ZMod p) Unit i hi ha hb)
    (one_mem_scaledDegree (ZMod p) Unit (p ^ s - 1) i)
    (fun a => ((exponential p s a).toMul : Target p s))
  · intro a b
    exact congrArg Units.val (cyclicExponential_add _ _ _ a b)
  · intro j a ha
    exact exponential_sub_one_mem_scaledDegree p s i j hi ha

theorem filtered_digit {i n : ℕ} (hi : 0 < i) (f : Cube (ZMod (p ^ s)) n)
    (hf : Filtered (fun j => (scalarWeight (ZMod (p ^ s)) p i j).toAddSubgroup) 0 f)
    (l : ℕ) (hl : l < s) :
    Filtered (fun j => if j ≤ i * p ^ l then ⊤ else (⊥ : AddSubgroup (ZMod p))) 0
      (fun e => ((f e).val / p ^ l % p : ℕ)) := by
  have hexp := filtered_exponential p s hi f hf
  have hfull : Filtered
      (fun j => (scaledDegree (ZMod p) Unit (p ^ s - 1) i j).toAddSubgroup) 0
      (fun e => ((exponential p s (f e)).toMul : Target p s)) := by
    convert hexp.add (filtered_const _ n 0 (one_mem_scaledDegree (ZMod p) Unit (p ^ s - 1) i)) using 1
    ext e
    exact (sub_add_cancel _ _).symm
  have hmap := hfull.map
    (H := fun j => if j ≤ i * p ^ l then ⊤ else (⊥ : AddSubgroup (ZMod p)))
    (coefficient (ZMod p) (p ^ s - 1) (p ^ l)).toAddMonoidHom (by
    intro j a ha
    by_cases hj : j ≤ i * p ^ l
    · simp only [if_pos hj, AddSubgroup.mem_top]
    · simp only [if_neg hj, AddSubgroup.mem_bot]
      exact coefficient_eq_zero_of_mem_scaledDegree (ZMod p) hi ha (by omega))
  convert hmap using 1
  ext e
  exact (coefficient_digit p s (f e) l hl).symm

theorem filtered_digit_linear_coordinate (X : Type*) (c : ℕ) (hc : 0 < c)
    {n : ℕ} (b : Cube (Algebra (ZMod (p ^ s)) X c) n)
    (hb : Filtered (fun j => (weightedHigh (ZMod (p ^ s)) X c p j).toAddSubgroup) 0 b)
    (φ : Algebra (ZMod (p ^ s)) X c →ₗ[ZMod (p ^ s)] ZMod (p ^ s))
    (l : ℕ) (hl : l < s) :
    Filtered (fun j => if j ≤ c * p ^ l then ⊤ else (⊥ : AddSubgroup (ZMod p))) 0
      (fun e => ((φ (b e)).val / p ^ l % p : ℕ)) := by
  apply filtered_digit p s hc (fun e => φ (b e)) _ l hl
  exact hb.map φ.toAddMonoidHom fun j a ha =>
    weightedHigh_linear_coordinate_mem (ZMod (p ^ s)) X c p j φ ha

end

end Plotkin.DigitExponential
