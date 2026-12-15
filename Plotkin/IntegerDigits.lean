import Plotkin.DigitExponential
import Plotkin.IntegralBinomialExpansion

/-! # Digit reading and periodicity for generalized binomial coefficients -/

namespace Plotkin.TruncatedWordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (R : Type*) [CommRing R]

theorem coefficient_generator_pow (c k l : ℕ) (hk : k ≤ c) :
    coefficient R c k ((quotientMap R Unit c (WordAlgebra.generator R Unit ())) ^ l) =
      if l = k then 1 else 0 := by
  classical
  rw [← map_pow, coefficient_quotientMap R c k hk]
  simp only [WordAlgebra.generator, MonoidAlgebra.single_pow, one_pow,
    MonoidAlgebra.single_apply, (WordAlgebra.generator_pow_injective Unit ()).eq_iff]

theorem coefficient_generatorUnit_zpow (c k : ℕ) (hk : k ≤ c) (z : ℤ) :
    coefficient R c k (((generatorUnit R Unit c ()) ^ z : (Algebra R Unit c)ˣ) : Algebra R Unit c) =
      ((Ring.choose z k : ℤ) : R) := by
  classical
  have hu : ((generatorUnit R Unit c () : Algebra R Unit c) - 1) ^ (c + 1) = 0 := by
    rw [coe_generatorUnit, add_sub_cancel_left]
    have h := Ideal.pow_mem_pow
      (Ideal.mem_map_of_mem (quotientMap R Unit c).toRingHom (WordAlgebra.generator_mem R Unit ()))
      (c + 1)
    change (quotientMap R Unit c (WordAlgebra.generator R Unit ())) ^ (c + 1) ∈
      degreeIdeal R Unit c 1 ^ (c + 1) at h
    rw [degreeIdeal_pow_eq_bot, Submodule.mem_bot] at h
    exact h
  rw [unit_zpow_eq_binomialSum _ c hu, binomialSum, map_sum]
  simp only [map_zsmul, coe_generatorUnit, add_sub_cancel_left,
    coefficient_generator_pow R c k _ hk]
  simp only [smul_ite, zsmul_one, smul_zero]
  exact Finset.sum_ite_eq' (Finset.range (c + 1)) k (fun l => ((Ring.choose z l : ℤ) : R))
    |>.trans (if_pos (Finset.mem_range.mpr (by omega)))

end

end Plotkin.TruncatedWordAlgebra

namespace Plotkin.DigitExponential

noncomputable section

open TruncatedWordAlgebra

variable (p : ℕ) [Fact p.Prime] (s : ℕ)

theorem coefficient_intCast (z : ℤ) (k : ℕ) (hk : k < p ^ s) :
    coefficient (ZMod p) (p ^ s - 1) k
      ((exponential p s (z : ZMod (p ^ s))).toMul : Target p s) = ((Ring.choose z k : ℤ) : ZMod p) := by
  rw [exponential, cyclicExponential_intCast, unit, coefficient_generatorUnit_zpow]
  omega

theorem choose_cast_eq_of_intCast_eq {x y : ℤ} (h : (x : ZMod (p ^ s)) = (y : ZMod (p ^ s)))
    (k : ℕ) (hk : k < p ^ s) : ((Ring.choose x k : ℤ) : ZMod p) = ((Ring.choose y k : ℤ) : ZMod p) := by
  rw [← coefficient_intCast p s x k hk, ← coefficient_intCast p s y k hk, h]

theorem choose_prime_pow_int_digit (x : ℤ) (l : ℕ) (hl : l < s) :
    ((Ring.choose x (p ^ l) : ℤ) : ZMod p) =
      ((((x : ZMod (p ^ s)).val / p ^ l) % p : ℕ) : ZMod p) := by
  rw [← coefficient_intCast p s x (p ^ l) (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hl)]
  exact coefficient_digit p s _ l hl

end

end Plotkin.DigitExponential
