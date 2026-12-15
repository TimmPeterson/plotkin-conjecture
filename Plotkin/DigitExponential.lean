import Plotkin.CyclicExponential
import Plotkin.BinomialDigits
import Plotkin.OneVariableCoefficients

/-! # A finite exponential whose coefficients read base-p digits -/

namespace Plotkin.DigitExponential

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra

variable (p : ℕ) [Fact p.Prime] (s : ℕ)

abbrev Target := Algebra (ZMod p) Unit (p ^ s - 1)

def unit : (Target p s)ˣ := generatorUnit (ZMod p) Unit (p ^ s - 1) ()

theorem unit_sub_one_mem : (unit p s : Target p s) - 1 ∈
    degreeIdeal (ZMod p) Unit (p ^ s - 1) 1 := by
  rw [unit, coe_generatorUnit, add_sub_cancel_left]
  exact Ideal.mem_map_of_mem _ (WordAlgebra.generator_mem (ZMod p) Unit ())

theorem unit_period : unit p s ^ (p ^ s) = 1 := by
  apply unit_prime_power_eq_one p s
  have h := Ideal.pow_mem_pow (unit_sub_one_mem p s) ((p ^ s - 1) + 1)
  rw [degreeIdeal_pow_eq_bot, Submodule.mem_bot] at h
  have hp : 0 < p ^ s := pow_pos (Fact.out : p.Prime).pos s
  simpa only [Nat.sub_add_cancel hp] using h

def exponential : ZMod (p ^ s) →+ Additive (Target p s)ˣ :=
  cyclicExponential (p ^ s) (unit p s) (unit_period p s)

@[simp]
theorem exponential_natCast (n : ℕ) : (exponential p s (n : ZMod (p ^ s))).toMul = unit p s ^ n :=
  cyclicExponential_natCast _ _ _ n

theorem coefficient_digit (a : ZMod (p ^ s)) (l : ℕ) (hl : l < s) :
    coefficient (ZMod p) (p ^ s - 1) (p ^ l) ((exponential p s a).toMul : Target p s) =
      ((a.val / p ^ l) % p : ℕ) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpow : p ^ l < p ^ s := Nat.pow_lt_pow_right hp hl
  have he : a = (a.val : ZMod (p ^ s)) := by simp
  conv_lhs => rw [he, exponential_natCast]
  rw [unit, coefficient_generatorUnit_pow (ZMod p) _ _ _ (by omega)]
  exact choose_prime_pow_digit p a.val l

theorem digit_natCast (n l : ℕ) (hl : l < s) :
    ((((n : ZMod (p ^ s)).val / p ^ l) % p : ℕ) : ZMod p) = (n / p ^ l : ℕ) := by
  rw [← coefficient_digit p s (n : ZMod (p ^ s)) l hl, exponential_natCast, unit]
  rw [coefficient_generatorUnit_pow]
  · exact choose_prime_pow_cast p n l
  · have h := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hl
    omega

theorem digit_add_prime_smul (a b : ZMod (p ^ s)) (l k : ℕ) (hl : l < s) (hlk : l ≤ k) :
    ((((a + p ^ k • b).val / p ^ l) % p : ℕ) : ZMod p) =
      (((a.val / p ^ l) % p : ℕ) : ZMod p) + (p ^ (k - l) * b.val : ℕ) := by
  have ha : a = (a.val : ZMod (p ^ s)) := by simp
  have hb : b = (b.val : ZMod (p ^ s)) := by simp
  have he : a + p ^ k • b = ((a.val + p ^ k * b.val : ℕ) : ZMod (p ^ s)) := by
    rw [Nat.cast_add, Nat.cast_mul, ← nsmul_eq_mul, ← ha, ← hb]
  rw [he, digit_natCast p s _ l hl, ZMod.natCast_mod]
  have hp : 0 < p ^ l := pow_pos (Fact.out : p.Prime).pos l
  have hpk : p ^ k = p ^ l * p ^ (k - l) := by rw [← pow_add, Nat.add_sub_of_le hlk]
  rw [hpk, Nat.mul_assoc, Nat.add_mul_div_left _ _ hp, Nat.cast_add]

theorem digit_add_same_layer (a b : ZMod (p ^ s)) (l : ℕ) (hl : l < s) :
    ((((a + p ^ l • b).val / p ^ l) % p : ℕ) : ZMod p) =
      (((a.val / p ^ l) % p : ℕ) : ZMod p) + (b.val : ZMod p) := by
  simpa only [Nat.sub_self, pow_zero, one_mul] using digit_add_prime_smul p s a b l l hl le_rfl

theorem digit_add_higher_layer (a b : ZMod (p ^ s)) (l k : ℕ) (hl : l < s) (hlk : l < k) :
    ((((a + p ^ k • b).val / p ^ l) % p : ℕ) : ZMod p) =
      (((a.val / p ^ l) % p : ℕ) : ZMod p) := by
  rw [digit_add_prime_smul p s a b l k hl hlk.le, Nat.cast_mul, Nat.cast_pow,
    ZMod.natCast_self, zero_pow (by omega : k - l ≠ 0), zero_mul, add_zero]

end

end Plotkin.DigitExponential
