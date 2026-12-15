import Mathlib.Data.Nat.Choose.Lucas

/-! # Reading a base-p digit by a binomial coefficient -/

namespace Plotkin

variable (p : ℕ) [Fact p.Prime]

theorem choose_prime_pow_modEq (n l : ℕ) :
    n.choose (p ^ l) ≡ n / p ^ l [MOD p] := by
  induction l generalizing n with
  | zero => simp [Nat.ModEq.refl]
  | succ l ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := p ^ (l + 1))
    have hp : 0 < p := (Fact.out : p.Prime).pos
    rw [pow_succ', Nat.mul_mod_right, Nat.choose_zero_right, Nat.mul_div_right _ hp, one_mul] at h
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h.trans (ih (n / p))

theorem choose_prime_pow_cast (n l : ℕ) :
    (n.choose (p ^ l) : ZMod p) = (n / p ^ l : ℕ) :=
  (ZMod.natCast_eq_natCast_iff _ _ p).mpr (choose_prime_pow_modEq p n l)

theorem choose_prime_pow_digit (n l : ℕ) :
    (n.choose (p ^ l) : ZMod p) = ((n / p ^ l) % p : ℕ) := by
  rw [choose_prime_pow_cast, ZMod.natCast_mod]

end Plotkin
