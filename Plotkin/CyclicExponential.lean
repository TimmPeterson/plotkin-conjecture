import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The finite exponential from additive residues to unipotent units -/

namespace Plotkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Ring A]

def unitPowerAddHom (u : Aˣ) : ℤ →+ Additive Aˣ where
  toFun z := Additive.ofMul (u ^ z)
  map_zero' := by simp
  map_add' a b := by simp only [zpow_add, ofMul_mul]

def cyclicExponential (n : ℕ) (u : Aˣ) (hu : u ^ n = 1) : ZMod n →+ Additive Aˣ :=
  ZMod.lift n ⟨unitPowerAddHom u, by change Additive.ofMul (u ^ (n : ℤ)) = 0; simp [hu]⟩

@[simp]
theorem cyclicExponential_intCast (n : ℕ) (u : Aˣ) (hu : u ^ n = 1) (z : ℤ) :
    (cyclicExponential n u hu (z : ZMod n)).toMul = u ^ z := by
  simp [cyclicExponential, unitPowerAddHom]

@[simp]
theorem cyclicExponential_natCast (n : ℕ) (u : Aˣ) (hu : u ^ n = 1) (k : ℕ) :
    (cyclicExponential n u hu (k : ZMod n)).toMul = u ^ k := by
  simpa only [Int.cast_natCast, zpow_natCast] using cyclicExponential_intCast n u hu (k : ℤ)

theorem cyclicExponential_add (n : ℕ) (u : Aˣ) (hu : u ^ n = 1) (a b : ZMod n) :
    (cyclicExponential n u hu (a + b)).toMul =
      (cyclicExponential n u hu a).toMul * (cyclicExponential n u hu b).toMul :=
  congrArg Additive.toMul (map_add (cyclicExponential n u hu) a b)

theorem unit_zpow_sub_one_mem_ideal (I : Ideal A) [I.IsTwoSided] (u : Aˣ)
    (hu : (u : A) - 1 ∈ I) (z : ℤ) : ((u ^ z : Aˣ) : A) - 1 ∈ I := by
  let φ : Aˣ →* (A ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom
  have he : φ u = 1 := by
    apply Units.ext
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem (I := I) (u : A)).mpr hu
  apply (Ideal.Quotient.mk_eq_one_iff_sub_mem (I := I) _).mp
  change ((φ (u ^ z) : (A ⧸ I)ˣ) : A ⧸ I) = 1
  rw [map_zpow, he, one_zpow]
  rfl

theorem cyclicExponential_sub_one_mem (I : Ideal A) [I.IsTwoSided]
    (n : ℕ) (u : Aˣ) (hu : u ^ n = 1) (hI : (u : A) - 1 ∈ I) (a : ZMod n) :
    ((cyclicExponential n u hu a).toMul : A) - 1 ∈ I := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
  rw [cyclicExponential_intCast]
  exact unit_zpow_sub_one_mem_ideal I u hI z

theorem unit_prime_power_sub_one (p l : ℕ) [Fact p.Prime] [CharP A p] (u : Aˣ) :
    ((u ^ (p ^ l) : Aˣ) : A) - 1 = ((u : A) - 1) ^ (p ^ l) := by
  have h := add_pow_char_pow_of_commute p l (Commute.one_left ((u : A) - 1))
  have he : 1 + ((u : A) - 1) = (u : A) := by abel
  rw [he, one_pow] at h
  change (u : A) ^ (p ^ l) - 1 = _
  rw [h, add_sub_cancel_left]

theorem unit_prime_power_eq_one (p s : ℕ) [Fact p.Prime] [CharP A p] (u : Aˣ)
    (hu : ((u : A) - 1) ^ (p ^ s) = 0) : u ^ (p ^ s) = 1 := by
  apply Units.ext
  apply sub_eq_zero.mp
  change ((u ^ (p ^ s) : Aˣ) : A) - 1 = 0
  rw [unit_prime_power_sub_one p s, hu]

theorem cyclicExponential_prime_smul_sub_one_mem (I : Ideal A) [I.IsTwoSided]
    (p l n : ℕ) [Fact p.Prime] [CharP A p]
    (u : Aˣ) (hu : u ^ n = 1) (hI : (u : A) - 1 ∈ I) (a : ZMod n) :
    ((cyclicExponential n u hu (p ^ l • a)).toMul : A) - 1 ∈ I ^ (p ^ l) := by
  have he : (cyclicExponential n u hu (p ^ l • a)).toMul =
      (cyclicExponential n u hu a).toMul ^ (p ^ l) :=
    congrArg Additive.toMul (map_nsmul (cyclicExponential n u hu) (p ^ l) a)
  rw [he, unit_prime_power_sub_one p l]
  exact Ideal.pow_mem_pow (cyclicExponential_sub_one_mem I n u hu hI a) (p ^ l)

end

end Plotkin
