import Plotkin.MultipleIdeal
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Saturating a lattice or ideal away from a fixed prime -/

namespace Plotkin

variable {M : Type*} [AddCommGroup M]

def primeSaturation (p : ℕ) (K : Submodule ℤ M) : Submodule ℤ M where
  carrier := {a | ∃ q : ℕ, q.Coprime p ∧ q • a ∈ K}
  zero_mem' := ⟨1, Nat.coprime_one_left p, by simp⟩
  add_mem' := by
    rintro a b ⟨q, hq, ha⟩ ⟨r, hr, hb⟩
    refine ⟨q * r, hq.mul_left hr, ?_⟩
    rw [nsmul_add]
    apply K.add_mem
    · rw [mul_nsmul]
      exact K.toAddSubgroup.nsmul_mem ha r
    · rw [Nat.mul_comm, mul_nsmul]
      exact K.toAddSubgroup.nsmul_mem hb q
  smul_mem' := by
    rintro z a ⟨q, hq, ha⟩
    refine ⟨q, hq, ?_⟩
    rw [smul_comm]
    exact K.smul_mem z ha

theorem le_primeSaturation (p : ℕ) (K : Submodule ℤ M) : K ≤ primeSaturation p K := by
  intro a ha
  exact ⟨1, Nat.coprime_one_left p, by simpa only [one_nsmul] using ha⟩

theorem primeSaturation_of_nsmul_mem (p : ℕ) (K : Submodule ℤ M) (q : ℕ) (hq : q.Coprime p)
    {a : M} (ha : q • a ∈ primeSaturation p K) : a ∈ primeSaturation p K := by
  obtain ⟨r, hr, h⟩ := ha
  exact ⟨q * r, hq.mul_left hr, by simpa only [mul_nsmul] using h⟩

theorem primeSaturation_idem (p : ℕ) (K : Submodule ℤ M) :
    primeSaturation p (primeSaturation p K) = primeSaturation p K := by
  apply le_antisymm _ (le_primeSaturation p _)
  rintro a ⟨q, hq, ha⟩
  exact primeSaturation_of_nsmul_mem p K q hq ha

variable {A : Type*} [Ring A]

def primeSaturationIdeal (p : ℕ) (I : Ideal A) : Ideal A where
  carrier := primeSaturation p (I.restrictScalars ℤ)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' := by
    rintro a b ⟨q, hq, hb⟩
    refine ⟨q, hq, ?_⟩
    change q • (a * b) ∈ I
    have he : q • (a * b) = a * (q • b) := (map_nsmul (AddMonoidHom.mulLeft a) q b).symm
    rw [he]
    exact I.mul_mem_left a hb

instance primeSaturationIdeal_isTwoSided (p : ℕ) (I : Ideal A) [I.IsTwoSided] :
    (primeSaturationIdeal p I).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    obtain ⟨q, hq, ha⟩ := ha
    refine ⟨q, hq, ?_⟩
    have he : q • (a * b) = (q • a) * b := (map_nsmul (AddMonoidHom.mulRight b) q a).symm
    change q • (a * b) ∈ I
    rw [he]
    exact Ideal.mul_mem_right b I ha

theorem le_primeSaturationIdeal (p : ℕ) (I : Ideal A) : I ≤ primeSaturationIdeal p I :=
  le_primeSaturation p (I.restrictScalars ℤ)

theorem multiple_primeSaturationIdeal_clear (p m : ℕ) (I : Ideal A) {a : A}
    (ha : a ∈ multipleIdeal m (primeSaturationIdeal p I)) :
    ∃ q : ℕ, q.Coprime p ∧ q • a ∈ multipleIdeal m I := by
  obtain ⟨b, ⟨q, hq, hb⟩, rfl⟩ := ha
  refine ⟨q, hq, ?_⟩
  rw [smul_comm q m b]
  exact nsmul_mem_multipleIdeal m I hb

theorem multiple_primeSaturationIdeal_annihilator (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0)
    (I : Ideal A) {a : A}
    (ha : a ∈ multipleIdeal (p ^ padicValNat p k) (primeSaturationIdeal p I)) :
    ∃ q : ℕ, q.Coprime p ∧ q • a ∈ multipleIdeal k I := by
  obtain ⟨q, hq, z, hz, he⟩ := multiple_primeSaturationIdeal_clear p (p ^ padicValNat p k) I ha
  have hr : (Nat.divMaxPow k p).Coprime p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt hk)).symm
  refine ⟨q * Nat.divMaxPow k p, hq.mul_left hr, z, hz, ?_⟩
  rw [mul_nsmul, ← he, ← mul_nsmul, Nat.pow_padicValNat_mul_divMaxPow]

end Plotkin
