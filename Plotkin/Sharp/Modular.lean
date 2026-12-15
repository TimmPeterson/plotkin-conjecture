import Plotkin.Sharp.Derivation
import Plotkin.MultipleIdeal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The sum of the Newton components modulo a prime

Work in the quotient of the integral ring by its own multiples of `p`.
All the derivations descend to this quotient.
-/

namespace Plotkin.Sharp

noncomputable section

open Finset

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ)

abbrev Modulo (A : Type*) [Ring A] := A ⧸ multipleIdeal p (⊤ : Ideal A)

variable {A : Type*} [Ring A]

def reduce : A →+* Modulo p A := Ideal.Quotient.mk _

theorem reduce_eq_zero {a : A} : reduce p a = 0 ↔ ∃ z, a = p • z := by
  rw [reduce, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨z, _, h⟩
    exact ⟨z, h.symm⟩
  · rintro ⟨z, h⟩
    exact ⟨z, Submodule.mem_top, h.symm⟩

theorem reduce_char : (p : Modulo p A) = 0 := by
  rw [← map_natCast (reduce p : A →+* _), reduce_eq_zero]
  exact ⟨1, by rw [nsmul_eq_mul, mul_one]⟩

def reduceEnd (D : Module.End ℤ A) : Module.End ℤ (Modulo p A) :=
  let I := multipleIdeal p (⊤ : Ideal A)
  (QuotientAddGroup.map I.toAddSubgroup I.toAddSubgroup D.toAddMonoidHom (by
    rintro a ⟨z, _, rfl⟩
    exact ⟨D z, Submodule.mem_top, (map_nsmul D p z).symm⟩)).toIntLinearMap

theorem reduceEnd_apply (D : Module.End ℤ A) (a : A) :
    reduceEnd p D (reduce p a) = reduce p (D a) := rfl

theorem reduceEnd_pow (D : Module.End ℤ A) (a : A) (k : ℕ) :
    (reduceEnd p D ^ k) (reduce p a) = reduce p ((D ^ k) a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, reduceEnd_apply, pow_succ', Module.End.mul_apply]

theorem reduce_bell (D : Module.End ℤ A) (a : A) (k : ℕ) :
    reduce p (bell D a k) = bell (reduceEnd p D) (reduce p a) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bell_succ, bell_succ, map_add, map_mul, ← ih, reduceEnd_apply]

theorem reduce_leibniz (D : Module.End ℤ A) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (x y : Modulo p A) :
    reduceEnd p D (x * y) = reduceEnd p D x * y + x * reduceEnd p D y := by
  have hs : Function.Surjective (reduce p : A →+* _) := Ideal.Quotient.mk_surjective
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  rw [← map_mul, reduceEnd_apply, reduceEnd_apply, reduceEnd_apply, hD, map_add, map_mul, map_mul]

theorem reduce_central {u : A} (h : ∀ a, ∃ z, u * a - a * u = p • z)
    (x : Modulo p A) : Commute (reduce p u) x := by
  have hs : Function.Surjective (reduce p : A →+* _) := Ideal.Quotient.mk_surjective
  obtain ⟨x, rfl⟩ := hs x
  have he := (reduce_eq_zero p).mpr (h x)
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at he
  exact he

theorem sum_bell_congruence (hp : p.Prime) (s : ℕ) {ι : Type*}
    (t : Finset ι) (n : ι → ℤ) (D : ι → Module.End ℤ A)
    (hD : ∀ i a b, D i (a * b) = D i a * b + a * D i b)
    (u : ι → A) (hu : ∀ i a, ∃ z, u i * a - a * u i = p • z)
    (hlast : ∃ w, (∑ i ∈ t, n i • ((D i) ^ (p ^ (s + 1) - 1)) (u i)) = p • w) :
    ∃ z, (∑ i ∈ t, n i • bell (D i) (u i) (p ^ (s + 1))) -
       (∑ i ∈ t, n i • bell (D i) (u i) (p ^ s)) ^ p = p • z := by
  have hd i := reduce_leibniz p (D i) (hD i)
  have hc i := reduce_central p (hu i)
  have hr i := bell_prime_pow _ (hd i) hp (reduce_char p) s _ (hc i)
  have h := (reduce_eq_zero p).mpr hlast
  rw [← reduce_eq_zero, map_sub, map_pow, sub_eq_zero, map_sum, map_sum]
  simp only [map_zsmul, reduce_bell]
  rw [central_sum_pow hp (reduce_char p) _ _ _ (fun i _ => bell_center _ (hd i) (hc i) _)]
  simp only [hr, smul_add, Finset.sum_add_distrib, reduceEnd_pow]
  simp only [map_sum, map_zsmul] at h
  rw [h, add_zero]

end

end Plotkin.Sharp
