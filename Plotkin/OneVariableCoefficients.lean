import Plotkin.TruncatedConstants
import Mathlib.Data.Nat.Choose.Sum

/-! # Binomial coefficients in the one-variable truncated word algebra -/

namespace Plotkin.WordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (R X : Type*) [CommRing R]

theorem length_generator_pow (x : X) (n : ℕ) :
    (FreeMonoid.of x ^ n).toList.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of, ih]
    rfl

theorem generator_pow_injective (x : X) : Function.Injective (fun n : ℕ => FreeMonoid.of x ^ n) := by
  intro m n h
  have he := congrArg (fun u : FreeMonoid X => u.toList.length) h
  simpa only [length_generator_pow] using he

theorem coefficient_one_add_generator_pow (x : X) (n k : ℕ) :
    ((1 + generator R X x) ^ n) (FreeMonoid.of x ^ k) = (n.choose k : R) := by
  classical
  rw [add_comm 1, (Commute.one_right (generator R X x)).add_pow]
  simp only [one_pow, mul_one, generator, MonoidAlgebra.single_pow, one_pow,
    MonoidAlgebra.natCast_def, MonoidAlgebra.single_mul_single, mul_one, one_mul]
  change (∑ m ∈ Finset.range (n + 1), Finsupp.single (FreeMonoid.of x ^ m) (n.choose m : R))
    (FreeMonoid.of x ^ k) = _
  rw [Finsupp.finset_sum_apply]
  simp only [MonoidAlgebra.single_apply, (generator_pow_injective X x).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · have hkn : n < k := by simpa only [Finset.mem_range, not_lt] using hk
    rw [Nat.choose_eq_zero_of_lt hkn, Nat.cast_zero]

end

end Plotkin.WordAlgebra

namespace Plotkin.TruncatedWordAlgebra

noncomputable section

variable (R : Type*) [CommRing R]

def coefficient (c k : ℕ) : Algebra R Unit c →ₗ[R] R :=
  (Finsupp.lapply (FreeMonoid.of () ^ k)).comp (representative R Unit c)

theorem coefficient_quotientMap (c k : ℕ) (hk : k ≤ c) (P : WordAlgebra.Algebra R Unit) :
    coefficient R c k (quotientMap R Unit c P) = P (FreeMonoid.of () ^ k) := by
  change WordAlgebra.lowPart R Unit c P (FreeMonoid.of () ^ k) = _
  rw [WordAlgebra.lowPart_apply, WordAlgebra.length_generator_pow, if_pos hk]

theorem coefficient_generatorUnit_pow (c n k : ℕ) (hk : k ≤ c) :
    coefficient R c k (((generatorUnit R Unit c ()) ^ n : (Algebra R Unit c)ˣ) : Algebra R Unit c) =
      (n.choose k : R) := by
  have he : (((generatorUnit R Unit c ()) ^ n : (Algebra R Unit c)ˣ) : Algebra R Unit c) =
      quotientMap R Unit c ((1 + WordAlgebra.generator R Unit ()) ^ n) := by
    simp only [Units.val_pow_eq_pow_val, coe_generatorUnit, map_pow, map_add, map_one]
  rw [he, coefficient_quotientMap R c k hk]
  exact WordAlgebra.coefficient_one_add_generator_pow R Unit () n k

end

end Plotkin.TruncatedWordAlgebra
