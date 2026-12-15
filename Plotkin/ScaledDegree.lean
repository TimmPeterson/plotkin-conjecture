import Plotkin.OneVariableCoefficients
import Mathlib.Algebra.Order.Floor.Div

/-! # Rescaling the word-degree filtration by a positive integer -/

namespace Plotkin.TruncatedWordAlgebra

noncomputable section

variable (R X : Type*) [CommRing R]

def scaledDegree (c i j : ℕ) : Ideal (Algebra R X c) := degreeIdeal R X c (j ⌈/⌉ i)

instance scaledDegree_isTwoSided (c i j : ℕ) : (scaledDegree R X c i j).IsTwoSided :=
  degreeIdeal_isTwoSided R X c (j ⌈/⌉ i)

theorem scaledDegree_antitone (c i : ℕ) (hi : 0 < i) : Antitone (scaledDegree R X c i) :=
  fun _ _ h => degreeIdeal_antitone R X c ((gc_mul_ceilDiv hi).monotone_l h)

theorem one_mem_scaledDegree (c i : ℕ) : (1 : Algebra R X c) ∈ scaledDegree R X c i 0 := by
  simpa only [scaledDegree, zero_ceilDiv] using mem_degreeIdeal_zero R X c 1

theorem mul_mem_scaledDegree (i : ℕ) (hi : 0 < i) {c j k : ℕ} {a b : Algebra R X c}
    (ha : a ∈ scaledDegree R X c i j) (hb : b ∈ scaledDegree R X c i k) :
    a * b ∈ scaledDegree R X c i (j + k) := by
  have h : (j + k) ⌈/⌉ i ≤ (j ⌈/⌉ i) + (k ⌈/⌉ i) := by
    apply (ceilDiv_le_iff_le_mul hi).mpr
    rw [Nat.mul_add]
    exact Nat.add_le_add (le_smul_ceilDiv hi) (le_smul_ceilDiv hi)
  exact degreeIdeal_antitone R X c h (mul_mem_degreeIdeal R X ha hb)

theorem coefficient_eq_zero_of_mem_degreeIdeal {c k n : ℕ} {a : Algebra R Unit c}
    (ha : a ∈ degreeIdeal R Unit c n) (hk : k < n) : coefficient R c k a = 0 := by
  obtain ⟨P, hP, rfl⟩ := (mem_degreeIdeal R Unit c n a).mp ha
  change WordAlgebra.lowPart R Unit c P (FreeMonoid.of () ^ k) = 0
  apply (WordAlgebra.mem_high_iff_coeff R Unit n _).mp
    (WordAlgebra.lowPart_mem_high R Unit hP)
  simpa only [WordAlgebra.length_generator_pow] using hk

theorem coefficient_eq_zero_of_mem_scaledDegree {c i j k : ℕ} (hi : 0 < i)
    {a : Algebra R Unit c} (ha : a ∈ scaledDegree R Unit c i j) (hk : i * k < j) :
    coefficient R c k a = 0 := by
  apply coefficient_eq_zero_of_mem_degreeIdeal R ha
  by_contra hn
  have h := (ceilDiv_le_iff_le_mul hi).mp (Nat.le_of_not_gt hn)
  omega

end

end Plotkin.TruncatedWordAlgebra
