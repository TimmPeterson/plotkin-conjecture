import Plotkin.WeightedTruncation

/-! # Weighted divisibility of individual and arbitrary linear coordinates -/

namespace Plotkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (R : Type*) [CommRing R]

def scalarWeight (p i j : ℕ) : Submodule R R :=
  Submodule.span R {r | ∃ k : ℕ, j ≤ i * p ^ k ∧ r = (p : R) ^ k}

theorem pow_mem_scalarWeight (p i j k : ℕ) (h : j ≤ i * p ^ k) :
    (p : R) ^ k ∈ scalarWeight R p i j := Submodule.subset_span ⟨k, h, rfl⟩

namespace WordAlgebra

variable (X : Type*)

theorem weightedHigh_coefficient_mem (p i j : ℕ) (u : FreeMonoid X)
    (hu : u.toList.length ≤ i) {P : Algebra R X} (hP : P ∈ weightedHigh R X p j) :
    P u ∈ scalarWeight R p i j := by
  classical
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨v, k, hk, rfl⟩ := hP
    by_cases huv : u = v
    · subst v
      change Finsupp.single u ((p : R) ^ k) u ∈ _
      rw [Finsupp.single_eq_same]
      exact pow_mem_scalarWeight R p i j k (hk.trans (Nat.mul_le_mul_right _ hu))
    · change Finsupp.single v ((p : R) ^ k) u ∈ _
      rw [Finsupp.single_eq_of_ne huv]
      exact Submodule.zero_mem _
  | zero => exact Submodule.zero_mem _
  | add P Q _ _ hP hQ => exact Submodule.add_mem _ hP hQ
  | smul r P _ hP => exact Submodule.smul_mem _ r hP

end WordAlgebra

namespace TruncatedWordAlgebra

variable (X : Type*)

theorem weightedHigh_coefficient_mem (p i j : ℕ) (u : FreeMonoid X)
    (hu : u.toList.length ≤ i) {c : ℕ} {a : Algebra R X c} (ha : a ∈ weightedHigh R X c p j) :
    representative R X c a u ∈ scalarWeight R p i j :=
  WordAlgebra.weightedHigh_coefficient_mem R X p i j u hu (representative_mem_weightedHigh R X ha)

theorem weightedHigh_linear_coordinate_mem (c p j : ℕ) (φ : Algebra R X c →ₗ[R] R)
    {a : Algebra R X c} (ha : a ∈ weightedHigh R X c p j) :
    φ a ∈ scalarWeight R p c j := by
  obtain ⟨P, hP, rfl⟩ := (mem_weightedHigh R X c p j a).mp ha
  clear ha
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨u, k, hk, rfl⟩ := hP
    by_cases hu : u.toList.length ≤ c
    · have hpow := pow_mem_scalarWeight R p c j k (hk.trans (Nat.mul_le_mul_right _ hu))
      have he : MonoidAlgebra.single u ((p : R) ^ k) =
          (p : R) ^ k • MonoidAlgebra.single u (1 : R) := by simp
      rw [he, map_smul, map_smul]
      rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
      exact Submodule.smul_mem _ _ hpow
    · rw [quotient_single_eq_zero R X c u _ (by omega), map_zero]
      exact Submodule.zero_mem _
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add P Q _ _ hP hQ => rw [map_add, map_add]; exact Submodule.add_mem _ hP hQ
  | smul r P _ hP => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r hP

end TruncatedWordAlgebra

end

end Plotkin
