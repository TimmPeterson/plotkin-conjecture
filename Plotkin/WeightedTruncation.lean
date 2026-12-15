import Plotkin.WeightedWordFiltration

/-! # The finite weighted filtration after coefficient and word truncation -/

namespace Plotkin.TruncatedWordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (R X : Type*) [CommRing R]

def weightedHigh (c p j : ℕ) : Submodule R (Algebra R X c) :=
  (WordAlgebra.weightedHigh R X p j).map (quotientMap R X c).toLinearMap

theorem mem_weightedHigh (c p j : ℕ) (a : Algebra R X c) :
    a ∈ weightedHigh R X c p j ↔
      ∃ P ∈ WordAlgebra.weightedHigh R X p j, quotientMap R X c P = a := Submodule.mem_map

theorem single_mem_weightedHigh (c p j k : ℕ) (u : FreeMonoid X)
    (h : j ≤ u.toList.length * p ^ k) :
    quotientMap R X c (MonoidAlgebra.single u ((p : R) ^ k)) ∈ weightedHigh R X c p j :=
  Submodule.mem_map_of_mem (Submodule.subset_span ⟨u, k, h, rfl⟩)

theorem weightedHigh_antitone (c p : ℕ) : Antitone (weightedHigh R X c p) :=
  fun _ _ h => Submodule.map_mono (WordAlgebra.weightedHigh_antitone R X p h)

theorem weightedHigh_zero (c p : ℕ) : weightedHigh R X c p 0 = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X c a
  apply Submodule.mem_map_of_mem
  rw [WordAlgebra.weightedHigh_zero]
  trivial

theorem mem_weightedHigh_one_iff (c p : ℕ) (a : Algebra R X c) :
    a ∈ weightedHigh R X c p 1 ↔ a ∈ degreeIdeal R X c 1 := by
  rw [mem_weightedHigh, WordAlgebra.weightedHigh_one, mem_degreeIdeal]

theorem mul_mem_weightedHigh (p : ℕ) (hp : 0 < p) {c i j : ℕ} {a b : Algebra R X c}
    (ha : a ∈ weightedHigh R X c p i) (hb : b ∈ weightedHigh R X c p j) :
    a * b ∈ weightedHigh R X c p (i + j) := by
  obtain ⟨P, hP, rfl⟩ := (mem_weightedHigh R X c p i a).mp ha
  obtain ⟨Q, hQ, rfl⟩ := (mem_weightedHigh R X c p j b).mp hb
  rw [← map_mul]
  exact Submodule.mem_map_of_mem (WordAlgebra.mul_mem_weightedHigh R X p hp hP hQ)

theorem prime_smul_mem_weightedHigh (c p j : ℕ) {a : Algebra R X c}
    (ha : a ∈ weightedHigh R X c p j) : (p : R) • a ∈ weightedHigh R X c p (p * j) := by
  obtain ⟨P, hP, rfl⟩ := (mem_weightedHigh R X c p j a).mp ha
  rw [← map_smul]
  exact Submodule.mem_map_of_mem (WordAlgebra.prime_smul_mem_weightedHigh R X p j hP)

theorem representative_mem_weightedHigh {c p j : ℕ} {a : Algebra R X c}
    (ha : a ∈ weightedHigh R X c p j) :
    representative R X c a ∈ WordAlgebra.weightedHigh R X p j := by
  obtain ⟨P, hP, rfl⟩ := (mem_weightedHigh R X c p j a).mp ha
  exact WordAlgebra.lowPart_mem_weightedHigh R X c p j hP

theorem weightedHigh_coeff_dvd (p : ℕ) (hp : 0 < p) (j : ℕ)
    (u : FreeMonoid X) (k : ℕ) (hk : 0 < k) (hweight : u.toList.length * p ^ (k - 1) < j)
    {c : ℕ} {a : Algebra R X c} (ha : a ∈ weightedHigh R X c p j) :
    (p : R) ^ k ∣ representative R X c a u :=
  WordAlgebra.weightedHigh_coeff_dvd R X p hp j u k hk hweight
    (representative_mem_weightedHigh R X ha)

theorem prime_smul_mem_weightedHigh_succ (c p j : ℕ) (hp : 2 ≤ p) (hj : 0 < j)
    {a : Algebra R X c} (ha : a ∈ weightedHigh R X c p j) :
    (p : R) • a ∈ weightedHigh R X c p (j + 1) := by
  apply weightedHigh_antitone R X c p _ (prime_smul_mem_weightedHigh R X c p j ha)
  have h := Nat.mul_le_mul_right j hp
  omega

theorem quotient_single_eq_zero (c : ℕ) (u : FreeMonoid X) (r : R)
    (hu : c < u.toList.length) : quotientMap R X c (MonoidAlgebra.single u r) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (WordAlgebra.mem_high R X (c + 1) _).mpr
  intro v hv
  have hv' : v = u := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
  subst v
  omega

theorem weightedHigh_top_eq_bot (c p s : ℕ) (hp : 0 < p) (hs : 0 < s)
    (hps : (p : R) ^ s = 0) : weightedHigh R X c p (c * p ^ (s - 1) + 1) = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨P, hP, rfl⟩ := (mem_weightedHigh R X c p _ a).mp ha
  clear ha
  change quotientMap R X c P = 0
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨u, k, hk, rfl⟩ := hP
    by_cases hsk : s ≤ k
    · rw [pow_eq_zero_of_le hsk hps, MonoidAlgebra.single_zero, map_zero]
    · apply quotient_single_eq_zero R X
      by_contra hu
      have hlen : u.toList.length ≤ c := by omega
      have hpow : p ^ k ≤ p ^ (s - 1) := Nat.pow_le_pow_right hp (by omega)
      have hbound := Nat.mul_le_mul hlen hpow
      omega
  | zero => exact map_zero _
  | add P Q _ _ hP hQ => rw [map_add, hP, hQ, zero_add]
  | smul r P _ hP => rw [map_smul, hP, smul_zero]

end

end Plotkin.TruncatedWordAlgebra
