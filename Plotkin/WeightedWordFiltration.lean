import Plotkin.TruncatedWordAlgebra
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # The multiplicative word-length and p-divisibility filtration -/

namespace Plotkin.WordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (R X : Type*) [CommRing R]

def weightedHigh (p j : ℕ) : Submodule R (Algebra R X) :=
  Submodule.span R {P | ∃ u : FreeMonoid X, ∃ k : ℕ,
    j ≤ u.toList.length * p ^ k ∧ P = MonoidAlgebra.single u ((p : R) ^ k)}

theorem single_mem_weightedHigh (p j : ℕ) (u : FreeMonoid X) (k : ℕ)
    (h : j ≤ u.toList.length * p ^ k) :
    MonoidAlgebra.single u ((p : R) ^ k) ∈ weightedHigh R X p j :=
  Submodule.subset_span ⟨u, k, h, rfl⟩

theorem weightedHigh_antitone (p : ℕ) : Antitone (weightedHigh R X p) := by
  intro i j hij
  apply Submodule.span_mono
  rintro P ⟨u, k, h, rfl⟩
  exact ⟨u, k, hij.trans h, rfl⟩

theorem weightedHigh_zero (p : ℕ) : weightedHigh R X p 0 = ⊤ := by
  apply top_unique
  intro P _
  rw [← MonoidAlgebra.sum_single P]
  change (∑ u ∈ P.support, MonoidAlgebra.single u (P u)) ∈ _
  apply Submodule.sum_mem
  intro u _
  have h := (weightedHigh R X p 0).smul_mem (P u)
    (single_mem_weightedHigh R X p 0 u 0 (Nat.zero_le _))
  simpa only [pow_zero, MonoidAlgebra.smul_single, smul_eq_mul, mul_one] using h

theorem weightedHigh_one (p : ℕ) : weightedHigh R X p 1 = high R X 1 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro P ⟨u, k, h, rfl⟩
    apply (mem_high R X 1 _).mpr
    intro v hv
    have hv' : v = u := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
    subst v
    by_contra hn
    have hu : u.toList.length = 0 := by omega
    simp only [hu, zero_mul] at h
    omega
  · rw [high, Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro P ⟨u, hu, rfl⟩
    simpa only [pow_zero] using single_mem_weightedHigh R X p 1 u 0 (by simpa using hu)

theorem weighted_degree_mul (p : ℕ) (hp : 0 < p) (a b k l : ℕ) :
    a * p ^ k + b * p ^ l ≤ (a + b) * p ^ (k + l) := by
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left a (Nat.pow_le_pow_right hp (Nat.le_add_right k l)))
    (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hp (Nat.le_add_left l k)))

theorem mul_mem_weightedHigh (p : ℕ) (hp : 0 < p) {i j : ℕ} {P Q : Algebra R X}
    (hP : P ∈ weightedHigh R X p i) (hQ : Q ∈ weightedHigh R X p j) :
    P * Q ∈ weightedHigh R X p (i + j) := by
  induction hP using Submodule.span_induction generalizing Q with
  | mem P hP =>
    obtain ⟨u, k, hk, rfl⟩ := hP
    induction hQ using Submodule.span_induction with
    | mem Q hQ =>
      obtain ⟨v, l, hl, rfl⟩ := hQ
      rw [MonoidAlgebra.single_mul_single, ← pow_add]
      apply single_mem_weightedHigh
      simp only [FreeMonoid.toList_mul, List.length_append]
      exact (Nat.add_le_add hk hl).trans (weighted_degree_mul p hp _ _ k l)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add Q Q' _ _ hQ hQ' => rw [mul_add]; exact Submodule.add_mem _ hQ hQ'
    | smul r Q _ hQ => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ r hQ
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add P P' _ _ hP hP' => rw [add_mul]; exact Submodule.add_mem _ (hP hQ) (hP' hQ)
  | smul r P _ hP => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ r (hP hQ)

theorem prime_smul_mem_weightedHigh (p j : ℕ) {P : Algebra R X}
    (hP : P ∈ weightedHigh R X p j) : (p : R) • P ∈ weightedHigh R X p (p * j) := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨u, k, hk, rfl⟩ := hP
    rw [MonoidAlgebra.smul_single, smul_eq_mul, ← pow_succ']
    apply single_mem_weightedHigh
    simpa only [pow_succ', Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_left p hk
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add P Q _ _ hP hQ => rw [smul_add]; exact Submodule.add_mem _ hP hQ
  | smul r P _ hP => rw [smul_comm (p : R) r]; exact Submodule.smul_mem _ r hP

theorem weightedHigh_coeff_dvd (p : ℕ) (hp : 0 < p) (j : ℕ)
    (u : FreeMonoid X) (k : ℕ) (hk : 0 < k) (hweight : u.toList.length * p ^ (k - 1) < j)
    {P : Algebra R X} (hP : P ∈ weightedHigh R X p j) : (p : R) ^ k ∣ P u := by
  classical
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨v, l, hl, rfl⟩ := hP
    by_cases huv : u = v
    · subst v
      change (p : R) ^ k ∣ Finsupp.single u ((p : R) ^ l) u
      rw [Finsupp.single_eq_same]
      apply pow_dvd_pow
      by_contra hkl
      have hpow : p ^ l ≤ p ^ (k - 1) := Nat.pow_le_pow_right hp (by omega)
      have hmul := Nat.mul_le_mul_left u.toList.length hpow
      omega
    · change (p : R) ^ k ∣ Finsupp.single v ((p : R) ^ l) u
      rw [Finsupp.single_eq_of_ne huv]
      exact dvd_zero _
  | zero => exact dvd_zero _
  | add P Q _ _ hP hQ => exact dvd_add hP hQ
  | smul r P _ hP => exact dvd_mul_of_dvd_right hP r

theorem lowPart_mem_weightedHigh (c p j : ℕ) {P : Algebra R X}
    (hP : P ∈ weightedHigh R X p j) : lowPart R X c P ∈ weightedHigh R X p j := by
  classical
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨u, k, hk, rfl⟩ := hP
    change Finsupp.filter (fun v => v.toList.length ≤ c) (Finsupp.single u ((p : R) ^ k)) ∈ _
    by_cases hu : u.toList.length ≤ c
    · rw [Finsupp.filter_single_of_pos (fun v : FreeMonoid X => v.toList.length ≤ c) hu]
      exact single_mem_weightedHigh R X p j u k hk
    · rw [Finsupp.filter_single_of_neg (fun v : FreeMonoid X => v.toList.length ≤ c) hu]
      exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add P Q _ _ hP hQ => rw [map_add]; exact Submodule.add_mem _ hP hQ
  | smul r P _ hP => rw [map_smul]; exact Submodule.smul_mem _ r hP

end

end Plotkin.WordAlgebra
