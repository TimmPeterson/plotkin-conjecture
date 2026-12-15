import Plotkin.ExponentialPolynomial
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # A uniform denominator for logarithmic differences of relations -/

namespace Plotkin

noncomputable section

variable {A G : Type*} [Ring A] [Algebra ℚ A] [Group G]

theorem exp_truncatedLog_representation (ρ : G →* A) {c : ℕ} (g : G)
    (hg : (ρ g - 1) ^ (c + 1) = 0) :
    IsNilpotent.exp (truncatedLog c (ρ g - 1)) = ρ g := by
  rw [exp_truncatedLog hg]
  abel

theorem exp_neg_truncatedLog_representation (ρ : G →* A) {c : ℕ} (g : G)
    (hg : (ρ g - 1) ^ (c + 1) = 0) :
    IsNilpotent.exp (-truncatedLog c (ρ g - 1)) = ρ g⁻¹ := by
  let u := truncatedLog c (ρ g - 1)
  have hu : IsNilpotent u := isNilpotent_truncatedLog hg
  have he : IsNilpotent.exp u = ρ g := exp_truncatedLog_representation ρ g hg
  calc
    IsNilpotent.exp (-u) = (ρ g⁻¹ * ρ g) * IsNilpotent.exp (-u) := by
      rw [← map_mul, inv_mul_cancel, map_one, one_mul]
    _ = ρ g⁻¹ * (IsNilpotent.exp u * IsNilpotent.exp (-u)) := by rw [he, mul_assoc]
    _ = ρ g⁻¹ := by rw [IsNilpotent.exp_mul_exp_neg_self hu, mul_one]

theorem powers_difference_mem_normal (N : Subgroup G) [N.Normal] {a b : G}
    (hab : a * b⁻¹ ∈ N) (n : ℕ) : a ^ n * (b⁻¹) ^ n ∈ N := by
  let q := QuotientGroup.mk' N
  have he : q a = q b := by
    apply mul_inv_eq_one.mp
    have h : q (a * b⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hab
    simpa only [map_mul, map_inv] using h
  apply (QuotientGroup.eq_one_iff _).mp
  change q (a ^ n * (b⁻¹) ^ n) = 1
  simp [map_mul, map_pow, map_inv, he]

/-- A single denominator, depending only on the nilpotence bound, suffices
for all logarithmic differences coming from a normal subgroup. -/
theorem scaled_log_difference_mem (c : ℕ) (hc : 0 < c) (m : ℕ)
    (hm : ∀ i : Fin (2 * c + 1), ∃ z : ℤ,
      (m : ℚ) * interpolationWeights (2 * c) 1 i = z)
    (ρ : G →* A) (N : Subgroup G) [N.Normal] (S : Subring A)
    (hS : ∀ g ∈ N, ρ g ∈ S) {a b : G} (hab : a * b⁻¹ ∈ N)
    (ha : (ρ a - 1) ^ (c + 1) = 0) (hb : (ρ b - 1) ^ (c + 1) = 0) :
    (m : ℚ) • (truncatedLog c (ρ a - 1) - truncatedLog c (ρ b - 1)) ∈ S := by
  let u := truncatedLog c (ρ a - 1)
  let v := truncatedLog c (ρ b - 1)
  let P := exponentialPolynomial c u * exponentialPolynomial c (-v)
  have hu : u ^ (c + 1) = 0 := truncatedLog_pow_eq_zero ha
  have hv : (-v) ^ (c + 1) = 0 := by
    rw [neg_pow, truncatedLog_pow_eq_zero hb, mul_zero]
  have hd : P.natDegree ≤ 2 * c := by
    exact Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add (natDegree_exponentialPolynomial_le c u)
        (natDegree_exponentialPolynomial_le c (-v))).trans (by omega))
  have hcoeff : P.coeff 1 = u - v := by
    rw [Polynomial.mul_coeff_one, coeff_zero_exponentialPolynomial,
      coeff_zero_exponentialPolynomial, coeff_one_exponentialPolynomial hc,
      coeff_one_exponentialPolynomial hc, one_mul, mul_one, sub_eq_add_neg]
    exact add_comm _ _
  have heval (i : Fin (2 * c + 1)) : P.eval (i.val : A) ∈ S := by
    rw [eval_mul_natCast, eval_exponentialPolynomial_nat hu,
      eval_exponentialPolynomial_nat hv,
      exp_truncatedLog_representation ρ a ha, exp_neg_truncatedLog_representation ρ b hb,
      ← map_pow, ← map_pow, ← map_mul]
    exact hS _ (powers_difference_mem_normal N hab i.val)
  have hmP := polynomial_coeff_mem_of_eval_mem S.toAddSubgroup (2 * c)
    ⟨1, by omega⟩ m hm P hd heval
  simpa only [hcoeff] using hmP

theorem exists_scaled_log_difference_bound (c : ℕ) (hc : 0 < c) :
    ∃ m : ℕ, 0 < m ∧ ∀ (ρ : G →* A) (N : Subgroup G) (_ : N.Normal) (S : Subring A),
      (∀ g ∈ N, ρ g ∈ S) → ∀ a b : G, a * b⁻¹ ∈ N →
      (ρ a - 1) ^ (c + 1) = 0 → (ρ b - 1) ^ (c + 1) = 0 →
      (m : ℚ) • (truncatedLog c (ρ a - 1) - truncatedLog c (ρ b - 1)) ∈ S := by
  obtain ⟨m, hm, hden⟩ := exists_interpolation_denominator (2 * c) 1
  exact ⟨m, hm, fun ρ N _ S hS a b hab ha hb =>
    scaled_log_difference_mem c hc m hden ρ N S hS hab ha hb⟩

section RelationSpan

variable {R : Type*} [CommRing R] [Algebra R ℚ] [Algebra R A] [IsScalarTower R ℚ A]

theorem scaled_log_relationSpan_mem (c : ℕ) (hc : 0 < c) (m : ℕ)
    (hm : ∀ i : Fin (2 * c + 1), ∃ z : ℤ,
      (m : ℚ) * interpolationWeights (2 * c) 1 i = z)
    (ρ : G →* A) (N : Subgroup G) [N.Normal] (S : Subalgebra R A)
    (hS : ∀ g ∈ N, ρ g ∈ S) (hρ : ∀ g, (ρ g - 1) ^ (c + 1) = 0)
    (D : A →ₗ[ℚ] A) (hD : ∀ g, D (ρ g) = truncatedLog c (ρ g - 1))
    {z : A} (hz : z ∈ Submodule.span R
      {w : A | ∃ a b : G, a * b⁻¹ ∈ N ∧ w = ρ a - ρ b}) :
    (m : ℚ) • D z ∈ S := by
  let Dm : A →ₗ[R] A := ((m : ℚ) • D).restrictScalars R
  have hspan : Submodule.span R {w : A | ∃ a b : G, a * b⁻¹ ∈ N ∧ w = ρ a - ρ b} ≤
      S.toSubmodule.comap Dm := by
    apply Submodule.span_le.mpr
    rintro w ⟨a, b, hab, rfl⟩
    change (m : ℚ) • D (ρ a - ρ b) ∈ S
    rw [map_sub, hD a, hD b]
    exact scaled_log_difference_mem c hc m hm ρ N S.toSubring hS hab (hρ a) (hρ b)
  exact hspan hz

/-- Coarse replacement for the first logarithmic estimate in the paper.
The remaining subgroup-span theorem is separate from this ring-theoretic step. -/
theorem representation_mem_of_scaled_relationSpan (c : ℕ) (hc : 0 < c) (m : ℕ)
    (hm : ∀ i : Fin (2 * c + 1), ∃ z : ℤ,
      (m : ℚ) * interpolationWeights (2 * c) 1 i = z)
    (ρ : G →* A) (N : Subgroup G) [N.Normal] (S : Subalgebra R A)
    (hS : ∀ g ∈ N, ρ g ∈ S) (hρ : ∀ g, (ρ g - 1) ^ (c + 1) = 0)
    (D : A →ₗ[ℚ] A) (hD : ∀ g, D (ρ g) = truncatedLog c (ρ g - 1))
    (f : G) {z : A} (hz : z ∈ Submodule.span R
      {w : A | ∃ a b : G, a * b⁻¹ ∈ N ∧ w = ρ a - ρ b})
    (he : ρ f - 1 = ((c.factorial * m : ℕ) : ℚ) • z) : ρ f ∈ S := by
  have hy := scaled_log_relationSpan_mem c hc m hm ρ N S hS hρ D hD hz
  have hD1 : D 1 = 0 := by
    simpa only [map_one, sub_self, truncatedLog_zero] using hD 1
  have hlog : truncatedLog c (ρ f - 1) = (c.factorial : ℚ) • ((m : ℚ) • D z) := by
    rw [← hD f, smul_smul, ← Nat.cast_mul]
    calc
      D (ρ f) = D (ρ f - 1) := by rw [map_sub, hD1, sub_zero]
      _ = ((c.factorial * m : ℕ) : ℚ) • D z := by rw [he, map_smul]
  have h := one_add_mem_of_log_factorial S.toSubring (hρ f) hy hlog
  convert h using 1
  abel

end RelationSpan

end

end Plotkin
