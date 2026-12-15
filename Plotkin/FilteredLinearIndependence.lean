import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Elimination of low-weight coefficients in a triangular family -/

namespace Plotkin

noncomputable section

variable {K V M ι : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M]

theorem triangular_projection_sum (w : ι → ℕ) (p : ι → V) (a : ι → M)
    (π : ℕ → M →ₗ[K] V) (c d : ℕ) (hd : d ≤ c)
    (hhigh : ∀ i n, n < w i → π n (a i) = 0)
    (hlead : ∀ i, w i ≤ c → π (w i) (a i) = p i)
    (s : Finset ι) (z : ι → K) (hlow : ∀ i ∈ s, w i < d → z i = 0) :
    π d (∑ i ∈ s, z i • a i) = ∑ i ∈ s, (if w i = d then z i else 0) • p i := by
  classical
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  obtain h | h | h := lt_trichotomy (w i) d
  · simp [hlow i hi h]
  · rw [if_pos h, ← h, hlead i (h ▸ hd)]
  · rw [hhigh i d h, smul_zero, if_neg (by omega), zero_smul]

theorem triangular_low_coefficients (w : ι → ℕ) (p : ι → V) (a : ι → M)
    (π : ℕ → M →ₗ[K] V) (c n : ℕ) (hn : n ≤ c + 1)
    (hp : LinearIndependent K p)
    (hhigh : ∀ i d, d < w i → π d (a i) = 0)
    (hlead : ∀ i, w i ≤ c → π (w i) (a i) = p i)
    (s : Finset ι) (z : ι → K)
    (hz : ∀ d < n, π d (∑ i ∈ s, z i • a i) = 0) :
    ∀ i ∈ s, w i < n → z i = 0 := by
  classical
  have h : ∀ d, d < n → ∀ i ∈ s, w i = d → z i = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd i hi hwi
      have he := triangular_projection_sum w p a π c d (by omega) hhigh hlead s z
        (fun j hj hjd => ih (w j) hjd (by omega) j hj rfl)
      rw [hz d hd] at he
      have hc := (linearIndependent_iff'.mp hp) s (fun j => if w j = d then z j else 0)
        he.symm i hi
      simpa only [hwi, if_pos rfl] using hc
  intro i hi hin
  exact h (w i) hin i hi rfl

end

end Plotkin
