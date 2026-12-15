import Plotkin.AugmentationWords
import Plotkin.NilpotentLog
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Linearity of the logarithm on the truncated group ring

For a representation with image in `1+I`, logarithms have degree at most `c`
when `I^(c+1)=0`. Their linear extension therefore kills the corresponding
power of the augmentation ideal. No freeness assumption on the group is needed.
-/

namespace Plotkin

noncomputable section

open BooleanCube

variable {A G : Type*} [Ring A] [Algebra ℚ A] [Group G]

theorem filtered_truncatedLog_product (I : Ideal A) [I.IsTwoSided]
    (ρ : G →* A) (hρ : ∀ g, ρ g - 1 ∈ I) (c : ℕ)
    {n : ℕ} (a : G) (x : Fin n → G) :
    Filtered (fun k => (I ^ k).toAddSubgroup) 0
      (fun e => truncatedLog c (ρ (product a x e) - 1)) := by
  let F : ℕ → AddSubgroup A := fun k => (I ^ k).toAddSubgroup
  have hanti : Antitone F := fun _ _ h => I.pow_le_pow_right h
  have hmul : ∀ {i j : ℕ} {u v : A}, u ∈ F i → v ∈ F j → u * v ∈ F (i + j) := by
    intro i j u v hu hv
    change u * v ∈ I ^ (i + j)
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hu hv
  have htop : F 0 = ⊤ := by simp [F, Submodule.pow_zero, Ideal.one_eq_top]
  have hprod : Filtered F 0 (product (ρ a) (fun i => ρ (x i))) :=
    filtered_product hmul (by rw [htop]; trivial) _
      (fun i => by simpa only [F, Submodule.pow_one] using hρ (x i))
  rw [← map_product ρ a x] at hprod
  have hp : Filtered F 0 (fun e => ρ (product a x e) - 1) :=
    hprod.sub (filtered_const F n 0 (by rw [htop]; trivial))
  have hpow (i : ℕ) := hp.pow hanti hmul (by rw [htop]; trivial) (i + 1)
  have hterm (i : ℕ) : Filtered F 0
      (fun e => ((-1 : ℚ) ^ i / (i + 1)) • (ρ (product a x e) - 1) ^ (i + 1)) := by
    apply Filtered.map (DistribSMul.toAddMonoidHom A ((-1 : ℚ) ^ i / (i + 1))) _ (hpow i)
    intro k u hu
    change ((-1 : ℚ) ^ i / (i + 1)) • u ∈ I ^ k
    rw [Algebra.smul_def]
    exact (I ^ k).mul_mem_left _ hu
  have hsum := Filtered.sum (Finset.range c) _ (fun i _ => hterm i)
  convert hsum using 1
  ext e
  simp only [truncatedLog, Finset.sum_apply]

theorem truncatedLog_kills_augmentationIdeal_pow (I : Ideal A) [I.IsTwoSided]
    (ρ : G →* A) (hρ : ∀ g, ρ g - 1 ∈ I) {c : ℕ} (hI : I ^ (c + 1) = ⊥)
    {z : MonoidAlgebra ℚ G} (hz : z ∈ augmentationIdeal ℚ G ^ (c + 1)) :
    Finsupp.linearCombination ℚ (fun g => truncatedLog c (ρ g - 1)) z = 0 := by
  apply kills_augmentationIdeal_pow_of_cubes _ (Nat.succ_pos c) _ hz
  intro x
  apply (filtered_truncatedLog_product I ρ hρ c 1 x).alternating_eq_zero
  simp only [Nat.zero_add, hI, Submodule.bot_toAddSubgroup]

/-- The logarithm as a linear map on the truncated rational group algebra. -/
def quotientLog (I : Ideal A) [I.IsTwoSided]
    (ρ : G →* A) (hρ : ∀ g, ρ g - 1 ∈ I) {c : ℕ} (hI : I ^ (c + 1) = ⊥) :
    (MonoidAlgebra ℚ G ⧸ augmentationIdeal ℚ G ^ (c + 1)) →ₗ[ℚ] A :=
  (((augmentationIdeal ℚ G ^ (c + 1)).restrictScalars ℚ).liftQ
    (Finsupp.linearCombination ℚ (fun g => truncatedLog c (ρ g - 1)))
    (fun _ hz => truncatedLog_kills_augmentationIdeal_pow I ρ hρ hI hz)).comp
      (Submodule.Quotient.restrictScalarsEquiv ℚ
        (augmentationIdeal ℚ G ^ (c + 1))).symm.toLinearMap

@[simp]
theorem quotientLog_mk (I : Ideal A) [I.IsTwoSided]
    (ρ : G →* A) (hρ : ∀ g, ρ g - 1 ∈ I) {c : ℕ} (hI : I ^ (c + 1) = ⊥)
    (z : MonoidAlgebra ℚ G) :
    quotientLog I ρ hρ hI (Ideal.Quotient.mk _ z) =
      Finsupp.linearCombination ℚ (fun g => truncatedLog c (ρ g - 1)) z := rfl

@[simp]
theorem quotientLog_of (I : Ideal A) [I.IsTwoSided]
    (ρ : G →* A) (hρ : ∀ g, ρ g - 1 ∈ I) {c : ℕ} (hI : I ^ (c + 1) = ⊥) (g : G) :
    quotientLog I ρ hρ hI (Ideal.Quotient.mk _ (MonoidAlgebra.of ℚ G g)) =
      truncatedLog c (ρ g - 1) := by
  rw [quotientLog_mk]
  change Finsupp.linearCombination ℚ _ (Finsupp.single g 1) = _
  simp only [Finsupp.linearCombination_single, one_smul]

end

end Plotkin
