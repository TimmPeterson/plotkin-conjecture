import Plotkin.Definitions
import Plotkin.FilteredCube
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Testing powers of the augmentation ideal on ordered difference words -/

namespace Plotkin

noncomputable section

variable {R G : Type*} [CommRing R] [Group G]

theorem sum_smul_of (x : MonoidAlgebra R G) :
    x.sum (fun g r => r • MonoidAlgebra.of R G g) = x := by
  simpa only [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    using MonoidAlgebra.sum_single x

theorem augmentationIdeal_eq_sum_sub_one {x : MonoidAlgebra R G}
    (hx : x ∈ augmentationIdeal R G) :
    x = x.sum (fun g r => r • (MonoidAlgebra.of R G g - 1)) := by
  classical
  have haug : x.sum (fun _ r => r) = 0 := by
    change MonoidAlgebra.lift R R G 1 x = 0 at hx
    simpa [MonoidAlgebra.lift_apply] using hx
  change x = ∑ g ∈ x.coeff.support, x.coeff g • (MonoidAlgebra.of R G g - 1)
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
  change x = x.sum (fun g r => r • MonoidAlgebra.of R G g) -
    x.sum (fun _ r => r) • (1 : MonoidAlgebra R G)
  rw [sum_smul_of, haug, zero_smul, sub_zero]

theorem augmentationIdeal_mem_of_generators (S : Submodule R (MonoidAlgebra R G))
    (hS : ∀ g, MonoidAlgebra.of R G g - 1 ∈ S)
    {x : MonoidAlgebra R G} (hx : x ∈ augmentationIdeal R G) : x ∈ S := by
  rw [augmentationIdeal_eq_sum_sub_one hx]
  exact S.sum_mem fun g _ => S.smul_mem _ (hS g)

/-- Positive powers are spanned over the coefficient ring by ordered products
of the indicated number of differences `g-1`. -/
theorem augmentationIdeal_pow_mem_of_words (S : Submodule R (MonoidAlgebra R G))
    (n : ℕ)
    (hS : ∀ x : Fin (n + 1) → G,
      (List.ofFn fun i => MonoidAlgebra.of R G (x i) - 1).prod ∈ S)
    {z : MonoidAlgebra R G} (hz : z ∈ augmentationIdeal R G ^ (n + 1)) : z ∈ S := by
  induction n generalizing S z with
  | zero =>
    apply augmentationIdeal_mem_of_generators S _
      (by simpa only [Nat.zero_add, Submodule.pow_one] using hz)
    intro g
    simpa using hS (fun _ => g)
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ] at hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro a ha b hb
      apply augmentationIdeal_mem_of_generators
        (S.comap (LinearMap.mulRight R b)) _ ha
      intro g
      apply ih (S.comap (LinearMap.mulLeft R (MonoidAlgebra.of R G g - 1))) _ hb
      intro x
      simpa [List.ofFn_succ] using hS (Fin.cons g x)
    · intro a b ha hb
      exact S.add_mem ha hb

theorem linearMap_kills_augmentationIdeal_pow {A : Type*} [AddCommGroup A] [Module R A]
    (L : MonoidAlgebra R G →ₗ[R] A) {n : ℕ} (hn : 0 < n)
    (hL : ∀ x : Fin n → G,
      L (List.ofFn fun i => MonoidAlgebra.of R G (x i) - 1).prod = 0)
    {z : MonoidAlgebra R G} (hz : z ∈ augmentationIdeal R G ^ n) : L z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact augmentationIdeal_pow_mem_of_words L.ker k hL hz

/-- Vanishing of alternating sums on `n`-cubes is enough for the additive
extension to kill the `n`th power of the augmentation ideal. -/
theorem kills_augmentationIdeal_pow_of_cubes {A : Type*} [AddCommGroup A] [Module R A]
    (v : G → A) {n : ℕ} (hn : 0 < n)
    (hv : ∀ x : Fin n → G,
      BooleanCube.alternating (fun e => v (BooleanCube.product 1 x e)) = 0)
    {z : MonoidAlgebra R G} (hz : z ∈ augmentationIdeal R G ^ n) :
    Finsupp.linearCombination R v z = 0 := by
  apply linearMap_kills_augmentationIdeal_pow (Finsupp.linearCombination R v) hn _ hz
  intro x
  let L : MonoidAlgebra R G →ₗ[R] A := Finsupp.linearCombination R v
  change L (List.ofFn fun i => MonoidAlgebra.of R G (x i) - 1).prod = 0
  rw [← one_mul (List.ofFn fun i => MonoidAlgebra.of R G (x i) - 1).prod,
    ← BooleanCube.alternating_product]
  change L.toAddMonoidHom
    (BooleanCube.alternating (BooleanCube.product 1 (fun i => MonoidAlgebra.of R G (x i)))) = 0
  rw [← BooleanCube.alternating_map L.toAddMonoidHom]
  convert hv x using 1
  apply congrArg BooleanCube.alternating
  ext e
  have he := congrFun (BooleanCube.map_product (MonoidAlgebra.of R G) 1 x) e
  rw [map_one] at he
  rw [← he]
  change Finsupp.linearCombination R v (Finsupp.single _ 1) = _
  simp only [Finsupp.linearCombination_single, one_smul]

end

end Plotkin
