import Plotkin.Sharp.Equation
import Plotkin.Sharp.Forms
import Plotkin.WordEvaluation

/-! # The power identity in the tensor algebra

Apply the equation both to the abelianization and to its tensor power.
Cancel the common integer factor in the free word algebra *before*
specializing to an algebra that may have torsion.
-/

namespace Plotkin.Sharp

noncomputable section

open BooleanCube LowerCentralGraded

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X ι : Type*}

theorem degree_additive {G A : Type*} [Group G] [AddCommGroup A]
    (v : G → A) (hv : ∀ a b, v (a * b) = v a + v b)
    {k : ℕ} (a : G) (x : Fin k → G) :
    DegreeLE 1 (fun e => v (product a x e)) := by
  induction k generalizing a with
  | zero => simp [DegreeLE, Filtered, degreeFiltration]
  | succ k ih =>
    have hface (b : Bool) :
        face b (fun e => v (product a x e)) =
          fun e => v (product (a * if b then x 0 else 1) (fun i => x i.succ) e) := by
      exact congrArg (fun f => fun e => v (f e)) (face_product a x b)
    constructor
    · rw [hface]
      exact ih _ _
    · rw [hface, hface]
      have h := filtered_const (degreeFiltration A 1) k 1
        (a := v (x 0)) (by simp [degreeFiltration])
      convert h using 1
      funext e
      simp only [Pi.sub_apply, product, if_true, Bool.false_eq_true, if_false, mul_one, hv]
      abel

def letters (g : FreeGroup X) : WordAlgebra.Algebra ℤ X :=
  (FreeGroup.lift (fun x => Multiplicative.ofAdd (WordAlgebra.generator ℤ X x)) g).toAdd

theorem letters_mul (a b : FreeGroup X) : letters (a * b) = letters a + letters b := by
  rw [letters, map_mul]
  rfl

theorem letters_one : letters (1 : FreeGroup X) = 0 := by
  rw [letters, map_one]
  rfl

theorem letters_specialize {A : Type*} [Ring A] (φ : Graded (FreeGroup X) →ₗ⁅ℤ⁆ A)
    (g : FreeGroup X) :
    WordAlgebra.evaluate (R := ℤ) (fun x => φ (first (FreeGroup.of x))) (letters g) =
      φ (first g) := by
  let E := WordAlgebra.evaluate (R := ℤ) (fun x => φ (first (FreeGroup.of x)))
  let v : FreeGroup X →* Multiplicative (WordAlgebra.Algebra ℤ X) :=
    FreeGroup.lift (fun x => Multiplicative.ofAdd (WordAlgebra.generator ℤ X x))
  have he : E.toAddMonoidHom.toMultiplicative.comp v =
      φ.toLinearMap.toAddMonoidHom.toMultiplicative.comp (degreeOne (FreeGroup X)) := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, show v (FreeGroup.of x) = _ from FreeGroup.lift_apply_of]
    exact congrArg Multiplicative.ofAdd (WordAlgebra.evaluate_generator
      (R := ℤ) (fun x => φ (first (FreeGroup.of x))) x)
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he g)

variable {c q : ℕ} {f : FreeGroup X} {t : Finset ι}
  {n : ι → ℤ} {a b : ι → FreeGroup X}

theorem Equation.tensor (he : Equation c q f t n a b) (hc : 0 < c) (hq : 0 < q) :
    ∑ i ∈ t, n i • (letters (a i) ^ c - letters (b i) ^ c) =
      q ^ (c - 1) • (∑ i ∈ t, n i • (letters (a i) - letters (b i))) ^ c := by
  have h₁ := he.apply letters (fun x =>
    DegreeLE.mono hc (degree_additive letters letters_mul 1 x))
  rw [letters_one, sub_zero] at h₁
  have h₂ := he.apply (fun g => letters g ^ c) (by
    intro x
    simpa only [one_mul, Pi.pow_def] using
      DegreeLE.pow (degree_additive letters letters_mul 1 x) c)
  simp only [letters_one, zero_pow hc.ne', sub_zero, h₁, smul_pow] at h₂
  have hq' : q ^ c = q * q ^ (c - 1) := by rw [← pow_succ', Nat.sub_add_cancel hc]
  rw [hq', mul_smul] at h₂
  apply Finsupp.ext
  intro w
  exact (nsmul_right_inj hq.ne').mp (congrArg (fun z : WordAlgebra.Algebra ℤ X => z w) h₂.symm)

theorem Equation.power (he : Equation c q f t n a b) (hc : 0 < c) (hq : 0 < q)
    {A : Type*} [Ring A] (φ : Graded (FreeGroup X) →ₗ⁅ℤ⁆ A) :
    ∑ i ∈ t, n i • (φ (first (a i)) ^ c - φ (first (b i)) ^ c) =
      q ^ (c - 1) • (φ (∑ i ∈ t, n i • (first (a i) - first (b i)))) ^ c := by
  have h := congrArg (WordAlgebra.evaluate (R := ℤ) (fun x => φ (first (FreeGroup.of x))))
    (he.tensor hc hq)
  simp only [map_sum, map_zsmul, map_sub, map_pow, map_nsmul, letters_specialize] at h ⊢
  exact h

theorem pow_zero_of_scaled {A : Type*} [Ring A] (hc : 2 ≤ c) {p : ℕ}
    (y : A) (hy : p • y = 0) (hd : ∃ w, y = p • w) : y ^ c = 0 := by
  obtain ⟨w, hw⟩ := hd
  apply pow_eq_zero_of_le hc
  rw [pow_two]
  calc
    _ = y * (p • w) := by rw [← hw]
    _ = 0 := by rw [mul_smul_comm, ← smul_mul_assoc, hy, zero_mul]

/-- The extra Lie term in the top Newton component vanishes modulo `p R`. -/
theorem Equation.last_term (he : Equation c q f t n a b) (hc : 2 ≤ c) (hq : 0 < q)
    {p s : ℕ} (hp : p.Prime) (hpow : c = p ^ (s + 1))
    (N : Subgroup (FreeGroup X)) [N.Normal]
    (hr : ∀ i, a i * (b i)⁻¹ ∈ N)
    (hd : ∀ i, ∃ w, first (a i) - first (b i) = p • w) :
    ∃ r ∈ forms N, p • r =
      ∑ i ∈ t, n i • iterAd (first (b i)) (c - 1) (first (a i) - first (b i)) := by
  let R := forms N
  let φ := testMap p R
  let z := ∑ i ∈ t, n i • (first (a i) - first (b i))
  have hz : z ∈ R := R.toSubmodule.sum_mem fun i _ =>
    R.toSubmodule.smul_mem _ (first_mem_forms N (hr i))
  have hdiv : ∃ w, φ z = p • w := by
    choose w hw using hd
    refine ⟨φ (∑ i ∈ t, n i • w i), ?_⟩
    rw [← map_nsmul, Finset.smul_sum]
    apply congrArg φ
    apply Finset.sum_congr rfl
    intro i _
    rw [hw, smul_comm]
  have hzero := pow_zero_of_scaled hc (φ z) (testMap_annihilate p R hz) hdiv
  have h := he.power (by omega) hq φ
  rw [hzero, smul_zero] at h
  rw [← testMap_eq_zero, map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  rw [map_zsmul]
  exact congrArg (fun x => n i • x) (testMap_power_difference p R hp hpow _ _
    (first_mem_forms N (hr i)) (hd i)).symm

end

end Plotkin.Sharp
