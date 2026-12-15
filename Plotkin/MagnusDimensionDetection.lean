import Plotkin.MagnusFlatDegree
import Plotkin.PolynomialSeparation

/-! # Dimension-subgroup detection by the three Magnus components -/

namespace Plotkin.Magnus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra BooleanCube

variable (X : Type*) (c : ℕ) (N : Subgroup (FreeGroup X)) [hN : N.Normal]
variable (I : Ideal (Algebra ℤ X c)) [I.IsTwoSided]
variable (hI : ∀ g ∈ N, valueMap ℤ X c g - 1 ∈ I)

include hI in
theorem valueMap_sub_one_mem_of_dimension (g : FreeGroup X)
    (hg : QuotientGroup.mk' N g ∈ dimensionSubgroup ℤ (FreeGroup X ⧸ N) (c + 1)) :
    valueMap ℤ X c g - 1 ∈ I := by
  let v : FreeGroup X → Algebra ℤ X c ⧸ I := fun g => Ideal.Quotient.mk I (valueMap ℤ X c g - 1)
  have hcoset (a d : FreeGroup X) (had : a⁻¹ * d ∈ N) : v a = v d := by
    apply Eq.symm
    apply Ideal.Quotient.eq.mpr
    simpa only [sub_sub_sub_cancel_right] using
      representation_sub_mem (freeMap ℤ X c) N I hI (hN.mem_comm had)
  have he := cosetFunction_eq_one_of_mem_dimensionSubgroup N v hcoset c
    (fun x => DegreeLE.map (Ideal.Quotient.mk I).toAddMonoidHom
      ((valueMap_cube_degree ℤ X c 1 x).sub (degree_const c _ 1))) hg
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [v, map_one, sub_self, map_zero] using he

variable [Finite X] (p s : ℕ) [Fact p.Prime]

theorem normalizedValue_eq_one_of_dimension (hs : 0 < s) (g : FreeGroup X)
    (hg : QuotientGroup.mk' N g ∈ dimensionSubgroup ℤ (FreeGroup X ⧸ N) (c * p ^ (s - 1) + 1)) :
    normalizedValue X c p s N g = 1 := by
  have he := cosetFunction_eq_one_of_mem_dimensionSubgroup N
    (fun g => (normalizedValue X c p s N g).val)
    (fun _ _ h => congrArg Units.val (normalizedValue_eq X c p s N hs h))
    (c * p ^ (s - 1)) (fun x => normalizedValue_cube_degree X c p s N hs 1 x) hg
  apply Units.ext
  simpa only [normalizedValue_one X c p s N hs, Units.val_one] using he

def localDetectionDegree : ℕ :=
  max (c + c * p ^ s * flatDigitExponent p (liftParameter p s))
    (c + (c * p ^ (s - 1) + c * p ^ (s - 1) * c) + c)

variable {ι : Type*} [Fintype ι] {k : ℕ}
variable (b : Module.Basis.SmithNormalForm (I.restrictScalars ℤ) ι k)
variable (hsat : ∀ (q : ℕ), q.Coprime p → ∀ x : Algebra ℤ X c, q • x ∈ I → x ∈ I)

include hsat in
theorem normalizedFlatClass_eq_zero_of_dimension (hc : 0 < c) (hs : 0 < s) (g : FreeGroup X)
    (hg : QuotientGroup.mk' N g ∈ dimensionSubgroup ℤ (FreeGroup X ⧸ N) (localDetectionDegree c p s + 1)) :
    normalizedFlatClass X c p s N I hI b g = 0 := by
  have he := cosetFunction_eq_one_of_mem_dimensionSubgroup N
    (normalizedFlatClass X c p s N I hI b)
    (fun _ _ h => normalizedFlatClass_eq X c p s N I hI b hsat hs h)
    (localDetectionDegree c p s)
    (fun x => normalizedFlatClass_cube_degree X c p s N I hI b hsat hc hs 1 x) hg
  exact he.trans (normalizedFlatClass_one X c p s N I hI b hsat hs)

include hI b hsat in
theorem exists_congruent_of_dimension (hc : 0 < c) (hs : 0 < s) (g : FreeGroup X)
    (hg : QuotientGroup.mk' N g ∈ dimensionSubgroup ℤ (FreeGroup X ⧸ N) (localDetectionDegree c p s + 1)) :
    ∃ u : FreeGroup X, QuotientGroup.mk' N u = QuotientGroup.mk' N g ∧
      valueMap ℤ X c u - 1 ∈ multipleIdeal (p ^ s) I := by
  have hcD : c + 1 ≤ localDetectionDegree c p s + 1 := by
    have h := Nat.le_max_left
      (c + c * p ^ s * flatDigitExponent p (liftParameter p s))
      (c + (c * p ^ (s - 1) + c * p ^ (s - 1) * c) + c)
    unfold localDetectionDegree
    omega
  have hwD : c * p ^ (s - 1) + 1 ≤ localDetectionDegree c p s + 1 := by
    have h := Nat.le_max_right
      (c + c * p ^ s * flatDigitExponent p (liftParameter p s))
      (c + (c * p ^ (s - 1) + c * p ^ (s - 1) * c) + c)
    unfold localDetectionDegree
    omega
  exact normalizedFlatClass_separates X c p s N I hI b hsat g
    (valueMap_sub_one_mem_of_dimension X c N I hI g (dimensionSubgroup_antitone ℤ _ hcD hg))
    (normalizedValue_eq_one_of_dimension X c N p s hs g (dimensionSubgroup_antitone ℤ _ hwD hg))
    (normalizedFlatClass_eq_zero_of_dimension X c N I hI p s b hsat hc hs g hg)

end

end Plotkin.Magnus
