import Plotkin.TruncatedConstants
import Plotkin.MagnusLayers
import Plotkin.PrimeSaturation

/-! # The positive lattice and its canonical linear projection -/

namespace Plotkin.WordAlgebra

noncomputable section

variable (R X : Type*) [CommRing R]

theorem evaluate_zero (P : Algebra R X) : evaluate (fun _ : X => (0 : R)) P = P 1 := by
  classical
  have hprod (w : FreeMonoid X) : (w.toList.map (fun _ : X => (0 : R))).prod =
      if w = 1 then 1 else 0 := by
    cases hw : w.toList with
    | nil =>
      have he : w = 1 := by
        simpa only [FreeMonoid.ofList_toList] using congrArg FreeMonoid.ofList hw
      simp [he]
    | cons x xs =>
      have he : w ≠ 1 := by intro he; simp [he] at hw
      simp [hw, he]
  rw [evaluate_apply]
  simp only [hprod, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (by simpa only [Finsupp.mem_support_iff, not_not] using h : P 1 = 0).symm

end

end Plotkin.WordAlgebra

namespace Plotkin.TruncatedWordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (R X : Type*) [CommRing R]

theorem constantTerm_eq_coefficient (c : ℕ) (a : Algebra R X c) :
    constantTerm R X c a = representative R X c a 1 := by
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X c a
  change WordAlgebra.evaluate (fun _ : X => (0 : R)) P = _
  rw [WordAlgebra.evaluate_zero, representative_quotientMap, WordAlgebra.lowPart_apply]
  simp

theorem mem_positive_iff (c : ℕ) (a : Algebra R X c) :
    a ∈ degreeIdeal R X c 1 ↔ constantTerm R X c a = 0 := by
  constructor
  · intro ha
    obtain ⟨P, hP, rfl⟩ := (mem_degreeIdeal R X c 1 a).mp ha
    change WordAlgebra.evaluate (fun _ : X => (0 : R)) P = 0
    rw [WordAlgebra.evaluate_zero]
    exact (WordAlgebra.mem_high_iff_coeff R X 1 P).mp hP 1 (by simp)
  · intro ha
    apply (mem_degreeIdeal R X c 1 a).mpr
    refine ⟨representative R X c a, ?_, quotientMap_representative R X c a⟩
    apply (WordAlgebra.mem_high_iff_coeff R X 1 _).mpr
    intro w hw
    have hw0 : w.toList.length = 0 := by omega
    have hw1 : w = 1 := (FreeMonoid.length_eq_zero).mp hw0
    rw [hw1, ← constantTerm_eq_coefficient, ha]

def positiveProjection (c : ℕ) : Algebra R X c →ₗ[R] degreeIdeal R X c 1 :=
  (LinearMap.id - (constantTerm R X c).toLinearMap.smulRight (1 : Algebra R X c)).codRestrict
    ((degreeIdeal R X c 1).restrictScalars R) (by
      intro a
      apply (mem_positive_iff R X c _).mpr
      simp)

theorem positiveProjection_apply (c : ℕ) (a : Algebra R X c) :
    (positiveProjection R X c a).val = a - constantTerm R X c a • 1 := rfl

theorem positiveProjection_coe (c : ℕ) (a : degreeIdeal R X c 1) :
    positiveProjection R X c a.val = a := by
  apply Subtype.ext
  rw [positiveProjection_apply, (mem_positive_iff R X c a.val).mp a.property, zero_smul, sub_zero]

theorem nsmul_mem_positive_iff (c q : ℕ) (hq : q ≠ 0) (a : Algebra ℤ X c) :
    q • a ∈ degreeIdeal ℤ X c 1 ↔ a ∈ degreeIdeal ℤ X c 1 := by
  rw [mem_positive_iff, mem_positive_iff, map_nsmul]
  simpa only [nsmul_zero] using (nsmul_right_inj hq :
    q • constantTerm ℤ X c a = q • (0 : ℤ) ↔ constantTerm ℤ X c a = 0)

theorem primeSaturation_le_positive (c p : ℕ) [Fact p.Prime] (I : Ideal (Algebra ℤ X c))
    (hI : I ≤ degreeIdeal ℤ X c 1) : primeSaturationIdeal p I ≤ degreeIdeal ℤ X c 1 := by
  rintro a ⟨q, hq, ha⟩
  have hq0 : q ≠ 0 := by
    intro hq0
    rw [hq0, Nat.coprime_zero_left] at hq
    exact (Fact.out : p.Prime).ne_one hq
  exact (nsmul_mem_positive_iff X c q hq0 a).mp (hI ha)

end

end Plotkin.TruncatedWordAlgebra
