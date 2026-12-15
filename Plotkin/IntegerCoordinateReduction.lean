import Plotkin.CoefficientReduction
import Plotkin.DigitDegree
import Plotkin.BooleanDegree
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Reduction of integral linear coordinates and their digit degree -/

namespace Plotkin.TruncatedWordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (X : Type*) (c m : ℕ)

theorem exists_reduced_coordinate (ψ : Algebra ℤ X c →ₗ[ℤ] ℤ) :
    ∃ χ : Algebra (ZMod m) X c →ₗ[ZMod m] ZMod m,
      ∀ a, χ (changeCoefficients X (Int.castRingHom (ZMod m)) c a) = (ψ a : ZMod m) := by
  let f : Algebra ℤ X c →ₗ[ℤ] Algebra (ZMod m) X c :=
    (changeCoefficients X (Int.castRingHom (ZMod m)) c).toAddMonoidHom.toIntLinearMap
  let g : Algebra ℤ X c →ₗ[ℤ] ZMod m :=
    ((Int.castAddHom (ZMod m)).comp ψ.toAddMonoidHom).toIntLinearMap
  have hf : Function.Surjective f := changeCoefficients_surjective X _ ZMod.intCast_surjective c
  have hg : f.ker ≤ g.ker := by
    intro a ha
    obtain ⟨b, hb⟩ := (changeCoefficients_int_zero_iff X m c a).mp ha
    change (ψ a : ZMod m) = 0
    rw [← hb, map_nsmul]
    simp [nsmul_eq_mul]
  let q := f.ker.liftQ g hg
  let ℓ := q.comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  refine ⟨ℓ.toAddMonoidHom.toZModLinearMap m, ?_⟩
  intro a
  change q ((f.quotKerEquivOfSurjective hf).symm (f a)) = (ψ a : ZMod m)
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  rfl

open BooleanCube in
theorem integer_coordinate_digit_degree (p s : ℕ) [Fact p.Prime] (hc : 0 < c)
    (ψ : Algebra ℤ X c →ₗ[ℤ] ℤ) {n : ℕ} (a : Cube (Algebra ℤ X c) n)
    (ha : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0
      (fun t => changeCoefficients X (Int.castRingHom (ZMod (p ^ s))) c (a t)))
    (l : ℕ) (hl : l < s) :
    DegreeLE (c * p ^ l) (fun t => ((((ψ (a t) : ZMod (p ^ s)).val / p ^ l) % p : ℕ) : ZMod p)) := by
  obtain ⟨χ, hχ⟩ := exists_reduced_coordinate X c (p ^ s) ψ
  have hd := DigitExponential.filtered_digit_linear_coordinate p s X c hc _ ha χ l hl
  simpa only [hχ, degreeFiltration] using hd

end

end Plotkin.TruncatedWordAlgebra
