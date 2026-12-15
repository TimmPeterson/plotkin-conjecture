import Plotkin.WordAlgebra
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # Evaluation of word polynomials in a nilpotent ideal -/

namespace Plotkin.WordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R X A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]

def evaluate (f : X → A) : Algebra R X →ₐ[R] A :=
  MonoidAlgebra.lift R A (FreeMonoid X) (FreeMonoid.lift f)

@[simp]
theorem evaluate_generator (f : X → A) (x : X) : evaluate f (generator R X x) = f x := by
  simp [evaluate, generator]

theorem evaluate_apply (f : X → A) (P : Algebra R X) :
    evaluate f P = ∑ w ∈ P.support, P w • (w.toList.map f).prod := by
  simp only [evaluate, MonoidAlgebra.lift_apply, FreeMonoid.lift_apply]
  rfl

theorem hom_ext {f g : Algebra R X →ₐ[R] A} (h : ∀ x, f (generator R X x) = g (generator R X x)) :
    f = g := by
  have he : f.toMonoidHom.comp (MonoidAlgebra.of R (FreeMonoid X)) =
      g.toMonoidHom.comp (MonoidAlgebra.of R (FreeMonoid X)) := FreeMonoid.hom_eq h
  exact MonoidAlgebra.algHom_ext fun w => DFunLike.congr_fun he w

theorem list_prod_mem_pow (I : Ideal A) [I.IsTwoSided] (f : X → A)
    (hf : ∀ x, f x ∈ I) (xs : List X) : (xs.map f).prod ∈ I ^ xs.length := by
  induction xs with
  | nil => simp only [List.map_nil, List.prod_nil, List.length_nil,
      Submodule.pow_zero, Ideal.one_eq_top, Submodule.mem_top]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (hf x) ih

theorem evaluate_mem_pow (I : Ideal A) [I.IsTwoSided] (f : X → A)
    (hf : ∀ x, f x ∈ I) {n : ℕ} {P : Algebra R X} (hP : P ∈ high R X n) :
    evaluate f P ∈ I ^ n := by
  classical
  rw [evaluate_apply]
  apply (I ^ n).sum_mem
  intro w hw
  apply ((I ^ n).restrictScalars R).smul_mem
  exact I.pow_le_pow_right ((mem_high R X n P).mp hP w hw) (list_prod_mem_pow I f hf w.toList)

end

end Plotkin.WordAlgebra
