import Plotkin.LatticeResidueDegree

/-! # Flat Smith-coordinate lifts for ideals in finite integral algebras -/

namespace Plotkin

noncomputable section

variable {A B ι : Type*} [Ring A] [Ring B] [Fintype ι]
variable {I : Ideal A} {n : ℕ}
variable (b : Module.Basis.SmithNormalForm (I.restrictScalars ℤ) ι n)
variable (p : ℕ) [Fact p.Prime] (s : ℕ)

theorem smithIdealLift_reduction (φ : A →+* B)
    (hker : ∀ a, φ a = 0 ↔ ∃ z, p ^ s • z = a) (a : A) :
    φ (basisResidueLift b.bM p s a) = φ a := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (hker _).mpr (basisResidueLift_sub_nsmul b.bM p s a)

theorem smithIdealLift_flat
    (hsat : ∀ (q : ℕ), q.Coprime p → ∀ x : A, q • x ∈ I → x ∈ I)
    (φ : A →+* B) (hker : ∀ a, φ a = 0 → ∃ z, p ^ s • z = a)
    (x y : A) (hI : x - y ∈ I) (hφ : φ x = φ y) :
    basisResidueLift b.bM p s x - basisResidueLift b.bM p s y ∈ multipleIdeal (p ^ s) I :=
  smith_residueLift_sub b p s hsat x y hI (hker _ (by rw [map_sub, hφ, sub_self]))

open BooleanCube in
theorem smithIdealLift_degree [I.IsTwoSided]
    (hsat : ∀ (q : ℕ), q.Coprime p → ∀ x : A, q • x ∈ I → x ∈ I)
    {r d : ℕ} (f g : Cube A r) (hf : DegreeLE d f) (hfg : ∀ t, g t - f t ∈ I)
    (hg : ∀ (i : ι) (l : Fin s), DegreeLE (d * p ^ l.val)
      (fun t => ((((b.bM.repr (g t) i : ZMod (p ^ s)).val / p ^ l.val) % p : ℕ) : ZMod p))) :
    DegreeLE (d * p ^ s * flatDigitExponent p (liftParameter p s))
      (fun t => Ideal.Quotient.mk (multipleIdeal (p ^ s) I) (basisResidueLift b.bM p s (g t))) := by
  apply smith_residueLift_degree b p s hsat
    (Ideal.Quotient.mk (multipleIdeal (p ^ s) I)).toAddMonoidHom _ f g hf hfg hg
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (nsmul_mem_multipleIdeal (p ^ s) I hx)

def idealSmithData [Module.Finite ℤ A] [Module.IsTorsionFree ℤ A] (I : Ideal A) :
    Σ k : ℕ, Σ n : ℕ, Module.Basis.SmithNormalForm (I.restrictScalars ℤ) (Fin k) n :=
  let e := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := A)
  ⟨e.1, Submodule.smithNormalForm e.2 (I.restrictScalars ℤ)⟩

end

end Plotkin
