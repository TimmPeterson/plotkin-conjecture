import Plotkin.GradedBasis

/-! # Homogeneous ordered PBW monomials in the word algebra -/

namespace Plotkin.WordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] (X : Type*)
variable {ι : Type*} [LinearOrder ι] (b : Module.Basis ι R (FreeLieAlgebra R X))

def envelopingEquiv : UniversalEnvelopingAlgebra R (FreeLieAlgebra R X) ≃ₐ[R] Algebra R X :=
  (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra R X).trans
    FreeAlgebra.equivMonoidAlgebraFreeMonoid

@[simp]
theorem envelopingEquiv_iota (x : FreeLieAlgebra R X) :
    envelopingEquiv X (UniversalEnvelopingAlgebra.ι R x) = expansion R X x := by
  rw [expansion_eq]
  simp [envelopingEquiv, FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra,
    LieRings.PBW.freeLieToFreeAlgebra]

def orderedWord (e : ι →₀ ℕ) : Algebra R X :=
  (((Finsupp.toMultiset e).sort (· ≤ ·)).map fun i => expansion R X (b i)).prod

def pbwBasis : Module.Basis (ι →₀ ℕ) R (Algebra R X) :=
  (LieRings.PBW.orderedBasis (FreeLieAlgebra R X) ι b).map (envelopingEquiv X).toLinearEquiv

@[simp]
theorem pbwBasis_apply (e : ι →₀ ℕ) : pbwBasis X b e = orderedWord X b e := by
  rw [pbwBasis, Module.Basis.map_apply, LieRings.PBW.orderedBasis_apply]
  change envelopingEquiv X (LieRings.PBW.orderedMonomial R (FreeLieAlgebra R X) ι b e) = _
  simp only [LieRings.PBW.orderedMonomial, map_list_prod, List.map_map, Function.comp_def,
    envelopingEquiv_iota, orderedWord]

@[simp]
theorem orderedWord_zero : orderedWord X b 0 = 1 := by simp [orderedWord]

@[simp]
theorem orderedWord_single (i : ι) : orderedWord X b (Finsupp.single i 1) = expansion R X (b i) := by
  simp [orderedWord]

def monomialWeight (w : ι → ℕ) (e : ι →₀ ℕ) : ℕ :=
  (((Finsupp.toMultiset e).sort (· ≤ ·)).map w).sum

@[simp]
theorem monomialWeight_zero (w : ι → ℕ) : monomialWeight w 0 = 0 := by
  simp [monomialWeight]

@[simp]
theorem monomialWeight_single (w : ι → ℕ) (i : ι) : monomialWeight w (Finsupp.single i 1) = w i := by
  simp [monomialWeight]

theorem orderedWord_homogeneous (w : ι → ℕ)
    (hb : ∀ i, component R X (w i) (expansion R X (b i)) = expansion R X (b i))
    (e : ι →₀ ℕ) : component R X (monomialWeight w e) (orderedWord X b e) = orderedWord X b e :=
  component_list_prod R X (fun i => expansion R X (b i)) w hb _

theorem primitive_eq_sum_single (x : FreeLieAlgebra R X) :
    expansion R X x = ∑ i ∈ (b.repr x).support, (b.repr x i) • pbwBasis X b (Finsupp.single i 1) := by
  classical
  conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, pbwBasis_apply, orderedWord_single]

theorem primitive_coeff_eq_zero (x : FreeLieAlgebra R X) (e : ι →₀ ℕ)
    (he : ∀ i, e ≠ Finsupp.single i 1) : (pbwBasis X b).repr (expansion R X x) e = 0 := by
  classical
  rw [primitive_eq_sum_single X b x, map_sum]
  simp only [Finsupp.finset_sum_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finsupp.single_eq_of_ne (he i), smul_zero]

end

end Plotkin.WordAlgebra
