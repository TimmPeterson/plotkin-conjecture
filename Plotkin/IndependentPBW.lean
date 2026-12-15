import Plotkin.WordPBW
import Mathlib.Data.Sum.Order

/-! # Ordered PBW monomials on an independent family -/

namespace Plotkin.WordAlgebra.IndependentPBW

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K X ι : Type*} [Field K] [LinearOrder ι]
variable {v : ι → FreeLieAlgebra K X} (hv : LinearIndependent K v)

abbrev Complement := Module.Basis.sumExtendIndex hv

instance complementOrder : LinearOrder (Complement hv) := by
  classical
  exact linearOrderOfSTO WellOrderingRel

abbrev ExtendedIndex := ι ⊕ₗ Complement hv

def extendedBasis : Module.Basis (ExtendedIndex hv) K (FreeLieAlgebra K X) :=
  (Module.Basis.sumExtend hv).reindex (Equiv.refl _)

def inclusion : ι ↪o ExtendedIndex hv where
  toFun i := toLex (Sum.inl i)
  inj' := Sum.inl_injective
  map_rel_iff' := Sum.Lex.inl_le_inl_iff

@[simp]
theorem extendedBasis_inclusion (i : ι) : extendedBasis hv (inclusion hv i) = v i := by
  simp [extendedBasis, inclusion, Module.Basis.sumExtend, Module.Basis.extend]
  rfl

def exponentEmbedding : (ι →₀ ℕ) ↪ (ExtendedIndex hv →₀ ℕ) :=
  ⟨Finsupp.mapDomain (inclusion hv), Finsupp.mapDomain_injective (inclusion hv).injective⟩

def monomial (e : ι →₀ ℕ) : Algebra K X :=
  pbwBasis X (extendedBasis hv) (exponentEmbedding hv e)

theorem monomial_independent : LinearIndependent K (monomial hv) :=
  (pbwBasis X (extendedBasis hv)).linearIndependent.comp (exponentEmbedding hv)
    (exponentEmbedding hv).injective

@[simp]
theorem monomial_zero : monomial hv 0 = 1 := by
  simp [monomial, exponentEmbedding]

@[simp]
theorem monomial_single (i : ι) : monomial hv (Finsupp.single i 1) = expansion K X (v i) := by
  simp [monomial, exponentEmbedding]

theorem monomial_eq_product (e : ι →₀ ℕ) :
    monomial hv e = ((e.toMultiset.sort (· ≤ ·)).map fun i => expansion K X (v i)).prod := by
  simp only [monomial, pbwBasis_apply, orderedWord, exponentEmbedding, Function.Embedding.coeFn_mk]
  rw [← Finsupp.toMultiset_map]
  rw [← Multiset.map_sort (f := inclusion hv) (r := (· ≤ ·)) (r' := (· ≤ ·))]
  · simp only [List.map_map, Function.comp_def, extendedBasis_inclusion]
  · intro a _ b _
    exact (inclusion hv).le_iff_le.symm

theorem monomial_homogeneous (w : ι → ℕ)
    (hv' : ∀ i, component K X (w i) (expansion K X (v i)) = expansion K X (v i))
    (e : ι →₀ ℕ) : component K X (monomialWeight w e) (monomial hv e) = monomial hv e := by
  rw [monomial_eq_product]
  exact component_list_prod K X _ w hv' _

theorem exponentEmbedding_ne_single (e : ι →₀ ℕ)
    (he : ∀ i, e ≠ Finsupp.single i 1) (j : ExtendedIndex hv) :
    exponentEmbedding hv e ≠ Finsupp.single j 1 := by
  classical
  intro h
  cases j with
  | inl i =>
    apply he i
    apply (exponentEmbedding hv).injective
    change exponentEmbedding hv e = Finsupp.single (inclusion hv i) 1 at h
    exact h.trans (by simp [exponentEmbedding])
  | inr j =>
    have heq := congrArg (fun f : ExtendedIndex hv →₀ ℕ => f (toLex (Sum.inr j))) h
    have hz : (exponentEmbedding hv e) (toLex (Sum.inr j)) = 0 := by
      apply Finsupp.mapDomain_notin_range
      rintro ⟨i, hi⟩
      change Sum.inl i = Sum.inr j at hi
      cases hi
    change (exponentEmbedding hv e) (toLex (Sum.inr j)) =
      (Finsupp.single (toLex (Sum.inr j)) 1) (toLex (Sum.inr j)) at heq
    simp only [hz, Finsupp.single_eq_same] at heq
    exact Nat.zero_ne_one heq

theorem primitive_coefficient_zero (x : FreeLieAlgebra K X) (e : ι →₀ ℕ)
    (he : ∀ i, e ≠ Finsupp.single i 1) :
    (pbwBasis X (extendedBasis hv)).repr (expansion K X x) (exponentEmbedding hv e) = 0 :=
  primitive_coeff_eq_zero X (extendedBasis hv) x _ (exponentEmbedding_ne_single hv e he)

theorem primitive_mem_integral_span {v : ι → FreeLieAlgebra ℚ X}
    (hv : LinearIndependent ℚ v) (w : ι → ℕ) (n : ℕ)
    (x : FreeLieAlgebra ℚ X) (s : Finset (ι →₀ ℕ)) (z : (ι →₀ ℕ) → ℤ)
    (hx : expansion ℚ X x = ∑ e ∈ s, z e • monomial hv e)
    (hw : ∀ e ∈ s, monomialWeight w e = n) :
    expansion ℚ X x ∈ Submodule.span ℤ ((fun i => expansion ℚ X (v i)) '' {i | w i = n}) := by
  classical
  rw [hx]
  apply Submodule.sum_mem
  intro e he
  by_cases hs : ∃ i, e = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := hs
    rw [monomial_single]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i, by simpa using hw _ he, rfl⟩
  · have hn : ∀ i, e ≠ Finsupp.single i 1 := by simpa only [not_exists] using hs
    have hc := congrArg (fun y => (pbwBasis X (extendedBasis hv)).repr y
      (exponentEmbedding hv e)) hx
    dsimp only at hc
    rw [primitive_coefficient_zero hv x e hn] at hc
    have hz : z e = 0 := by
      have hsum : (pbwBasis X (extendedBasis hv)).repr
          (∑ f ∈ s, z f • monomial hv f) (exponentEmbedding hv e) = (z e : ℚ) := by
        simp only [map_sum, map_zsmul, Finsupp.finset_sum_apply, monomial,
          Module.Basis.repr_self, Finsupp.smul_apply]
        simp [Finsupp.single_apply, (exponentEmbedding hv).injective.eq_iff, he]
      rw [hsum] at hc
      exact_mod_cast hc.symm
    rw [hz, zero_smul]
    exact Submodule.zero_mem _

end

end Plotkin.WordAlgebra.IndependentPBW
