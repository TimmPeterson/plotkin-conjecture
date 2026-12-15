import Plotkin.MagnusAlgebraEquiv
import Plotkin.MagnusCubeDegree
import Plotkin.RepresentationSpan

/-! # Applying polynomial functions to a relation in the truncated algebra -/

namespace Plotkin.Sharp

noncomputable section

open BooleanCube Magnus

set_option backward.isDefEq.respectTransparency false

variable {X ι : Type*} {c q : ℕ} {f : FreeGroup X}
  {t : Finset ι} {n : ι → ℤ} {a b : ι → FreeGroup X}

theorem extend_cube_map {A : Type*} [AddCommGroup A] (v : FreeGroup X → A)
    (hv : ∀ x : Fin (c + 1) → FreeGroup X, DegreeLE c (fun e => v (product 1 x e))) :
    ∃ L : TruncatedWordAlgebra.Algebra ℤ X c →ₗ[ℤ] A, ∀ g, L (valueMap ℤ X c g) = v g := by
  let I := augmentationIdeal ℤ (FreeGroup X) ^ (c + 1)
  have hkill : ∀ z ∈ I, Finsupp.linearCombination ℤ v z = 0 := by
    intro z hz
    apply kills_augmentationIdeal_pow_of_cubes v (Nat.succ_pos c) _ hz
    intro x
    apply (hv x).alternating_eq_zero
    simp [degreeFiltration]
  let L : TruncatedGroupAlgebra.Algebra ℤ (FreeGroup X) c →ₗ[ℤ] A :=
    ((I.restrictScalars ℤ).liftQ (Finsupp.linearCombination ℤ v) (fun z hz => hkill z hz)).comp
      (Submodule.Quotient.restrictScalarsEquiv ℤ I).symm.toLinearMap
  refine ⟨L.comp (groupAlgebraEquiv ℤ X c).symm.toLinearMap, ?_⟩
  intro g
  change L ((groupAlgebraEquiv ℤ X c).symm (valueMap ℤ X c g)) = _
  rw [groupAlgebraEquiv_symm_valueMap]
  change Finsupp.linearCombination ℤ v (Finsupp.single g 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- A fixed integral expression for `f - 1` as a multiple of a sum of
differences of elements in the same coset. -/
def Equation (c q : ℕ) (f : FreeGroup X) (t : Finset ι) (n : ι → ℤ)
    (a b : ι → FreeGroup X) : Prop :=
  valueMap ℤ X c f - 1 =
    q • ∑ i ∈ t, n i • (valueMap ℤ X c (a i) - valueMap ℤ X c (b i))

theorem Equation.linear (he : Equation c q f t n a b) {A : Type*} [AddCommGroup A]
    (L : TruncatedWordAlgebra.Algebra ℤ X c →ₗ[ℤ] A) (v : FreeGroup X → A)
    (hL : ∀ g, L (valueMap ℤ X c g) = v g) :
    v f - v 1 = q • ∑ i ∈ t, n i • (v (a i) - v (b i)) := by
  unfold Equation at he
  rw [← map_one (valueMap ℤ X c)] at he
  have h := congrArg L he
  simpa only [map_sub, map_nsmul, map_sum, map_zsmul, hL] using h

theorem Equation.apply (he : Equation c q f t n a b) {A : Type*} [AddCommGroup A]
    (v : FreeGroup X → A)
    (hv : ∀ x : Fin (c + 1) → FreeGroup X, DegreeLE c (fun e => v (product 1 x e))) :
    v f - v 1 = q • ∑ i ∈ t, n i • (v (a i) - v (b i)) := by
  obtain ⟨L, hL⟩ := extend_cube_map v hv
  exact he.linear L v hL

theorem Equation.map (he : Equation c q f t n a b) (σ : FreeGroup X →* FreeGroup X) :
    Equation c q (σ f) t n (fun i => σ (a i)) (fun i => σ (b i)) := by
  have h := he.apply (fun g => valueMap ℤ X c (σ g)) (by
    intro x
    have hm := map_product σ 1 x
    simp_rw [show ∀ e, σ (product 1 x e) = product (σ 1) (fun i => σ (x i)) e from
      fun e => congrFun hm e]
    exact valueMap_cube_degree ℤ X c _ _)
  simp only [map_one] at h
  exact h

abbrev Pair {G : Type*} [Group G] (N : Subgroup G) :=
  {u : G × G // u.1 * u.2⁻¹ ∈ N}

theorem equation_of_relation (N : Subgroup (FreeGroup X))
    {z : TruncatedWordAlgebra.Algebra ℤ X c}
    (hz : z ∈ relationSpan ℤ (valueMap ℤ X c) N) (he : valueMap ℤ X c f - 1 = q • z) :
    ∃ (t : Finset (Pair N)) (n : Pair N → ℤ),
      Equation c q f t n (fun i => i.val.1) (fun i => i.val.2) := by
  let v : Pair N → TruncatedWordAlgebra.Algebra ℤ X c :=
    fun i => valueMap ℤ X c i.val.1 - valueMap ℤ X c i.val.2
  have hv : z ∈ Submodule.span ℤ (Set.range v) := by
    apply (show relationSpan ℤ (valueMap ℤ X c) N ≤ Submodule.span ℤ (Set.range v) from ?_) hz
    apply Submodule.span_le.mpr
    rintro w ⟨a, b, hab, rfl⟩
    exact Submodule.subset_span ⟨⟨(a, b), hab⟩, rfl⟩
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  exact ⟨d.support, d, he.trans (congrArg (fun x => q • x) hd.symm)⟩

end

end Plotkin.Sharp
