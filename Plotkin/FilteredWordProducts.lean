import Plotkin.IndependentPBW
import Plotkin.FilteredLinearIndependence

/-! # Leading terms of ordered products in the truncated word algebra -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Plotkin.WordAlgebra

variable (R X : Type*) [CommRing R]

theorem lowPart_component (c n : ℕ) (P : Algebra R X) :
    lowPart R X c (component R X n P) = component R X n (lowPart R X c P) := by
  classical
  ext u
  simp only [lowPart_apply, component_apply]
  split_ifs <;> rfl

theorem lowPart_eq_self_of_homogeneous {c n : ℕ} {P : Algebra R X}
    (hP : component R X n P = P) (hn : n ≤ c) : lowPart R X c P = P := by
  calc
    lowPart R X c P = lowPart R X c (component R X n P) := congrArg _ hP.symm
    _ = component R X n (lowPart R X c P) := lowPart_component R X c n P
    _ = component R X n P := by rw [component_lowPart, if_pos hn]
    _ = P := hP

end Plotkin.WordAlgebra

namespace Plotkin.TruncatedWordAlgebra

variable (R X : Type*) [CommRing R]

def projection (c n : ℕ) : Algebra R X c →ₗ[R] WordAlgebra.Algebra R X :=
  (WordAlgebra.component R X n).comp (representative R X c)

theorem projection_quotientMap {c n : ℕ} (hn : n ≤ c) (P : WordAlgebra.Algebra R X) :
    projection R X c n (quotientMap R X c P) = WordAlgebra.component R X n P := by
  change WordAlgebra.component R X n (WordAlgebra.lowPart R X c P) = _
  rw [WordAlgebra.component_lowPart, if_pos hn]

theorem representative_component (c n : ℕ) (a : Algebra R X c) :
    representative R X c (component R X c n a) = projection R X c n a := by
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X c a
  exact WordAlgebra.lowPart_component R X c n P

theorem projection_eq_zero_of_mem {c n k : ℕ} {a : Algebra R X c}
    (ha : a ∈ degreeIdeal R X c k) (hn : n < k) : projection R X c n a = 0 := by
  rw [← representative_component, component_eq_zero_of_mem R X ha hn, map_zero]

theorem list_prod_mem_degreeIdeal {ι : Type*} {c : ℕ} (a : ι → Algebra R X c)
    (w : ι → ℕ) (ha : ∀ i, a i ∈ degreeIdeal R X c (w i)) (xs : List ι) :
    (xs.map a).prod ∈ degreeIdeal R X c (xs.map w).sum := by
  induction xs with
  | nil => exact mem_degreeIdeal_zero R X c 1
  | cons i xs ih =>
    exact mul_mem_degreeIdeal R X (ha i) ih

theorem component_list_prod {ι : Type*} {c : ℕ} (a : ι → Algebra R X c)
    (w : ι → ℕ) (ha : ∀ i, a i ∈ degreeIdeal R X c (w i)) (xs : List ι) :
    component R X c (xs.map w).sum (xs.map a).prod =
      (xs.map fun i => component R X c (w i) (a i)).prod := by
  induction xs with
  | nil =>
    change component R X c 0 1 = 1
    have h := congrArg (quotientMap R X c) (WordAlgebra.component_zero_one R X)
    simpa only [← component_quotientMap, map_one] using h
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [component_mul R X (ha i) (list_prod_mem_degreeIdeal R X a w ha xs), ih]

variable {R X}
variable {ι : Type*} [LinearOrder ι] {c : ℕ}

def orderedProduct (a : ι → Algebra R X c) (e : ι →₀ ℕ) : Algebra R X c :=
  ((e.toMultiset.sort (· ≤ ·)).map a).prod

theorem orderedProduct_mem (a : ι → Algebra R X c) (w : ι → ℕ)
    (ha : ∀ i, a i ∈ degreeIdeal R X c (w i)) (e : ι →₀ ℕ) :
    orderedProduct a e ∈ degreeIdeal R X c (WordAlgebra.monomialWeight w e) :=
  list_prod_mem_degreeIdeal R X a w ha _

theorem orderedProduct_leading {K : Type*} [Field K]
    {v : ι → FreeLieAlgebra K X} (hv : LinearIndependent K v)
    (a : ι → Algebra K X c) (w : ι → ℕ)
    (ha : ∀ i, a i ∈ degreeIdeal K X c (w i))
    (hlead : ∀ i, component K X c (w i) (a i) =
      quotientMap K X c (WordAlgebra.expansion K X (v i)))
    (hhom : ∀ i, WordAlgebra.component K X (w i) (WordAlgebra.expansion K X (v i)) =
      WordAlgebra.expansion K X (v i))
    (e : ι →₀ ℕ) (he : WordAlgebra.monomialWeight w e ≤ c) :
    projection K X c (WordAlgebra.monomialWeight w e) (orderedProduct a e) =
      WordAlgebra.IndependentPBW.monomial hv e := by
  rw [← representative_component]
  change representative K X c (component K X c _
    ((e.toMultiset.sort (· ≤ ·)).map a).prod) = _
  rw [WordAlgebra.monomialWeight, component_list_prod K X a w ha]
  simp_rw [hlead]
  have hm := map_list_prod (quotientMap K X c)
    ((e.toMultiset.sort (· ≤ ·)).map fun i => WordAlgebra.expansion K X (v i))
  simp only [List.map_map, Function.comp_def] at hm
  rw [← hm]
  rw [← WordAlgebra.IndependentPBW.monomial_eq_product hv, representative_quotientMap]
  exact WordAlgebra.lowPart_eq_self_of_homogeneous K X
    (WordAlgebra.IndependentPBW.monomial_homogeneous hv w hhom e) he

theorem primitive_leading_mem_integral_span
    {v : ι → FreeLieAlgebra ℚ X} (hv : LinearIndependent ℚ v)
    (a : ι → Algebra ℚ X c) (w : ι → ℕ)
    (ha : ∀ i, a i ∈ degreeIdeal ℚ X c (w i))
    (hlead : ∀ i, component ℚ X c (w i) (a i) =
      quotientMap ℚ X c (WordAlgebra.expansion ℚ X (v i)))
    (hhom : ∀ i, WordAlgebra.component ℚ X (w i) (WordAlgebra.expansion ℚ X (v i)) =
      WordAlgebra.expansion ℚ X (v i))
    (b : Algebra ℚ X c) (n : ℕ) (hn : n ≤ c)
    (hb : b ∈ Submodule.span ℤ (Set.range (orderedProduct a)))
    (hbn : b ∈ degreeIdeal ℚ X c n)
    (x : FreeLieAlgebra ℚ X) (hx : projection ℚ X c n b = WordAlgebra.expansion ℚ X x) :
    WordAlgebra.expansion ℚ X x ∈
      Submodule.span ℤ ((fun i => WordAlgebra.expansion ℚ X (v i)) '' {i | w i = n}) := by
  classical
  obtain ⟨z, hz⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hb
  change (∑ e ∈ z.support, z e • orderedProduct a e) = b at hz
  let π := fun d => (projection ℚ X c d).toAddMonoidHom.toIntLinearMap
  let p := WordAlgebra.IndependentPBW.monomial hv
  have hhigh : ∀ e d, d < WordAlgebra.monomialWeight w e → π d (orderedProduct a e) = 0 :=
    fun e d hd => projection_eq_zero_of_mem ℚ X (orderedProduct_mem a w ha e) hd
  have hleading : ∀ e, WordAlgebra.monomialWeight w e ≤ c →
      π (WordAlgebra.monomialWeight w e) (orderedProduct a e) = p e :=
    fun e he => orderedProduct_leading hv a w ha hlead hhom e he
  have hlow := triangular_low_coefficients (WordAlgebra.monomialWeight w) p
    (orderedProduct a) π c n (by omega)
    ((WordAlgebra.IndependentPBW.monomial_independent hv).restrict_scalars' ℤ)
    hhigh hleading z.support z (by
      intro d hd
      rw [hz]
      exact projection_eq_zero_of_mem ℚ X hbn hd)
  have hp := triangular_projection_sum (WordAlgebra.monomialWeight w) p
    (orderedProduct a) π c n hn hhigh hleading z.support z hlow
  rw [hz] at hp
  change projection ℚ X c n b = _ at hp
  rw [hx] at hp
  apply WordAlgebra.IndependentPBW.primitive_mem_integral_span hv w n x
    (z.support.filter fun e => WordAlgebra.monomialWeight w e = n) z
  · simpa only [Finset.sum_filter, ite_smul, zero_smul] using hp
  · intro e he
    exact (Finset.mem_filter.mp he).2

end Plotkin.TruncatedWordAlgebra

end
