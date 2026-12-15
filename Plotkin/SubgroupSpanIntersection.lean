import Plotkin.SubgroupOrderedSpan
import Plotkin.MagnusInitialForm

/-! # Intersection of the Magnus group with an integral subgroup span -/

namespace Plotkin.Magnus.SubgroupLayers

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LowerCentralGraded
open TruncatedWordAlgebra

variable (X : Type*) [Finite X] (N : Subgroup (FreeGroup X))

theorem layer_mem_image_of_span (c n : ℕ) (hn : n ≤ c) (g : term (FreeGroup X) n)
    (hg : valueMap ℚ X c g ∈ subgroupSpan ℤ (valueMap ℚ X c) N) :
    Additive.ofMul (layerMap (FreeGroup X) n g) ∈ image X N n := by
  let y := Additive.ofMul (layerMap (FreeGroup X) n g)
  have hb : valueMap ℚ X c g - 1 ∈ Submodule.span ℤ
      (Set.range (TruncatedWordAlgebra.orderedProduct (difference X N c))) :=
    subgroupSpan_le_ordered_span X N c
      ((subgroupSpan ℤ (valueMap ℚ X c) N).sub_mem hg (subgroupSpan_one_mem _ _))
  have hp := TruncatedWordAlgebra.primitive_leading_mem_integral_span
    (ι := OrderedIndex X N) (rationalInitial_independent X N)
    (difference X N c) (fun i => i.1)
    (fun i => representation_mem_term (valueMap ℚ X c) (valueMap_sub_one_mem ℚ X c) i.1
      (generator_mem_term X N i.1 i.2))
    (fun i => (rationalInitial_quotient X N c i).symm)
    (rationalInitial_homogeneous X N) (valueMap ℚ X c g - 1) n hn hb
    (representation_mem_term (valueMap ℚ X c) (valueMap_sub_one_mem ℚ X c) n g.property)
    (rationalLayerLie X n y) (projection_sub_one X c n hn g)
  have hle : Submodule.span ℤ
      ((fun i : OrderedIndex X N => WordAlgebra.expansion ℚ X (rationalInitial X N i)) ''
        {i | i.1 = n}) ≤ (image X N n).map (initialForm X n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨m, j⟩, hm, rfl⟩
    change m = n at hm
    subst m
    exact Submodule.mem_map.mpr ⟨((basisData X N n).2 j).val,
      ((basisData X N n).2 j).property, rfl⟩
  obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp (hle hp)
  have he' : initialForm X n z = initialForm X n y := he
  change y ∈ image X N n
  exact initialForm_injective X n he' ▸ hz

theorem exists_same_layer_of_span (c n : ℕ) (hn : n ≤ c) (g : term (FreeGroup X) n)
    (hg : valueMap ℚ X c g ∈ subgroupSpan ℤ (valueMap ℚ X c) N) :
    ∃ r : N.subgroupOf (term (FreeGroup X) n),
      layerMap (FreeGroup X) n r.val = layerMap (FreeGroup X) n g := by
  obtain ⟨r, hr⟩ := AddMonoidHom.mem_range.mp (layer_mem_image_of_span X N c n hn g hg)
  exact ⟨r.toMul, congrArg Additive.toMul hr⟩

theorem mem_of_valueMap_mem_span (c : ℕ) (hN : lowerCentralSeries (FreeGroup X) c ≤ N)
    {g : FreeGroup X} (hg : valueMap ℚ X c g ∈ subgroupSpan ℤ (valueMap ℚ X c) N) : g ∈ N := by
  have h : ∀ d n, n + d = c + 1 → ∀ g : term (FreeGroup X) n,
      valueMap ℚ X c g ∈ subgroupSpan ℤ (valueMap ℚ X c) N → (g : FreeGroup X) ∈ N := by
    intro d
    induction d with
    | zero =>
      intro n hn g _
      have he : n = c + 1 := by omega
      exact hN (by simpa only [he, term_succ] using g.property)
    | succ d ih =>
      intro n hn g hg
      obtain ⟨r, hr⟩ := exists_same_layer_of_span X N c n (by omega) g hg
      let a : term (FreeGroup X) n := r.val⁻¹ * g
      have ha : (a : FreeGroup X) ∈ term (FreeGroup X) (n + 1) := by
        apply (layerMap_eq_one_iff (FreeGroup X) n a).mp
        change layerMap (FreeGroup X) n (r.val⁻¹ * g) = 1
        rw [map_mul, map_inv, hr, inv_mul_cancel]
      have ham : valueMap ℚ X c a ∈ subgroupSpan ℤ (valueMap ℚ X c) N := by
        change valueMap ℚ X c ((r : FreeGroup X)⁻¹ * (g : FreeGroup X)) ∈ _
        rw [map_mul]
        exact subgroupSpan_mul_mem _ _ (mem_subgroupSpan _ _ (N.inv_mem r.property)) hg
      have han := ih (n + 1) (by omega) ⟨a, ha⟩ ham
      have hprod := N.mul_mem r.property han
      change (r : FreeGroup X) * ((r : FreeGroup X)⁻¹ * (g : FreeGroup X)) ∈ N at hprod
      simpa only [mul_inv_cancel_left] using hprod
  exact h c 1 (by omega) ⟨g, by simp⟩ hg

theorem valueMap_mem_span_iff (c : ℕ) (hN : lowerCentralSeries (FreeGroup X) c ≤ N)
    (g : FreeGroup X) : valueMap ℚ X c g ∈ subgroupSpan ℤ (valueMap ℚ X c) N ↔ g ∈ N :=
  ⟨fun h => mem_of_valueMap_mem_span X N c hN h, fun h => mem_subgroupSpan _ _ h⟩

theorem valueMap_mem_integral_span_iff (c : ℕ) (hN : lowerCentralSeries (FreeGroup X) c ≤ N)
    (g : FreeGroup X) : valueMap ℤ X c g ∈ subgroupSpan ℤ (valueMap ℤ X c) N ↔ g ∈ N := by
  constructor
  · intro hg
    let φ : TruncatedWordAlgebra.Algebra ℤ X c →ₐ[ℤ] TruncatedWordAlgebra.Algebra ℚ X c :=
      (TruncatedWordAlgebra.changeCoefficients X (Int.castRingHom ℚ) c).toIntAlgHom
    have hρ : φ.toMonoidHom.comp (valueMap ℤ X c) = valueMap ℚ X c := by
      apply MonoidHom.ext
      intro f
      exact changeCoefficients_valueMap X (Int.castRingHom ℚ) c f
    have hm : φ (valueMap ℤ X c g) ∈ (subgroupSpan ℤ (valueMap ℤ X c) N).map φ.toLinearMap :=
      Submodule.mem_map_of_mem hg
    rw [subgroupSpan_map, hρ] at hm
    change TruncatedWordAlgebra.changeCoefficients X (Int.castRingHom ℚ) c
      (valueMap ℤ X c g) ∈ _ at hm
    rw [changeCoefficients_valueMap] at hm
    exact mem_of_valueMap_mem_span X N c hN hm
  · exact mem_subgroupSpan _ _

end

end Plotkin.Magnus.SubgroupLayers
