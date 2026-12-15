import Plotkin.Reduction
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.Finiteness

/-! # Finite witnesses for membership in powers of the augmentation ideal -/

namespace Plotkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R G H : Type*} [CommRing R] [Group G] [Group H]

theorem mapDomainRingHom_eq_lift (f : G →* H) :
    MonoidAlgebra.mapDomainRingHom R f =
      (MonoidAlgebra.lift R (MonoidAlgebra R H) G
        ((MonoidAlgebra.of R H).comp f)).toRingHom := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    simp [MonoidAlgebra.mapDomainRingHom, MonoidAlgebra.of_apply]
  · intro g
    simp [MonoidAlgebra.mapDomainRingHom, MonoidAlgebra.of_apply]

theorem augmentation_mapDomain (f : G →* H) (x : MonoidAlgebra R G) :
    MonoidAlgebra.lift R R H 1 (MonoidAlgebra.mapDomainRingHom R f x) =
      MonoidAlgebra.lift R R G 1 x := by
  have he : (MonoidAlgebra.lift R R H 1).comp
      (MonoidAlgebra.lift R (MonoidAlgebra R H) G ((MonoidAlgebra.of R H).comp f)) =
      MonoidAlgebra.lift R R G 1 := by
    ext g
    simp
  rw [mapDomainRingHom_eq_lift]
  exact DFunLike.congr_fun he x

theorem augmentationIdeal_pow_map_mem (f : G →* H) {n : ℕ} {x : MonoidAlgebra R G}
    (hx : x ∈ augmentationIdeal R G ^ n) :
    MonoidAlgebra.mapDomainRingHom R f x ∈ augmentationIdeal R H ^ n := by
  rw [mapDomainRingHom_eq_lift]
  exact ideal_pow_le_comap _ _ _ (augmentationIdeal_map_le f) n hx

private theorem map_inclusion_subtype {A B : Subgroup G} (h : A ≤ B)
    (x : MonoidAlgebra R A) :
    MonoidAlgebra.mapDomainRingHom R B.subtype
      (MonoidAlgebra.mapDomainRingHom R (Subgroup.inclusion h) x) =
        MonoidAlgebra.mapDomainRingHom R A.subtype x := by
  rw [← RingHom.comp_apply, ← MonoidAlgebra.mapDomainRingHom_comp]
  rfl

/-- Every group-ring element comes from a finitely generated subgroup. -/
theorem exists_fg_groupRing_preimage (x : MonoidAlgebra R G) :
    ∃ H : Subgroup G, H.FG ∧ ∃ y : MonoidAlgebra R H,
      MonoidAlgebra.mapDomainRingHom R H.subtype y = x := by
  classical
  let H := Subgroup.closure (x.coeff.support : Set G)
  refine ⟨H, ⟨x.coeff.support, rfl⟩,
    MonoidAlgebra.comapDomain H.subtype H.subtype_injective x, ?_⟩
  apply MonoidAlgebra.mapDomain_comapDomain
  intro g hg
  exact ⟨⟨g, Subgroup.subset_closure hg⟩, rfl⟩

/-- A membership proof in `Iⁿ` uses only finitely many group elements. -/
theorem exists_fg_augmentationIdeal_pow_preimage {n : ℕ} {x : MonoidAlgebra R G}
    (hx : x ∈ augmentationIdeal R G ^ n) :
    ∃ H : Subgroup G, H.FG ∧ ∃ y : MonoidAlgebra R H,
      y ∈ augmentationIdeal R H ^ n ∧ MonoidAlgebra.mapDomainRingHom R H.subtype y = x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨H, hH, y, hy⟩ := exists_fg_groupRing_preimage x
    refine ⟨H, hH, y, ?_, hy⟩
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    trivial
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨A, hA, a', ha'⟩ := exists_fg_groupRing_preimage a
      obtain ⟨B, hB, b', hb', hb''⟩ := ih hb
      let a'' := MonoidAlgebra.mapDomainRingHom R
        (Subgroup.inclusion (show A ≤ A ⊔ B from le_sup_left)) a'
      let b'' := MonoidAlgebra.mapDomainRingHom R
        (Subgroup.inclusion (show B ≤ A ⊔ B from le_sup_right)) b'
      have haI : a' ∈ augmentationIdeal R A := by
        change MonoidAlgebra.lift R R A 1 a' = 0
        rw [← augmentation_mapDomain A.subtype a', ha']
        exact ha
      have haI' : a'' ∈ augmentationIdeal R ↥(A ⊔ B) ^ 1 :=
        augmentationIdeal_pow_map_mem _ (n := 1) (by simpa only [Submodule.pow_one] using haI)
      have hbI' : b'' ∈ augmentationIdeal R ↥(A ⊔ B) ^ n :=
        augmentationIdeal_pow_map_mem _ hb'
      refine ⟨A ⊔ B, hA.sup hB, a'' * b'', ?_, ?_⟩
      · rw [Ideal.IsTwoSided.pow_succ]
        exact Ideal.mul_mem_mul (by simpa only [Submodule.pow_one] using haI') hbI'
      · change MonoidAlgebra.mapDomainRingHom R (A ⊔ B).subtype (a'' * b'') = a * b
        rw [map_mul, map_inclusion_subtype, map_inclusion_subtype, ha', hb'']
    · intro a b ha hb
      obtain ⟨A, hA, a', ha', ha''⟩ := ha
      obtain ⟨B, hB, b', hb', hb''⟩ := hb
      let a'' := MonoidAlgebra.mapDomainRingHom R
        (Subgroup.inclusion (show A ≤ A ⊔ B from le_sup_left)) a'
      let b'' := MonoidAlgebra.mapDomainRingHom R
        (Subgroup.inclusion (show B ≤ A ⊔ B from le_sup_right)) b'
      refine ⟨A ⊔ B, hA.sup hB, a'' + b'',
        Ideal.add_mem _ (augmentationIdeal_pow_map_mem _ ha')
          (augmentationIdeal_pow_map_mem _ hb'), ?_⟩
      rw [map_add, map_inclusion_subtype, map_inclusion_subtype, ha'', hb'']

/-- A dimension-subgroup witness is already present in some finitely generated
subgroup containing the given element. -/
theorem exists_fg_mem_dimensionSubgroup {n : ℕ} {g : G}
    (hg : g ∈ dimensionSubgroup R G n) :
    ∃ H : Subgroup G, H.FG ∧ ∃ hgH : g ∈ H,
      (⟨g, hgH⟩ : H) ∈ dimensionSubgroup R H n := by
  classical
  obtain ⟨H, hH, y, hy, he⟩ :=
    exists_fg_augmentationIdeal_pow_preimage ((mem_dimensionSubgroup R G).mp hg)
  let K := H ⊔ Subgroup.closure ({g} : Set G)
  have hgK : g ∈ K :=
    (show Subgroup.closure ({g} : Set G) ≤ K from le_sup_right)
      (Subgroup.subset_closure (Set.mem_singleton g))
  have hK : K.FG := hH.sup ⟨{g}, by simp⟩
  let y' := MonoidAlgebra.mapDomainRingHom R
    (Subgroup.inclusion (show H ≤ K from le_sup_left)) y
  have hy' : y' ∈ augmentationIdeal R K ^ n := augmentationIdeal_pow_map_mem _ hy
  have he' : y' = MonoidAlgebra.of R K ⟨g, hgK⟩ - 1 := by
    apply MonoidAlgebra.mapDomain_injective K.subtype_injective
    change MonoidAlgebra.mapDomainRingHom R K.subtype y' =
      MonoidAlgebra.mapDomainRingHom R K.subtype (MonoidAlgebra.of R K ⟨g, hgK⟩ - 1)
    rw [map_inclusion_subtype, he, map_sub, map_one]
    simp [MonoidAlgebra.mapDomainRingHom, MonoidAlgebra.of_apply]
  refine ⟨K, hK, hgK, ?_⟩
  rw [mem_dimensionSubgroup, ← he']
  exact hy'

end

noncomputable section

universe u

variable {G : Type u} [Group G]

/-- A fixed bound for finitely generated groups of class at most `c` extends to
all groups of class at most `c`. The finite subgroup witnessing membership may
depend on the element and on `n`. -/
theorem dimensionSubgroup_eq_bot_of_fg_bound (c n : ℕ)
    (h : ∀ (H : Type u) [Group H] [Group.FG H],
      lowerCentralSeries H c = ⊥ → dimensionSubgroup ℤ H n = ⊥)
    (hc : lowerCentralSeries G c = ⊥) : dimensionSubgroup ℤ G n = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  obtain ⟨H, hH, hgH, hh⟩ := exists_fg_mem_dimensionSubgroup hg
  letI : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  have hHc : lowerCentralSeries H c = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hm := lowerCentralSeries_map_subtype_le H c
      (Subgroup.mem_map_of_mem H.subtype hx)
    rw [hc, Subgroup.mem_bot] at hm
    exact Subtype.ext hm
  rw [h H hHc, Subgroup.mem_bot] at hh
  exact congrArg Subtype.val hh

end

end Plotkin
