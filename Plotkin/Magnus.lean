import Plotkin.GradedRepresentation
import Plotkin.WordLieEmbedding

/-! # The Magnus representation and the free lower central Lie ring -/

namespace Plotkin.Magnus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra LowerCentralGraded

variable (R X : Type*) [CommRing R]

def freeMap (c : ℕ) : FreeGroup X →* (Algebra R X c)ˣ :=
  FreeGroup.lift (generatorUnit R X c)

def valueMap (c : ℕ) : FreeGroup X →* Algebra R X c :=
  (Units.coeHom _).comp (freeMap R X c)

@[simp]
theorem valueMap_of (c : ℕ) (x : X) :
    valueMap R X c (FreeGroup.of x) =
      1 + quotientMap R X c (WordAlgebra.generator R X x) := by
  simp [valueMap, freeMap]

theorem valueMap_sub_one_mem (c : ℕ) (g : FreeGroup X) :
    valueMap R X c g - 1 ∈ degreeIdeal R X c 1 := by
  let K := ((Ideal.Quotient.mk (degreeIdeal R X c 1)).toMonoidHom.comp (valueMap R X c)).ker
  have htop : (⊤ : Subgroup (FreeGroup X)) ≤ K := by
    rw [← FreeGroup.closure_range_of]
    apply K.closure_le.mpr
    rintro _ ⟨x, rfl⟩
    change Ideal.Quotient.mk (degreeIdeal R X c 1) (valueMap R X c (FreeGroup.of x)) = 1
    rw [Ideal.Quotient.mk_eq_one_iff_sub_mem, valueMap_of, add_sub_cancel_left]
    exact Ideal.mem_map_of_mem _ (WordAlgebra.generator_mem R X x)
  exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp (htop (Subgroup.mem_top g))

@[simp]
theorem truncate_valueMap {c d : ℕ} (h : c ≤ d) (g : FreeGroup X) :
    truncate R X h (valueMap R X d g) = valueMap R X c g := by
  have he : (truncate R X h).toMonoidHom.comp (valueMap R X d) = valueMap R X c := by
    apply FreeGroup.ext_hom
    intro x
    change truncate R X h (valueMap R X d (FreeGroup.of x)) = valueMap R X c (FreeGroup.of x)
    simp only [valueMap_of, map_add, map_one, truncate_quotientMap]
  exact DFunLike.congr_fun he g

theorem lowerCentralSeries_le_ker (c : ℕ) :
    lowerCentralSeries (FreeGroup X) c ≤ (freeMap R X c).ker := by
  intro g hg
  have h := representation_mem_term (valueMap R X c) (valueMap_sub_one_mem R X c) (c + 1) hg
  rw [degreeIdeal_top_eq_bot, Submodule.mem_bot] at h
  apply Units.ext
  exact sub_eq_zero.mp h

def nilpotentMap (c : ℕ) :
    FreeGroup X ⧸ lowerCentralSeries (FreeGroup X) c →* (Algebra R X c)ˣ :=
  QuotientGroup.lift _ (freeMap R X c) (lowerCentralSeries_le_ker R X c)

def gradedMap (c : ℕ) : Graded (FreeGroup X) →ₗ⁅ℤ⁆ Algebra R X c :=
  gradedLieMap (valueMap R X c) (valueMap_sub_one_mem R X c)

@[simp]
theorem gradedMap_symbol (c n : ℕ) (g : term (FreeGroup X) n) :
    gradedMap R X c (symbol (FreeGroup X) n (Additive.ofMul g)) =
      component R X c n (valueMap R X c g - 1) :=
  gradedLieMap_symbol _ _ _ _

@[simp]
theorem gradedMap_degreeOne_of (c : ℕ) (x : X) :
    gradedMap R X c ((degreeOne (FreeGroup X) (FreeGroup.of x)).toAdd) =
      quotientMap R X c (WordAlgebra.generator R X x) := by
  rw [degreeOne_apply, gradedMap_symbol, valueMap_of, add_sub_cancel_left,
    component_quotientMap, WordAlgebra.component_generator]

theorem gradedMap_freeLieMap (c : ℕ) :
    (gradedMap ℤ X c).comp (freeLieMap X) =
      (quotientMap ℤ X c).toLieHom.comp (WordAlgebra.expansion ℤ X) := by
  apply FreeLieAlgebra.hom_ext
  intro x
  change gradedMap ℤ X c
      (FreeLieAlgebra.lift ℤ (fun y => (degreeOne (FreeGroup X) (FreeGroup.of y)).toAdd)
        (FreeLieAlgebra.of ℤ x)) =
    quotientMap ℤ X c (WordAlgebra.expansion ℤ X (FreeLieAlgebra.of ℤ x))
  rw [FreeLieAlgebra.lift_of_apply, WordAlgebra.expansion_of, gradedMap_degreeOne_of]

theorem freeLieMap_injective : Function.Injective (freeLieMap X) := by
  intro x y h
  apply WordAlgebra.expansion_injective X
  apply quotientMap_jointly_injective ℤ X
  intro c
  have he := congrArg (gradedMap ℤ X c) h
  change (gradedMap ℤ X c).comp (freeLieMap X) x =
    (gradedMap ℤ X c).comp (freeLieMap X) y at he
  rw [gradedMap_freeLieMap] at he
  exact he

def freeLieEquiv : FreeLieAlgebra ℤ X ≃ₗ⁅ℤ⁆ Graded (FreeGroup X) :=
  LieEquiv.ofBijective (freeLieMap X) ⟨freeLieMap_injective X, freeLieMap_surjective X⟩

theorem gradedMap_jointly_injective {u v : Graded (FreeGroup X)}
    (h : ∀ c, gradedMap ℤ X c u = gradedMap ℤ X c v) : u = v := by
  obtain ⟨x, rfl⟩ := freeLieMap_surjective X u
  obtain ⟨y, rfl⟩ := freeLieMap_surjective X v
  apply congrArg (freeLieMap X)
  apply WordAlgebra.expansion_injective X
  apply quotientMap_jointly_injective ℤ X
  intro c
  have he := h c
  change (gradedMap ℤ X c).comp (freeLieMap X) x =
    (gradedMap ℤ X c).comp (freeLieMap X) y at he
  rw [gradedMap_freeLieMap] at he
  exact he

theorem mem_term_succ_of_valueMap_eq_one (n : ℕ) {g : FreeGroup X}
    (hg : g ∈ term (FreeGroup X) n) (hv : valueMap ℤ X n g = 1) :
    g ∈ term (FreeGroup X) (n + 1) := by
  apply (symbol_eq_zero_iff (FreeGroup X) n ⟨g, hg⟩).mp
  apply gradedMap_jointly_injective X
  intro c
  rw [gradedMap_symbol, map_zero]
  obtain hnc | hcn := le_total n c
  · apply component_eq_zero_of_truncate_eq_zero ℤ X hnc
    rw [map_sub, truncate_valueMap, map_one, hv, sub_self]
  · have hc : valueMap ℤ X c g = 1 := by
      have he := congrArg (truncate ℤ X hcn) hv
      simpa only [truncate_valueMap, map_one] using he
    rw [hc, sub_self, map_zero]

theorem valueMap_eq_one_iff (c : ℕ) (g : FreeGroup X) :
    valueMap ℤ X c g = 1 ↔ g ∈ lowerCentralSeries (FreeGroup X) c := by
  constructor
  · intro h
    induction c with
    | zero => exact Subgroup.mem_top g
    | succ c ih =>
      apply mem_term_succ_of_valueMap_eq_one X (c + 1) _ h
      apply ih
      have he := congrArg (truncate ℤ X (Nat.le_succ c)) h
      simpa only [truncate_valueMap, map_one] using he
  · intro h
    exact congrArg Units.val (lowerCentralSeries_le_ker ℤ X c h)

theorem freeMap_ker (c : ℕ) :
    (freeMap ℤ X c).ker = lowerCentralSeries (FreeGroup X) c := by
  ext g
  change freeMap ℤ X c g = 1 ↔ _
  rw [← Units.val_inj]
  exact valueMap_eq_one_iff X c g

theorem nilpotentMap_injective (c : ℕ) : Function.Injective (nilpotentMap ℤ X c) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (lowerCentralSeries (FreeGroup X) c) a
  apply (QuotientGroup.eq_one_iff g).mpr
  exact (valueMap_eq_one_iff X c g).mp (congrArg Units.val ha)

end

end Plotkin.Magnus
