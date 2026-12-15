import Plotkin.Filtration

/-! # Functoriality of the augmentation and lower central filtrations -/

namespace Plotkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R G H : Type*} [CommRing R] [Group G] [Group H]

/-- Powers of two-sided ideals are preserved by a ring homomorphism carrying the ideals. -/
theorem ideal_pow_le_comap {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (I : Ideal A) (J : Ideal B) [I.IsTwoSided] [J.IsTwoSided]
    (h : I ≤ J.comap f) (n : ℕ) : I ^ n ≤ (J ^ n).comap f := by
  induction n with
  | zero => simp only [Submodule.pow_zero, Ideal.one_eq_top, Ideal.comap_top, le_refl]
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change f (x * y) ∈ J ^ (n + 1)
    rw [map_mul, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (h hx) (ih hy)

/-- Surjectivity makes the image of a two-sided ideal compatible with powers even in
noncommutative rings. -/
theorem ideal_map_pow_of_surjective {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (hf : Function.Surjective f) (I : Ideal A) [I.IsTwoSided] (n : ℕ) :
    (I ^ n).map f = I.map f ^ n := by
  letI : RingHomSurjective f := ⟨hf⟩
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    exact ideal_pow_le_comap f I (I.map f) (Ideal.le_comap_map) n
  · induction n with
    | zero => simp only [Submodule.pow_zero, Ideal.one_eq_top, Ideal.map_top, le_refl]
    | succ n ih =>
      rw [Ideal.IsTwoSided.pow_succ]
      apply Ideal.mul_le.mpr
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hx
      obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp (ih hy)
      rw [← map_mul]
      apply Ideal.mem_map_of_mem
      rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul ha hb

theorem augmentationIdeal_map_le (f : G →* H) :
    augmentationIdeal R G ≤ (augmentationIdeal R H).comap
      (MonoidAlgebra.lift R (MonoidAlgebra R H) G ((MonoidAlgebra.of R H).comp f)).toRingHom := by
  have he : (MonoidAlgebra.lift R R H 1).comp
      (MonoidAlgebra.lift R (MonoidAlgebra R H) G ((MonoidAlgebra.of R H).comp f)) =
        MonoidAlgebra.lift R R G 1 := by
    ext g
    simp
  intro x hx
  change MonoidAlgebra.lift R R H 1
    (MonoidAlgebra.lift R (MonoidAlgebra R H) G ((MonoidAlgebra.of R H).comp f) x) = 0
  change MonoidAlgebra.lift R R G 1 x = 0 at hx
  exact (DFunLike.congr_fun he x).trans hx

theorem map_mem_dimensionSubgroup (f : G →* H) {n : ℕ} {g : G}
    (hg : g ∈ dimensionSubgroup R G n) : f g ∈ dimensionSubgroup R H n := by
  rw [mem_dimensionSubgroup] at hg ⊢
  have h := ideal_pow_le_comap
    (MonoidAlgebra.lift R (MonoidAlgebra R H) G ((MonoidAlgebra.of R H).comp f)).toRingHom
    (augmentationIdeal R G) (augmentationIdeal R H) (augmentationIdeal_map_le f) n hg
  change MonoidAlgebra.lift R (MonoidAlgebra R H) G ((MonoidAlgebra.of R H).comp f)
    (MonoidAlgebra.of R G g - 1) ∈ augmentationIdeal R H ^ n at h
  simpa only [map_sub, map_one, MonoidAlgebra.lift_of, MonoidHom.comp_apply] using h

theorem dimensionSubgroup_map_le (f : G →* H) (n : ℕ) :
    (dimensionSubgroup R G n).map f ≤ dimensionSubgroup R H n := by
  rintro _ ⟨g, hg, rfl⟩
  exact map_mem_dimensionSubgroup f hg

theorem lowerCentralSeries_map_eq (f : G →* H) (hf : Function.Surjective f) (n : ℕ) :
    (lowerCentralSeries G n).map f = lowerCentralSeries H n := by
  induction n with
  | zero => exact Subgroup.map_top_of_surjective f hf
  | succ n ih =>
    change Subgroup.map f (⁅lowerCentralSeries G n, ⊤⁆ : Subgroup G) =
      ⁅lowerCentralSeries H n, ⊤⁆
    rw [Subgroup.map_commutator, ih, Subgroup.map_top_of_surjective f hf]

end

end Plotkin
