import Plotkin.WordAlgebra
import Plotkin.Naturality
import Mathlib.RingTheory.Nilpotent.Basic

/-! # Truncated noncommutative polynomials and homogeneous projections -/

namespace Plotkin.TruncatedWordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (R X : Type*) [CommRing R]

abbrev Algebra (c : ℕ) := WordAlgebra.Algebra R X ⧸ WordAlgebra.degreeIdeal R X (c + 1)

def quotientMap (c : ℕ) : WordAlgebra.Algebra R X →ₐ[R] Algebra R X c :=
  Ideal.Quotient.mkₐ R _

theorem quotientMap_surjective (c : ℕ) : Function.Surjective (quotientMap R X c) :=
  Ideal.Quotient.mkₐ_surjective R _

theorem eq_zero_of_all_quotientMap_eq_zero (P : WordAlgebra.Algebra R X)
    (h : ∀ c, quotientMap R X c P = 0) : P = 0 := by
  ext w
  exact (WordAlgebra.mem_high_iff_coeff R X (w.toList.length + 1) P).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (h w.toList.length)) w (Nat.lt_succ_self _)

theorem quotientMap_jointly_injective {P Q : WordAlgebra.Algebra R X}
    (h : ∀ c, quotientMap R X c P = quotientMap R X c Q) : P = Q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_all_quotientMap_eq_zero
  intro c
  rw [map_sub, h c, sub_self]

def degreeIdeal (c n : ℕ) : Ideal (Algebra R X c) :=
  (WordAlgebra.degreeIdeal R X n).map (quotientMap R X c).toRingHom

instance degreeIdeal_isTwoSided (c n : ℕ) : (degreeIdeal R X c n).IsTwoSided := by
  letI : RingHomSurjective (quotientMap R X c).toRingHom := ⟨quotientMap_surjective R X c⟩
  exact inferInstanceAs
    ((WordAlgebra.degreeIdeal R X n).map (quotientMap R X c).toRingHom).IsTwoSided

theorem mem_degreeIdeal (c n : ℕ) (a : Algebra R X c) :
    a ∈ degreeIdeal R X c n ↔
      ∃ P ∈ WordAlgebra.high R X n, quotientMap R X c P = a :=
  Ideal.mem_map_iff_of_surjective (quotientMap R X c).toRingHom (quotientMap_surjective R X c)

theorem degreeIdeal_antitone (c : ℕ) : Antitone (degreeIdeal R X c) := by
  intro m n h
  exact Ideal.map_mono (WordAlgebra.degreeIdeal_antitone R X h)

theorem mem_degreeIdeal_zero (c : ℕ) (a : Algebra R X c) : a ∈ degreeIdeal R X c 0 := by
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X c a
  exact Ideal.mem_map_of_mem _ (WordAlgebra.mem_high_zero R X P)

theorem mul_mem_degreeIdeal {c m n : ℕ} {a b : Algebra R X c}
    (ha : a ∈ degreeIdeal R X c m) (hb : b ∈ degreeIdeal R X c n) :
    a * b ∈ degreeIdeal R X c (m + n) := by
  obtain ⟨P, hP, rfl⟩ := (mem_degreeIdeal R X c m a).mp ha
  obtain ⟨Q, hQ, rfl⟩ := (mem_degreeIdeal R X c n b).mp hb
  rw [← map_mul]
  exact Ideal.mem_map_of_mem _ (WordAlgebra.mul_mem_high R X hP hQ)

theorem degreeIdeal_top_eq_bot (c : ℕ) : degreeIdeal R X c (c + 1) = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨P, hP, rfl⟩ := (mem_degreeIdeal R X c (c + 1) a).mp ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hP

theorem degreeIdeal_pow_le (c n : ℕ) : degreeIdeal R X c 1 ^ n ≤ degreeIdeal R X c n := by
  rw [degreeIdeal, ← ideal_map_pow_of_surjective (quotientMap R X c).toRingHom
    (quotientMap_surjective R X c)]
  exact Ideal.map_mono (WordAlgebra.degreeIdeal_pow_le R X n)

theorem degreeIdeal_pow_eq_bot (c : ℕ) : degreeIdeal R X c 1 ^ (c + 1) = ⊥ := by
  apply le_antisymm _ bot_le
  exact (degreeIdeal_pow_le R X c (c + 1)).trans (degreeIdeal_top_eq_bot R X c).le

def component (c n : ℕ) : Algebra R X c →ₗ[R] Algebra R X c :=
  ((WordAlgebra.degreeIdeal R X (c + 1)).restrictScalars R).liftQ
    ((quotientMap R X c).toLinearMap.comp (WordAlgebra.component R X n)) (by
      intro P hP
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (WordAlgebra.component_preserves_high R X n hP))

@[simp]
theorem component_quotientMap (c n : ℕ) (P : WordAlgebra.Algebra R X) :
    component R X c n (quotientMap R X c P) =
      quotientMap R X c (WordAlgebra.component R X n P) := rfl

@[simp]
theorem component_idempotent (c n : ℕ) (a : Algebra R X c) :
    component R X c n (component R X c n a) = component R X c n a := by
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X c a
  simp only [component_quotientMap, WordAlgebra.component_idempotent]

theorem component_eq_zero_of_mem {c n k : ℕ} {a : Algebra R X c}
    (ha : a ∈ degreeIdeal R X c k) (hn : n < k) : component R X c n a = 0 := by
  obtain ⟨P, hP, rfl⟩ := (mem_degreeIdeal R X c k a).mp ha
  rw [component_quotientMap, WordAlgebra.component_eq_zero_of_mem_high R X hP hn, map_zero]

theorem component_eq_of_sub_mem {c n : ℕ} {a b : Algebra R X c}
    (h : a - b ∈ degreeIdeal R X c (n + 1)) :
    component R X c n a = component R X c n b := by
  have hz := component_eq_zero_of_mem R X h (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at hz

theorem component_mul {c m n : ℕ} {a b : Algebra R X c}
    (ha : a ∈ degreeIdeal R X c m) (hb : b ∈ degreeIdeal R X c n) :
    component R X c (m + n) (a * b) =
      component R X c m a * component R X c n b := by
  obtain ⟨P, hP, rfl⟩ := (mem_degreeIdeal R X c m a).mp ha
  obtain ⟨Q, hQ, rfl⟩ := (mem_degreeIdeal R X c n b).mp hb
  rw [← map_mul, component_quotientMap, WordAlgebra.component_mul R X hP hQ,
    map_mul, component_quotientMap, component_quotientMap]

theorem component_eq_zero_of_gt {c n : ℕ} (h : c < n) (a : Algebra R X c) :
    component R X c n a = 0 := by
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X c a
  rw [component_quotientMap]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (WordAlgebra.high_antitone R X (by omega : c + 1 ≤ n)
      (WordAlgebra.component_mem_high R X n P))

theorem component_eq_self_top {c : ℕ} {a : Algebra R X c}
    (ha : a ∈ degreeIdeal R X c c) : component R X c c a = a := by
  obtain ⟨P, hP, rfl⟩ := (mem_degreeIdeal R X c c a).mp ha
  rw [component_quotientMap]
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (WordAlgebra.sub_component_mem_high R X hP)

def truncate {c d : ℕ} (h : c ≤ d) : Algebra R X d →ₐ[R] Algebra R X c :=
  Ideal.Quotient.liftₐ _ (quotientMap R X c) (by
    intro P hP
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (WordAlgebra.degreeIdeal_antitone R X (Nat.add_le_add_right h 1) hP))

@[simp]
theorem truncate_quotientMap {c d : ℕ} (h : c ≤ d) (P : WordAlgebra.Algebra R X) :
    truncate R X h (quotientMap R X d P) = quotientMap R X c P := rfl

theorem truncate_component {c d : ℕ} (h : c ≤ d) (n : ℕ) (a : Algebra R X d) :
    truncate R X h (component R X d n a) = component R X c n (truncate R X h a) := by
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X d a
  simp only [component_quotientMap, truncate_quotientMap]

theorem component_eq_zero_of_truncate_eq_zero {c n : ℕ} (h : n ≤ c)
    {a : Algebra R X c} (ha : truncate R X h a = 0) : component R X c n a = 0 := by
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X c a
  rw [truncate_quotientMap] at ha
  rw [component_quotientMap, WordAlgebra.component_eq_zero_of_mem_high R X
    (Ideal.Quotient.eq_zero_iff_mem.mp ha) (Nat.lt_succ_self n), map_zero]

def representative (c : ℕ) : Algebra R X c →ₗ[R] WordAlgebra.Algebra R X :=
  ((WordAlgebra.degreeIdeal R X (c + 1)).restrictScalars R).liftQ
    (WordAlgebra.lowPart R X c) (by
      intro P hP
      exact WordAlgebra.lowPart_eq_zero_of_mem_high R X hP)

@[simp]
theorem representative_quotientMap (c : ℕ) (P : WordAlgebra.Algebra R X) :
    representative R X c (quotientMap R X c P) = WordAlgebra.lowPart R X c P := rfl

theorem quotientMap_representative (c : ℕ) (a : Algebra R X c) :
    quotientMap R X c (representative R X c a) = a := by
  obtain ⟨P, rfl⟩ := quotientMap_surjective R X c a
  rw [representative_quotientMap]
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (WordAlgebra.sub_lowPart_mem_high R X c P)

theorem generator_nilpotent (c : ℕ) (x : X) :
    IsNilpotent (quotientMap R X c (WordAlgebra.generator R X x)) := by
  refine ⟨c + 1, ?_⟩
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (WordAlgebra.degreeIdeal_pow_le R X (c + 1)
      (Ideal.pow_mem_pow (WordAlgebra.generator_mem R X x) (c + 1)))

def generatorUnit (c : ℕ) (x : X) : (Algebra R X c)ˣ :=
  (generator_nilpotent R X c x).isUnit_one_add.unit

@[simp]
theorem coe_generatorUnit (c : ℕ) (x : X) :
    (generatorUnit R X c x : Algebra R X c) =
      1 + quotientMap R X c (WordAlgebra.generator R X x) := IsUnit.unit_spec _

end

end Plotkin.TruncatedWordAlgebra
