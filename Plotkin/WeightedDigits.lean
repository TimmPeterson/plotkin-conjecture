import Plotkin.WeightedLayers
import Plotkin.WordCoordinates
import Plotkin.DigitDegree
import Plotkin.BooleanDegree
import Plotkin.AdditiveTranslation

/-! # Digit coordinates for the weighted layers -/

namespace Plotkin.WeightedDigits

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra BooleanCube
open scoped Classical

variable (X : Type*) (c p s j : ℕ) [Fact p.Prime] [Fact (0 < j)]

abbrev Layer := WeightedLayer (ZMod (p ^ s)) X c p j

instance layer_finite [Finite X] : Finite (Layer X c p s j) :=
  Finite.of_surjective (weightedLayerNext (ZMod (p ^ s)) X c p j).mkQ
    (weightedLayerNext (ZMod (p ^ s)) X c p j).mkQ_surjective

abbrev layerModule : Module (ZMod p) (Layer X c p s j) :=
  weightedLayerZMod _ _ _ _ _ (Fact.out : p.Prime).two_le (Fact.out : 0 < j)

attribute [local instance] layerModule

abbrev Index := {i : {u : FreeMonoid X // u.toList.length ≤ c} × Fin s //
  i.1.val.toList.length * p ^ i.2.val = j}

instance index_finite [Finite X] : Finite (Index X c p s j) := inferInstance

def cell (i : Index X c p s j) : weightedHigh (ZMod (p ^ s)) X c p j :=
  ⟨quotientMap (ZMod (p ^ s)) X c
    (MonoidAlgebra.single i.val.1.val ((p : ZMod (p ^ s)) ^ i.val.2.val)),
    single_mem_weightedHigh _ _ _ _ _ _ _ i.property.ge⟩

def initial (i : Index X c p s j) : Layer X c p s j :=
  (weightedLayerNext (ZMod (p ^ s)) X c p j).mkQ (cell X c p s j i)

def digit (i : Index X c p s j) (a : Algebra (ZMod (p ^ s)) X c) : ZMod p :=
  ((wordCoordinate (ZMod (p ^ s)) X c i.val.1.val a).val / p ^ i.val.2.val % p : ℕ)

def read [Finite X] (a : Algebra (ZMod (p ^ s)) X c) : Layer X c p s j :=
  letI := Fintype.ofFinite (Index X c p s j)
  ∑ i, digit X c p s j i a • initial X c p s j i

theorem read_zero [Finite X] : read X c p s j 0 = 0 := by
  classical
  simp [read, digit]

theorem index_length_pos (i : Index X c p s j) : 0 < i.val.1.val.toList.length := by
  have hj : 0 < j := Fact.out
  have h := i.property
  by_contra hn
  have hz : i.val.1.val.toList.length = 0 := by omega
  rw [hz, Nat.zero_mul] at h
  omega

theorem digit_degree {n : ℕ} (a : Cube (Algebra (ZMod (p ^ s)) X c) n)
    (ha : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0 a)
    (i : Index X c p s j) : DegreeLE j (fun e => digit X c p s j i (a e)) := by
  have hd := DigitExponential.filtered_digit p s (index_length_pos X c p s j i)
    (fun e => wordCoordinate (ZMod (p ^ s)) X c i.val.1.val (a e))
    (ha.map (H := fun k => (scalarWeight (ZMod (p ^ s)) p i.val.1.val.toList.length k).toAddSubgroup)
      (wordCoordinate (ZMod (p ^ s)) X c i.val.1.val).toAddMonoidHom (by
      intro k b hb
      exact weightedHigh_coefficient_mem _ _ p _ k i.val.1.val le_rfl hb))
    i.val.2.val i.val.2.isLt
  simpa only [i.property, degreeFiltration, digit] using hd

theorem read_degree [Finite X] {n : ℕ} (a : Cube (Algebra (ZMod (p ^ s)) X c) n)
    (ha : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0 a) :
    DegreeLE j (fun e => read X c p s j (a e)) := by
  classical
  letI := Fintype.ofFinite (Index X c p s j)
  have h : DegreeLE j (∑ i, fun e => digit X c p s j i (a e) • initial X c p s j i) := by
    apply Filtered.sum
    intro i _
    exact (digit_degree X c p s j a ha i).map
      ((LinearMap.id (R := ZMod p)).smulRight (initial X c p s j i)).toAddMonoidHom
  convert h using 1
  ext e
  simp only [read, Finset.sum_apply]

theorem index_eq_of_word_eq (i t : Index X c p s j)
    (h : i.val.1.val = t.val.1.val) : i = t := by
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext h
  · apply Fin.ext
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    apply Nat.eq_of_mul_eq_mul_left (index_length_pos X c p s j i)
    exact i.property.trans (by simpa only [h] using t.property.symm)

theorem digit_add_cell (i t : Index X c p s j) (a : Algebra (ZMod (p ^ s)) X c) :
    digit X c p s j i (a + (cell X c p s j t).val) =
      digit X c p s j i a + (if i = t then 1 else 0) := by
  classical
  by_cases hit : i = t
  · subst t
    simp only [digit, cell, map_add,
      wordCoordinate_single _ _ _ _ _ _ i.val.1.property, ite_true]
    have his := i.val.2.isLt
    have hs : 1 < p ^ s := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega : s ≠ 0)
    have he : (p : ZMod (p ^ s)) ^ i.val.2.val = p ^ i.val.2.val • (1 : ZMod (p ^ s)) := by
      simp [nsmul_eq_mul]
    rw [he, DigitExponential.digit_add_same_layer p s _ _ _ i.val.2.isLt,
      ZMod.val_one'' (by omega : p ^ s ≠ 1), Nat.cast_one]
  · have hw : t.val.1.val ≠ i.val.1.val := fun h =>
      hit (index_eq_of_word_eq X c p s j i t h.symm)
    simp only [digit, cell, map_add,
      wordCoordinate_single _ _ _ _ _ _ i.val.1.property, if_neg hw, add_zero, if_neg hit]

theorem read_add_cell [Finite X] (t : Index X c p s j)
    (a : Algebra (ZMod (p ^ s)) X c) :
    read X c p s j (a + (cell X c p s j t).val) =
      read X c p s j a + initial X c p s j t := by
  classical
  letI := Fintype.ofFinite (Index X c p s j)
  simp only [read, digit_add_cell, add_smul, Finset.sum_add_distrib]
  congr 1
  simp

theorem digit_add_deeper_single (u : FreeMonoid X) (k : ℕ)
    (hk : j < u.toList.length * p ^ k) (i : Index X c p s j)
    (a : Algebra (ZMod (p ^ s)) X c) :
    digit X c p s j i
      (a + quotientMap (ZMod (p ^ s)) X c (MonoidAlgebra.single u ((p : ZMod (p ^ s)) ^ k))) =
      digit X c p s j i a := by
  classical
  simp only [digit, map_add, wordCoordinate_single _ _ _ _ _ _ i.val.1.property]
  by_cases hu : u = i.val.1.val
  · rw [if_pos hu]
    have he : (p : ZMod (p ^ s)) ^ k = p ^ k • (1 : ZMod (p ^ s)) := by simp [nsmul_eq_mul]
    rw [he]
    apply DigitExponential.digit_add_higher_layer p s _ _ _ _ i.val.2.isLt
    apply (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    apply (Nat.mul_lt_mul_left (index_length_pos X c p s j i)).mp
    simpa only [hu, i.property] using hk
  · rw [if_neg hu, add_zero]

theorem read_add_deeper_single [Finite X] (u : FreeMonoid X) (k : ℕ)
    (hk : j < u.toList.length * p ^ k) (a : Algebra (ZMod (p ^ s)) X c) :
    read X c p s j
      (a + quotientMap (ZMod (p ^ s)) X c (MonoidAlgebra.single u ((p : ZMod (p ^ s)) ^ k))) =
      read X c p s j a := by
  classical
  simp only [read, digit_add_deeper_single X c p s j u k hk]

theorem read_add_single [Finite X] (u : FreeMonoid X) (k : ℕ)
    (hk : j ≤ u.toList.length * p ^ k) (a : Algebra (ZMod (p ^ s)) X c) :
    read X c p s j
      (a + quotientMap (ZMod (p ^ s)) X c (MonoidAlgebra.single u ((p : ZMod (p ^ s)) ^ k))) =
      read X c p s j a + (weightedLayerNext (ZMod (p ^ s)) X c p j).mkQ
        ⟨_, single_mem_weightedHigh _ _ _ _ _ _ _ hk⟩ := by
  classical
  by_cases he : u.toList.length * p ^ k = j
  · by_cases hu : u.toList.length ≤ c
    · by_cases hks : k < s
      · exact read_add_cell X c p s j ⟨⟨⟨u, hu⟩, ⟨k, hks⟩⟩, he⟩ a
      · have hz : (p : ZMod (p ^ s)) ^ k = 0 := by
          apply pow_eq_zero_of_le (by omega : s ≤ k)
          rw [← Nat.cast_pow, ZMod.natCast_self]
        have hq : quotientMap (ZMod (p ^ s)) X c
            (MonoidAlgebra.single u ((p : ZMod (p ^ s)) ^ k)) = 0 := by
          rw [hz, MonoidAlgebra.single_zero, map_zero]
        have hv : (⟨_, single_mem_weightedHigh (ZMod (p ^ s)) X c p j k u hk⟩ :
            weightedHigh (ZMod (p ^ s)) X c p j) = 0 := Subtype.ext hq
        rw [hv, map_zero, add_zero, hq, add_zero]
    · have hq := quotient_single_eq_zero (ZMod (p ^ s)) X c u
        ((p : ZMod (p ^ s)) ^ k) (by omega)
      have hv : (⟨_, single_mem_weightedHigh (ZMod (p ^ s)) X c p j k u hk⟩ :
          weightedHigh (ZMod (p ^ s)) X c p j) = 0 := Subtype.ext hq
      rw [hv, map_zero, add_zero, hq, add_zero]
  · have hlt : j < u.toList.length * p ^ k := lt_of_le_of_ne hk (Ne.symm he)
    rw [read_add_deeper_single X c p s j u k hlt a]
    symm
    apply (add_eq_left).mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact single_mem_weightedHigh _ _ _ _ _ _ _ hlt

theorem read_add [Finite X] (a b : Algebra (ZMod (p ^ s)) X c)
    (hb : b ∈ weightedHigh (ZMod (p ^ s)) X c p j) :
    read X c p s j (a + b) = read X c p s j a +
      (weightedLayerNext (ZMod (p ^ s)) X c p j).mkQ ⟨b, hb⟩ := by
  let W := weightedHigh (ZMod (p ^ s)) X c p j
  let q := (weightedLayerNext (ZMod (p ^ s)) X c p j).mkQ.toAddMonoidHom
  let S := AddSubgroup.toZModSubmodule (p ^ s)
    (additiveTranslations W.toAddSubgroup (read X c p s j) q)
  have hS : W ≤ S := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro z ⟨u, k, hk, rfl⟩
    exact ⟨single_mem_weightedHigh _ _ _ _ _ _ _ hk, read_add_single X c p s j u k hk⟩
  exact (hS hb).choose_spec a

theorem read_of_mem [Finite X] (b : Algebra (ZMod (p ^ s)) X c)
    (hb : b ∈ weightedHigh (ZMod (p ^ s)) X c p j) :
    read X c p s j b = (weightedLayerNext (ZMod (p ^ s)) X c p j).mkQ ⟨b, hb⟩ := by
  simpa only [zero_add, read_zero] using read_add X c p s j 0 b hb

theorem read_add_deeper [Finite X] (a b : Algebra (ZMod (p ^ s)) X c)
    (hb : b ∈ weightedHigh (ZMod (p ^ s)) X c p (j + 1)) :
    read X c p s j (a + b) = read X c p s j a := by
  rw [read_add X c p s j a b (weightedHigh_antitone _ _ _ _ (by omega) hb)]
  have hz : (weightedLayerNext (ZMod (p ^ s)) X c p j).mkQ
      ⟨b, weightedHigh_antitone _ _ _ _ (by omega) hb⟩ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hb
  rw [hz, add_zero]

theorem read_mul [Finite X] (u v : Algebra (ZMod (p ^ s)) X c)
    (hu : u - 1 ∈ weightedHigh (ZMod (p ^ s)) X c p 1)
    (hv : v - 1 ∈ weightedHigh (ZMod (p ^ s)) X c p j) :
    read X c p s j (u * v - 1) = read X c p s j (u - 1) +
      (weightedLayerNext (ZMod (p ^ s)) X c p j).mkQ ⟨v - 1, hv⟩ := by
  have he : u * v - 1 = (u - 1 + (v - 1)) + (u - 1) * (v - 1) := by noncomm_ring
  rw [he, read_add_deeper X c p s j]
  · exact read_add X c p s j (u - 1) (v - 1) hv
  · simpa only [Nat.add_comm 1 j] using
      mul_mem_weightedHigh _ _ p (Fact.out : p.Prime).pos hu hv

theorem read_mul_deeper [Finite X] (u v : Algebra (ZMod (p ^ s)) X c)
    (hu : u - 1 ∈ weightedHigh (ZMod (p ^ s)) X c p 1)
    (hv : v - 1 ∈ weightedHigh (ZMod (p ^ s)) X c p (j + 1)) :
    read X c p s j (u * v - 1) = read X c p s j (u - 1) := by
  rw [read_mul X c p s j u v hu (weightedHigh_antitone _ _ _ _ (by omega) hv)]
  have hz : (weightedLayerNext (ZMod (p ^ s)) X c p j).mkQ
      ⟨v - 1, weightedHigh_antitone _ _ _ _ (by omega) hv⟩ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hv
  rw [hz, add_zero]

end

end Plotkin.WeightedDigits
