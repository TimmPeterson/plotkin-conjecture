import Plotkin.Sharp.Envelope
import Plotkin.Sharp.Newton

/-! # Leading components of elements of the integral relation ring

We need only one inclusion for the associated graded ring. Products of
initial forms of relations lift to products in the relation ring. In the
last degree, taking the initial form of such a lift changes nothing.
-/

namespace Plotkin.Sharp

noncomputable section

open TruncatedWordAlgebra Magnus LowerCentralGraded

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X : Type*} {c : ℕ}

local notation "T" => TruncatedWordAlgebra.Algebra ℚ X c

theorem component_zero_one (X : Type*) (c : ℕ) :
    component ℚ X c 0 1 = 1 := by
  rw [← map_one (quotientMap ℚ X c), component_quotientMap,
    WordAlgebra.component_zero_one]

theorem component_ne {i j : ℕ} (h : i ≠ j) (x : T) :
    component ℚ X c i (component ℚ X c j x) = 0 := by
  obtain ⟨P, rfl⟩ := quotientMap_surjective ℚ X c x
  rw [component_quotientMap, component_quotientMap]
  have hz : WordAlgebra.component ℚ X i (WordAlgebra.component ℚ X j P) = 0 := by
    apply Finsupp.ext
    intro w
    rw [WordAlgebra.component_apply, WordAlgebra.component_apply, Finsupp.zero_apply]
    split_ifs with hi hj
    · exact False.elim (h (hi.symm.trans hj))
    all_goals rfl
  rw [hz, map_zero]

theorem component_power {j : ℕ} {a : T} (ha : a ∈ degreeIdeal ℚ X c j) (n : ℕ) :
    a ^ n ∈ degreeIdeal ℚ X c (j * n) ∧
      component ℚ X c (j * n) (a ^ n) = component ℚ X c j a ^ n := by
  induction n with
  | zero =>
    rw [mul_zero, pow_zero, pow_zero]
    exact ⟨mem_degreeIdeal_zero ℚ X c 1, component_zero_one X c⟩
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ, pow_succ, component_mul ℚ X ih.1 ha, ih.2]
    exact ⟨mul_mem_degreeIdeal ℚ X ih.1 ha, rfl⟩

def leadingSet (S : Subring T) : Set T :=
  {z | ∃ (j : ℕ) (x : T), x ∈ S ∧ x ∈ degreeIdeal ℚ X c j ∧ z = component ℚ X c j x}

def leadingRing (S : Subring T) : Subring T where
  toAddSubgroup := (Submodule.span ℤ (leadingSet S)).toAddSubgroup
  one_mem' := Submodule.subset_span
    ⟨0, 1, S.one_mem, mem_degreeIdeal_zero ℚ X c 1, (component_zero_one X c).symm⟩
  mul_mem' := by
    intro a b ha hb
    have hm := Submodule.mul_mem_mul
      (show a ∈ Submodule.span ℤ (leadingSet S) from ha)
      (show b ∈ Submodule.span ℤ (leadingSet S) from hb)
    rw [Submodule.span_mul_span] at hm
    apply Submodule.span_mono _ hm
    rintro z ⟨u, ⟨i, x, hx, hx', rfl⟩, v, ⟨j, y, hy, hy', rfl⟩, rfl⟩
    exact ⟨i + j, x * y, S.mul_mem hx hy, mul_mem_degreeIdeal ℚ X hx' hy',
      (component_mul ℚ X hx' hy').symm⟩

theorem leadingRing_top {S : Subring T} {z : T} (hz : z ∈ leadingRing S) :
    component ℚ X c c z ∈ S := by
  change z ∈ Submodule.span ℤ (leadingSet S) at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, x, hx, hi, rfl⟩ := hz
    by_cases h : c = i
    · subst i
      rw [component_eq_self_top ℚ X hi, component_eq_self_top ℚ X hi]
      exact hx
    · rw [component_ne h]
      exact S.zero_mem
  | zero => rw [map_zero]; exact S.zero_mem
  | add z w _ _ hz hw => rw [map_add]; exact S.add_mem hz hw
  | smul n z _ hz => rw [map_zsmul]; exact S.zsmul_mem hz n

theorem envelope_le_leading (N : Subgroup (FreeGroup X)) [N.Normal] :
    envelope (gradedMap ℚ X c) (forms N) ≤ leadingRing (relationRing X N c) := by
  apply Subring.closure_le.mpr
  rintro z ⟨x, hx, rfl⟩
  change x ∈ Submodule.span ℤ (symbols N) at hx
  change gradedMap ℚ X c x ∈ Submodule.span ℤ (leadingSet (relationRing X N c))
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, g, hg, rfl⟩ := hx
    rw [gradedMap_symbol]
    apply Submodule.subset_span
    refine ⟨i, valueMap ℚ X c g - 1, ?_, ?_, rfl⟩
    · exact Subring.sub_mem _ (mem_subgroupAlgebra _ _ hg) (Subring.one_mem _)
    · exact representation_mem_term _ (valueMap_sub_one_mem ℚ X c) _ g.property
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul n z _ hz => rw [map_zsmul]; exact Submodule.smul_mem _ n hz

theorem component_first (X : Type*) (c : ℕ) (a : FreeGroup X) :
    component ℚ X c 1 (valueMap ℚ X c a - 1) = gradedMap ℚ X c (first a) :=
  (gradedMap_symbol ℚ X c 1 ⟨a, by simp⟩).symm

theorem component_delta (a b : FreeGroup X) {z : T} {j : ℕ}
    (hz : z ∈ degreeIdeal ℚ X c j) :
    component ℚ X c (j + 1) (delta X c a b z) =
      gradedMap ℚ X c (first a) * component ℚ X c j z -
      component ℚ X c j z * gradedMap ℚ X c (first b) := by
  let y := (valueMap ℚ X c a - 1) * z - z * (valueMap ℚ X c b - 1)
  have hy : y ∈ degreeIdeal ℚ X c (j + 1) := by
    apply Submodule.sub_mem
    · rw [Nat.add_comm j 1]
      exact mul_mem_degreeIdeal ℚ X (valueMap_sub_one_mem ℚ X c a) hz
    · exact mul_mem_degreeIdeal ℚ X hz (valueMap_sub_one_mem ℚ X c b)
  have hd : delta X c a b z - y ∈ degreeIdeal ℚ X c (j + 1 + 1) := by
    rw [delta_apply]
    change y * _ - y ∈ _
    rw [← mul_sub_one]
    exact mul_mem_degreeIdeal ℚ X hy (valueMap_sub_one_mem ℚ X c b⁻¹)
  rw [component_eq_of_sub_mem ℚ X hd]
  unfold y
  have he := component_mul ℚ X (valueMap_sub_one_mem ℚ X c a) hz
  rw [Nat.add_comm 1 j] at he
  rw [map_sub, he, component_mul ℚ X hz (valueMap_sub_one_mem ℚ X c b),
    component_first, component_first]

theorem component_difference (X : Type*) (c : ℕ) (a b : FreeGroup X) (j : ℕ) :
    component ℚ X c j (difference X c a b j) =
      initial (gradedMap ℚ X c (first b)) (gradedMap ℚ X c (first a - first b)) j := by
  induction j with
  | zero => exact component_zero_one X c
  | succ j ih =>
    rw [show difference X c a b (j + 1) = delta X c a b (difference X c a b j) by
        unfold difference; rw [pow_succ', Module.End.mul_apply],
      component_delta (z := difference X c a b j) a b (delta_pow_degree X c a b j 1),
      ih, initial_succ, LieRing.of_associative_ring_bracket, map_sub, sub_mul]
    abel

end

end Plotkin.Sharp
