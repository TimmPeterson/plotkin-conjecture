import Plotkin.Sharp.Control
import Plotkin.MagnusDimensionDetection

/-!
# Lifting a dimension element to a multiple of the relation ideal

Apply weighted normalization at length `b = c - 1`. Its weight bound is
`w = b p^(s-1)`. The comparison invariant has degree at most `b p^s + w`.
-/

namespace Plotkin.Sharp

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open TruncatedWordAlgebra Magnus BooleanCube WeightedSubgroupCoordinates

variable (X : Type*) [Finite X] (b p s : ℕ) [Fact p.Prime]
variable (N : Subgroup (FreeGroup X)) [hNormal : N.Normal]
variable (I : Ideal (Algebra ℤ X (b + 1))) [I.IsTwoSided]
variable (hI : I ≤ degreeIdeal ℤ X (b + 1) 1) (hN : ∀ u ∈ N, valueMap ℤ X (b + 1) u - 1 ∈ I)
variable {ι : Type*} [Fintype ι] {k : ℕ}
variable (e : Module.Basis.SmithNormalForm (projected X b I) ι k)

def invariant (g : FreeGroup X) :=
  (comparison X b I hI N hN (p ^ s)).invariant e (normalizedElement X b p s N g)

theorem invariant_eq {g h : FreeGroup X} (hgh : g⁻¹ * h ∈ N) (hs : 0 < s) :
    invariant X b p s N I hI hN e g = invariant X b p s N I hI hN e h := by
  apply Comparison.invariant_eq
  · apply QuotientGroup.eq.mp
    change QuotientGroup.mk' N _ = QuotientGroup.mk' N _
    rw [normalizedElement_coset, normalizedElement_coset]
    exact (QuotientGroup.eq.mpr hgh).symm
  · change reduction X b _ (valueMap ℤ X _ _) = reduction X b _ (valueMap ℤ X _ _)
    rw [reduction_value, reduction_value]
    exact congrArg Units.val (normalizedValue_eq X b p s N hs hgh)

theorem invariant_of_correction (g r : FreeGroup X) (hr : r ∈ N)
    (hn : freeMap (ZMod (p ^ s)) X b (g * r) = normalizedValue X b p s N g) :
    invariant X b p s N I hI hN e g =
      (comparison X b I hI N hN (p ^ s)).invariant e (g * r) := by
  symm
  apply Comparison.invariant_eq
  · apply QuotientGroup.eq.mp
    change QuotientGroup.mk' N _ = QuotientGroup.mk' N _
    have h : QuotientGroup.mk' N r = 1 := (QuotientGroup.eq_one_iff _).mpr hr
    rw [normalizedElement_coset, map_mul, h, mul_one]
  · change reduction X b _ (valueMap ℤ X _ _) = reduction X b _ (valueMap ℤ X _ _)
    rw [reduction_value, reduction_value]
    exact congrArg Units.val hn

theorem degree_bounds (hb : 0 < b) :
    b + 1 ≤ b * p ^ s + b * p ^ (s - 1) ∧
    b * p ^ (s - 1) + b * p ^ (s - 1) ≤ b * p ^ s + b * p ^ (s - 1) := by
  have hp := (Fact.out : p.Prime).pos
  have h₁ := Nat.le_mul_of_pos_right b (pow_pos hp (s - 1))
  have h₂ := Nat.mul_le_mul_left b (Nat.pow_le_pow_right hp (Nat.sub_le s 1))
  omega

theorem invariant_degree (hb : 0 < b) (hs : 0 < s)
    {n : ℕ} (a : FreeGroup X) (x : Fin n → FreeGroup X) :
    DegreeLE (b * p ^ s + b * p ^ (s - 1))
      (fun t => invariant X b p s N I hI hN e (BooleanCube.product a x t)) := by
  let f := BooleanCube.product a x
  let C := comparison X b I hI N hN (p ^ s)
  let w := b * p ^ (s - 1)
  have hf := filtered_valueMap_cube X b p s a x
  obtain ⟨r, hr, hn⟩ := exists_normalizedCube b p s (freeMap (ZMod (p ^ s)) X b) N
    (valueMap_weighted_one X b p s) f hf w w le_rfl
  have hm := hr.mem b p s _ N
  have hfg := hr.mul_input_filtered b p s _ N f hf
  have hfg' := filtered_valueMap_inverse X b p s (fun t => f t * r t) hfg
  have hi := correction_degree I p (reduction X b (p ^ s)) w C.ann le_rfl hs
    (freeMap (ZMod (p ^ s)) X b) N (freeMap ℤ X (b + 1)) (reduction_value X b _)
    hN (b + 1) (valueMap_nilpotent ℤ X _) (hr.inv b p s _ N)
  have hb' := degree_bounds b p s hb
  have h : DegreeLE (b * p ^ s + b * p ^ (s - 1))
      (fun t => C.invariant e (f t * r t)) := by
    apply C.invariant_degree e f r hm ((valueMap_cube_degree ℤ X (b + 1) a x).mono hb'.1)
      (hi.mono hb'.2)
    · simp only [C, comparison_x]
      exact (valueMap_cube_degree ℤ X b a x).sub (degree_const b n 1)
    · exact controlled_value X b p s I hI N hN f _ (valueMap_cube_degree ℤ X b a x)
        (fun t => by simpa using hm t) hfg
    · apply controlled_value X b p s I hI N hN (fun t => (f t)⁻¹) _
        (valueMap_inverse_cube_degree ℤ X b a x) _ hfg'
      intro t
      rw [inv_inv, mul_inv_rev, ← mul_assoc]
      exact hNormal.conj_mem _ (N.inv_mem (hm t)) _
  convert h using 1
  funext t
  exact invariant_of_correction X b p s N I hI hN e _ _ (hm t)
    (normalValue_eq_of_normalized b p s _ N (valueMap_weighted_one X b p s) hs _ _
      (hm t) (hn t))

include hI hN in
theorem exists_congruent (hb : 0 < b) (hs : 0 < s) (g : FreeGroup X)
    (hg : QuotientGroup.mk' N g ∈ dimensionSubgroup ℤ (FreeGroup X ⧸ N)
      (b * p ^ s + b * p ^ (s - 1) + 1)) :
    ∃ u : FreeGroup X, QuotientGroup.mk' N u = QuotientGroup.mk' N g ∧
      valueMap ℤ X (b + 1) u - 1 ∈ multipleIdeal (p ^ s) I := by
  let B := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Algebra ℤ X b)
  obtain ⟨k, e⟩ := Submodule.smithNormalForm B.2 (projected X b I)
  let C := comparison X b I hI N hN (p ^ s)
  have he := cosetFunction_eq_one_of_mem_dimensionSubgroup N (invariant X b p s N I hI hN e)
    (fun _ _ h => invariant_eq X b p s N I hI hN e h hs) _
    (fun x => invariant_degree X b p s N I hI hN e hb hs 1 x) hg
  rw [invariant_of_correction X b p s N I hI hN e 1 1 N.one_mem (by
    rw [one_mul, map_one, normalizedValue_one X b p s N hs]), one_mul,
    Comparison.invariant_one] at he
  let a := normalizedElement X b p s N g
  have hcos : QuotientGroup.mk' N a = QuotientGroup.mk' N g := normalizedElement_coset X b p s N _
  have haI := valueMap_sub_one_mem_of_dimension X (b + 1) N I hN a (by
    rw [hcos]
    exact dimensionSubgroup_antitone ℤ _ (Nat.succ_le_succ (degree_bounds b p s hb).1) hg)
  have haφ : C.reduce (C.ρ a) = 1 := by
    change reduction X b _ (valueMap ℤ X _ a) = 1
    rw [reduction_value]
    exact congrArg Units.val (normalizedValue_eq_one_of_dimension X b N p s hs g
      (dimensionSubgroup_antitone ℤ _ (by omega) hg))
  obtain ⟨r, hr, har⟩ := C.separates e a haI haφ he
  have hr' : QuotientGroup.mk' N r = 1 := (QuotientGroup.eq_one_iff _).mpr hr
  exact ⟨a * r⁻¹, by rw [map_mul, map_inv, hr', inv_one, mul_one, hcos], har⟩

end

end Plotkin.Sharp
