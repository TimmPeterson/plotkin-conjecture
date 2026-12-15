import Plotkin.GradedLie
import Mathlib.Algebra.Lie.Free
import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Generation of the lower central Lie ring in degree one -/

namespace Plotkin.LowerCentralGraded

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped DirectSum commutatorElement

variable (G : Type*) [Group G]

def symbol (n : ℕ) : Additive (term G n) →+ Graded G :=
  (DirectSum.of (Layer G) n).comp (layerMap G n).toAdditive

@[simp]
theorem symbol_apply (n : ℕ) (g : term G n) :
    symbol G n (Additive.ofMul g) =
      DirectSum.of (Layer G) n (Additive.ofMul (layerMap G n g)) := rfl

@[simp]
theorem symbol_eq_zero_iff (n : ℕ) (g : term G n) :
    symbol G n (Additive.ofMul g) = 0 ↔ (g : G) ∈ term G (n + 1) := by
  rw [← layerMap_eq_one_iff G n g, symbol_apply]
  constructor
  · intro h
    have he := (DirectSum.of_injective (β := Layer G) n) (h.trans (map_zero _).symm)
    exact congrArg Additive.toMul he
  · intro h
    rw [h]
    exact map_zero _

theorem symbol_zero (g : term G 0) : symbol G 0 (Additive.ofMul g) = 0 := by
  have hg : layerMap G 0 g = 1 := (layerMap_eq_one_iff G 0 g).mpr (by simp)
  rw [symbol_apply, hg]
  exact map_zero _

def degreeOne : G →* Multiplicative (Graded G) where
  toFun g := Multiplicative.ofAdd (symbol G 1 (Additive.ofMul ⟨g, by simp⟩))
  map_one' := by
    change symbol G 1 0 = 0
    exact map_zero _
  map_mul' g h := by
    change symbol G 1 (Additive.ofMul ⟨g, by simp⟩ + Additive.ofMul ⟨h, by simp⟩) = _
    exact map_add _ _ _

@[simp]
theorem degreeOne_apply (g : G) :
    (degreeOne G g).toAdd = symbol G 1 (Additive.ofMul ⟨g, by simp⟩) := rfl

theorem symbol_bracket (i j : ℕ) (x : term G i) (y : term G j) :
    symbol G (i + j) (Additive.ofMul
      ⟨⁅(x : G), (y : G)⁆, commutator_mem_term G x.property y.property⟩) =
      ⁅symbol G i (Additive.ofMul x), symbol G j (Additive.ofMul y)⁆ := by
  change _ = sumBracket G _ _
  simp only [symbol_apply, sumBracket_of]
  rfl

private def symbolPreimage (S : LieSubalgebra ℤ (Graded G)) (n : ℕ) : Subgroup G where
  carrier := {g | ∃ hg : g ∈ term G n, symbol G n (Additive.ofMul ⟨g, hg⟩) ∈ S}
  one_mem' := ⟨(term G n).one_mem, by exact (symbol G n).map_zero ▸ S.zero_mem⟩
  mul_mem' := by
    rintro a b ⟨ha, haS⟩ ⟨hb, hbS⟩
    refine ⟨(term G n).mul_mem ha hb, ?_⟩
    change symbol G n (Additive.ofMul ⟨a, ha⟩ + Additive.ofMul ⟨b, hb⟩) ∈ S
    rw [map_add]
    exact S.add_mem haS hbS
  inv_mem' := by
    rintro a ⟨ha, haS⟩
    refine ⟨(term G n).inv_mem ha, ?_⟩
    change symbol G n (-Additive.ofMul ⟨a, ha⟩) ∈ S
    rw [map_neg]
    exact S.neg_mem haS

private theorem mem_symbolPreimage_iff (S : LieSubalgebra ℤ (Graded G)) (n : ℕ)
    (g : term G n) :
    (g : G) ∈ symbolPreimage G S n ↔ symbol G n (Additive.ofMul g) ∈ S := by
  constructor
  · rintro ⟨hg, h⟩
    exact h
  · intro h
    exact ⟨g.property, h⟩

theorem symbol_mem_of_degreeOne_mem (S : LieSubalgebra ℤ (Graded G))
    (hS : ∀ g, (degreeOne G g).toAdd ∈ S) (n : ℕ) (g : term G n) :
    symbol G n (Additive.ofMul g) ∈ S := by
  induction n with
  | zero => rw [symbol_zero]; exact S.zero_mem
  | succ n ih =>
    cases n with
    | zero => exact hS g
    | succ n =>
      apply (mem_symbolPreimage_iff G S (n + 1 + 1) g).mp
      have hle : term G (n + 1 + 1) ≤ symbolPreimage G S (n + 1 + 1) := by
        change ⁅term G (n + 1), ⊤⁆ ≤ _
        apply Subgroup.commutator_le.mpr
        intro x hx y _
        apply (mem_symbolPreimage_iff G S (n + 1 + 1)
          ⟨⁅x, y⁆, commutator_mem_term G hx (show y ∈ term G 1 by simp)⟩).mpr
        rw [symbol_bracket G (n + 1) 1 ⟨x, hx⟩ ⟨y, by simp⟩]
        exact S.lie_mem (ih ⟨x, hx⟩) (hS y)
      exact hle g.property

theorem eq_top_of_degreeOne_mem (S : LieSubalgebra ℤ (Graded G))
    (hS : ∀ g, (degreeOne G g).toAdd ∈ S) : S = ⊤ := by
  apply top_unique
  rintro x -
  induction x using DirectSum.induction_on with
  | zero => exact S.zero_mem
  | of n x =>
    obtain ⟨g, hg⟩ := layerMap_surjective G n x.toMul
    have h := symbol_mem_of_degreeOne_mem G S hS n g
    simpa only [symbol_apply, hg] using h
  | add x y hx hy => exact S.add_mem hx hy

theorem lieSpan_degreeOne :
    LieSubalgebra.lieSpan ℤ (Graded G) (Set.range fun g => (degreeOne G g).toAdd) = ⊤ :=
  eq_top_of_degreeOne_mem G _ fun g => LieSubalgebra.subset_lieSpan ⟨g, rfl⟩

variable (X : Type*)

def freeLieMap : FreeLieAlgebra ℤ X →ₗ⁅ℤ⁆ Graded (FreeGroup X) :=
  FreeLieAlgebra.lift ℤ fun x => (degreeOne (FreeGroup X) (FreeGroup.of x)).toAdd

theorem freeLieMap_surjective : Function.Surjective (freeLieMap X) := by
  have htop : (freeLieMap X).range = ⊤ := by
    apply eq_top_of_degreeOne_mem
    intro g
    induction g using FreeGroup.induction_on with
    | C1 => simpa only [map_one, toAdd_one] using (freeLieMap X).range.zero_mem
    | of x =>
      exact ⟨FreeLieAlgebra.of ℤ x, FreeLieAlgebra.lift_of_apply _ _⟩
    | inv_of x hx =>
      simpa only [map_inv, toAdd_inv] using (freeLieMap X).range.neg_mem hx
    | mul x y hx hy =>
      simpa only [map_mul, toAdd_mul] using (freeLieMap X).range.add_mem hx hy
  intro x
  exact (LieHom.mem_range _ x).mp (htop ▸ LieSubalgebra.mem_top x)

end

end Plotkin.LowerCentralGraded
