import Plotkin.SubgroupLayers

/-! # Ordered subgroup coordinates modulo a lower central term -/

namespace Plotkin.Magnus.SubgroupLayers

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LowerCentralGraded

variable (X : Type*) [Finite X] (N : Subgroup (FreeGroup X))

def block (n : ℕ) (e : Index X N n → ℤ) : FreeGroup X :=
  (List.ofFn fun i : Index X N n => generator X N n i ^ e i).prod

def orderedProduct (n d : ℕ) (e : ∀ j, Index X N j → ℤ) : FreeGroup X :=
  ((List.range' n d).map fun j => block X N j (e j)).prod

@[simp]
theorem orderedProduct_zero (n : ℕ) (e : ∀ j, Index X N j → ℤ) : orderedProduct X N n 0 e = 1 := rfl

theorem orderedProduct_succ (n d : ℕ) (e : ∀ j, Index X N j → ℤ) :
    orderedProduct X N n (d + 1) e = block X N n (e n) * orderedProduct X N (n + 1) d e := rfl

theorem orderedProduct_update_before {n j : ℕ} (hj : j < n) (d : ℕ)
    (e : ∀ k, Index X N k → ℤ) (v : Index X N j → ℤ) :
    orderedProduct X N n d (Function.update e j v) = orderedProduct X N n d e := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro k hk
  obtain ⟨i, _, hi⟩ := List.mem_range'.mp hk
  rw [Function.update_of_ne (by omega : k ≠ j)]

theorem correction_eq_block (n : ℕ) (x : N.subgroupOf (term (FreeGroup X) n)) :
    (correction X N n x : FreeGroup X) = block X N n (coordinates X N n x) :=
  correction_eq_ordered X N n x

theorem exists_ordered_coordinates (d n : ℕ) (x : N.subgroupOf (term (FreeGroup X) n)) :
    ∃ e : ∀ j, Index X N j → ℤ,
      (orderedProduct X N n d e)⁻¹ * (x : FreeGroup X) ∈ term (FreeGroup X) (n + d) := by
  induction d generalizing n with
  | zero =>
    refine ⟨fun _ _ => 0, ?_⟩
    simpa only [orderedProduct_zero, inv_one, one_mul, Nat.add_zero] using x.val.property
  | succ d ih =>
    let p := correction X N n x
    let y : N.subgroupOf (term (FreeGroup X) (n + 1)) :=
      ⟨⟨(p : FreeGroup X)⁻¹ * (x : FreeGroup X), corrected_mem_next X N n x⟩,
        N.mul_mem (N.inv_mem p.property) x.property⟩
    obtain ⟨e, he⟩ := ih (n + 1) y
    refine ⟨Function.update e n (coordinates X N n x), ?_⟩
    rw [orderedProduct_succ, Function.update_self,
      orderedProduct_update_before X N (Nat.lt_succ_self n), ← correction_eq_block,
      mul_inv_rev, mul_assoc]
    rw [show n + (d + 1) = (n + 1) + d by omega]
    exact he

theorem exists_magnus_ordered (R : Type*) [CommRing R] (c : ℕ) {g : FreeGroup X} (hg : g ∈ N) :
    ∃ e : ∀ j, Index X N j → ℤ,
      valueMap R X c g = valueMap R X c (orderedProduct X N 1 c e) := by
  let x : N.subgroupOf (term (FreeGroup X) 1) := ⟨⟨g, by simp⟩, hg⟩
  obtain ⟨e, he⟩ := exists_ordered_coordinates X N c 1 x
  refine ⟨e, ?_⟩
  have hl : (orderedProduct X N 1 c e)⁻¹ * g ∈ lowerCentralSeries (FreeGroup X) c := by
    simpa only [Nat.add_comm 1 c, term_succ] using he
  have hm := lowerCentralSeries_le_ker R X c hl
  change freeMap R X c ((orderedProduct X N 1 c e)⁻¹ * g) = 1 at hm
  rw [map_mul, map_inv] at hm
  exact congrArg Units.val (inv_mul_eq_one.mp hm).symm

end

end Plotkin.Magnus.SubgroupLayers
