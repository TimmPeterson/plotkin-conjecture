import Mathlib.Algebra.Module.ZMod

/-! # The subgroup of translations on which a function has a prescribed increment -/

namespace Plotkin

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def additiveTranslations (W : AddSubgroup A) (f : A → B) (q : W →+ B) : AddSubgroup A where
  carrier := {y | ∃ hy : y ∈ W, ∀ a, f (a + y) = f a + q ⟨y, hy⟩}
  zero_mem' := by
    refine ⟨W.zero_mem, ?_⟩
    intro a
    change f (a + 0) = f a + q 0
    rw [add_zero, map_zero, add_zero]
  add_mem' := by
    rintro x y ⟨hx, hfx⟩ ⟨hy, hfy⟩
    refine ⟨W.add_mem hx hy, ?_⟩
    intro a
    rw [← add_assoc, hfy, hfx, add_assoc]
    congr 1
    exact (map_add q ⟨x, hx⟩ ⟨y, hy⟩).symm
  neg_mem' := by
    rintro y ⟨hy, hfy⟩
    refine ⟨W.neg_mem hy, ?_⟩
    intro a
    have h := hfy (a + -y)
    rw [add_assoc, neg_add_cancel, add_zero] at h
    have hq : q ⟨-y, W.neg_mem hy⟩ = -q ⟨y, hy⟩ := map_neg q ⟨y, hy⟩
    rw [hq]
    simpa only [sub_eq_add_neg] using (eq_sub_iff_add_eq.mpr h.symm)

theorem mem_additiveTranslations (W : AddSubgroup A) (f : A → B) (q : W →+ B)
    {y : A} (hy : y ∈ W) :
    y ∈ additiveTranslations W f q ↔ ∀ a, f (a + y) = f a + q ⟨y, hy⟩ := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · exact fun h => ⟨hy, h⟩

end Plotkin
