import Plotkin.NilpotentPowerSpan
import Plotkin.WordPBW

/-! # Integral expansions along an ordered list of unipotent units -/

namespace Plotkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [LinearOrder ι]

private def sortedProducts (y : ι → A) (xs : List ι) : Set A :=
  {p | ∃ ys : List ι, ys.Pairwise (· ≤ ·) ∧ (∀ i ∈ ys, i ∈ xs) ∧ (ys.map y).prod = p}

private theorem unit_list_mem_sortedProducts (u : ι → Aˣ)
    (hu : ∀ i, IsNilpotent ((u i : A) - 1)) (z : ι → ℤ)
    (xs : List ι) (hxs : xs.Pairwise (· ≤ ·)) :
    (xs.map fun i => ((u i ^ z i : Aˣ) : A)).prod ∈
      Submodule.span R (sortedProducts (fun i => (u i : A) - 1) xs) := by
  classical
  induction xs with
  | nil =>
    apply Submodule.subset_span
    exact ⟨[], by simp, by simp, rfl⟩
  | cons i xs ih =>
    obtain ⟨hfront, htail⟩ := List.pairwise_cons.mp hxs
    have hm := Submodule.mul_mem_mul
      (unit_zpow_mem_span_powers (R := R) (u i) (hu i) (z i)) (ih htail)
    rw [Submodule.span_mul_span] at hm
    change (u i ^ z i : Aˣ).val * (xs.map fun j => ((u j ^ z j : Aˣ) : A)).prod ∈ _
    apply Submodule.span_mono _ hm
    rintro _ ⟨p, ⟨k, rfl⟩, q, ⟨ys, hys, hsub, rfl⟩, rfl⟩
    refine ⟨List.replicate k i ++ ys, ?_, ?_, ?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨List.pairwise_replicate_of_refl, hys, ?_⟩
      intro a ha b hb
      have ha' : a = i := List.eq_of_mem_replicate ha
      subst a
      exact hfront b (hsub b hb)
    · intro a ha
      obtain ha | ha := List.mem_append.mp ha
      · exact List.mem_cons.mpr (Or.inl (List.eq_of_mem_replicate ha))
      · exact List.mem_cons_of_mem _ (hsub a ha)
    · simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]

theorem sorted_unit_powers_mem_span (u : ι → Aˣ)
    (hu : ∀ i, IsNilpotent ((u i : A) - 1)) (z : ι → ℤ)
    (xs : List ι) (hxs : xs.Pairwise (· ≤ ·)) :
    (xs.map fun i => ((u i ^ z i : Aˣ) : A)).prod ∈ Submodule.span R
      (Set.range fun e : ι →₀ ℕ =>
        ((e.toMultiset.sort (· ≤ ·)).map fun i => (u i : A) - 1).prod) := by
  classical
  apply Submodule.span_mono _ (unit_list_mem_sortedProducts u hu z xs hxs)
  rintro p ⟨ys, hys, _, rfl⟩
  refine ⟨Multiset.toFinsupp (ys : Multiset ι), ?_⟩
  dsimp only
  rw [Multiset.toFinsupp_toMultiset, Multiset.coe_sort,
    List.mergeSort_eq_self _ hys]

end

end Plotkin
