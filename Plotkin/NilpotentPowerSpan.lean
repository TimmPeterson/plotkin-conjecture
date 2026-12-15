import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Algebra.Operations

/-! # Integral polynomial expansions of powers of unipotent units -/

namespace Plotkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

theorem unit_zpow_mem_adjoin (u : Aˣ) (hu : IsNilpotent ((u : A) - 1)) (z : ℤ) :
    ((u ^ z : Aˣ) : A) ∈ Algebra.adjoin R {((u : A) - 1)} := by
  let S := Algebra.adjoin R {((u : A) - 1)}
  let y : S := ⟨(u : A) - 1, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hy : IsNilpotent y := (IsNilpotent.map_iff (f := S.val) Subtype.val_injective).mp hu
  let v : Sˣ := hy.isUnit_one_add.unit
  have hv : (v : S) = 1 + y := IsUnit.unit_spec _
  have he : Units.map S.val.toMonoidHom v = u := by
    apply Units.ext
    change ((v : S) : A) = (u : A)
    rw [hv]
    change 1 + ((u : A) - 1) = (u : A)
    abel
  have hm : ((Units.map S.val.toMonoidHom (v ^ z) : Aˣ) : A) ∈ S := (v ^ z).val.property
  rw [map_zpow, he] at hm
  exact hm

theorem unit_zpow_mem_span_powers (u : Aˣ) (hu : IsNilpotent ((u : A) - 1)) (z : ℤ) :
    ((u ^ z : Aˣ) : A) ∈ Submodule.span R (Set.range fun n : ℕ => ((u : A) - 1) ^ n) := by
  have h := unit_zpow_mem_adjoin (R := R) u hu z
  change ((u ^ z : Aˣ) : A) ∈ (Algebra.adjoin R {((u : A) - 1)}).toSubmodule at h
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers] at h
  exact h

theorem span_powers_eq_span_fin {y : A} {c : ℕ} (hy : y ^ (c + 1) = 0) :
    Submodule.span R (Set.range fun n : ℕ => y ^ n) =
      Submodule.span R (Set.range fun i : Fin (c + 1) => y ^ i.val) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change y ^ n ∈ _
    by_cases hn : n < c + 1
    · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
    · rw [pow_eq_zero_of_le (by omega : c + 1 ≤ n) hy]
      exact Submodule.zero_mem _
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩

theorem unit_zpow_mem_span_fin (u : Aˣ) {c : ℕ} (hu : ((u : A) - 1) ^ (c + 1) = 0) (z : ℤ) :
    ((u ^ z : Aˣ) : A) ∈
      Submodule.span R (Set.range fun i : Fin (c + 1) => ((u : A) - 1) ^ i.val) := by
  rw [← span_powers_eq_span_fin hu]
  exact unit_zpow_mem_span_powers u ⟨c + 1, hu⟩ z

theorem ordered_product_mem_span_powers {n : ℕ} (a y : Fin n → A)
    (ha : ∀ i, a i ∈ Submodule.span R (Set.range fun k : ℕ => y i ^ k)) :
    (List.ofFn a).prod ∈ Submodule.span R
      (Set.range fun e : Fin n → ℕ => (List.ofFn fun i => y i ^ e i).prod) := by
  classical
  induction n with
  | zero =>
    apply Submodule.subset_span
    refine ⟨Fin.elim0, ?_⟩
    simp
  | succ n ih =>
    have ht := ih (fun i => a i.succ) (fun i => y i.succ) (fun i => ha i.succ)
    have hm := Submodule.mul_mem_mul (ha 0) ht
    rw [Submodule.span_mul_span] at hm
    rw [List.ofFn_succ, List.prod_cons]
    apply Submodule.span_mono _ hm
    rintro _ ⟨p, ⟨k, rfl⟩, q, ⟨e, rfl⟩, rfl⟩
    exact ⟨Fin.cons k e, by simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]⟩

theorem ordered_unit_powers_mem_span {n : ℕ} (u : Fin n → Aˣ)
    (hu : ∀ i, IsNilpotent ((u i : A) - 1)) (z : Fin n → ℤ) :
    (List.ofFn fun i => ((u i ^ z i : Aˣ) : A)).prod ∈ Submodule.span R
      (Set.range fun e : Fin n → ℕ => (List.ofFn fun i => ((u i : A) - 1) ^ e i).prod) :=
  ordered_product_mem_span_powers _ _ fun i => unit_zpow_mem_span_powers (u i) (hu i) (z i)

end

end Plotkin
