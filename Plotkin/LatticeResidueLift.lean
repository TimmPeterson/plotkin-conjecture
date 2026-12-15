import Plotkin.SmithCoordinates
import Plotkin.IntegralResidueLift

/-! # Flat residue lifts in coordinates of an integral lattice -/

namespace Plotkin

noncomputable section

open scoped BigOperators

variable {M ι : Type*} [AddCommGroup M] [Fintype ι]

def basisResidueLift (e : Module.Basis ι ℤ M) (p s : ℕ) [Fact p.Prime] (x : M) : M :=
  ∑ i, residueLift p s (e.repr x i) • e i

theorem basisResidueLift_coordinate (e : Module.Basis ι ℤ M) (p s : ℕ) [Fact p.Prime]
    (x : M) (i : ι) : e.repr (basisResidueLift e p s x) i = residueLift p s (e.repr x i) := by
  classical
  simp [basisResidueLift, map_sum, Finsupp.finset_sum_apply, Finsupp.single_apply]

theorem basisResidueLift_zero (e : Module.Basis ι ℤ M) (p s : ℕ) [Fact p.Prime] :
    basisResidueLift e p s 0 = 0 := by
  simp [basisResidueLift, residueLift_zero]

theorem basisResidueLift_sub_nsmul (e : Module.Basis ι ℤ M) (p s : ℕ) [Fact p.Prime]
    (x : M) : ∃ y, p ^ s • y = basisResidueLift e p s x - x := by
  apply (basis_exists_nsmul_iff e _ _).mpr
  intro i
  rw [map_sub, Finsupp.sub_apply, basisResidueLift_coordinate]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ s)).mp
  rw [Int.cast_sub, residueLift_mod, sub_self]

variable {K : Submodule ℤ M} {n : ℕ} (b : Module.Basis.SmithNormalForm K ι n)
variable (p : ℕ) [Fact p.Prime] (s : ℕ)

theorem smith_residueLift_sub
    (hsat : ∀ (q : ℕ), q.Coprime p → ∀ x : M, q • x ∈ K → x ∈ K)
    (x y : M) (hK : x - y ∈ K) (hm : ∃ z, p ^ s • z = x - y) :
    ∃ z ∈ K, p ^ s • z = basisResidueLift b.bM p s x - basisResidueLift b.bM p s y := by
  classical
  apply (smith_exists_mem_nsmul_iff b (p ^ s) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) _).mpr
  constructor
  · intro i
    rw [map_sub, Finsupp.sub_apply, basisResidueLift_coordinate, basisResidueLift_coordinate]
    let a := padicValNat p (b.a i).natAbs
    have ha : (b.a i).natAbs = p ^ a := smith_diagonal_prime_power b p hsat i
    have hx : (p : ℤ) ^ a ∣ b.bM.repr x (b.f i) - b.bM.repr y (b.f i) := by
      rw [← Nat.cast_pow, ← ha, Int.natAbs_dvd]
      simpa only [map_sub, Finsupp.sub_apply] using smith_coordinate_dvd b hK i
    have hy : (p : ℤ) ^ s ∣ b.bM.repr x (b.f i) - b.bM.repr y (b.f i) := by
      simpa only [Nat.cast_pow, map_sub, Finsupp.sub_apply] using
        (basis_exists_nsmul_iff b.bM (p ^ s) (x - y)).mp hm (b.f i)
    have hflat : (p : ℤ) ^ (s + a) ∣
        residueLift p s (b.bM.repr x (b.f i)) - residueLift p s (b.bM.repr y (b.f i)) := by
      by_cases hsa : s ≤ a
      · simpa only [Nat.add_comm] using residueLift_flat p s _ _ a hsa hx
      · exact (pow_dvd_pow (p : ℤ) (by omega : s + a ≤ s + s)).trans
          (residueLift_flat p s _ _ s le_rfl hy)
    rw [← Int.natAbs_dvd, Int.natAbs_mul, Int.natAbs_natCast, ha,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← pow_add]
    exact hflat
  · intro i hi
    rw [map_sub, Finsupp.sub_apply, basisResidueLift_coordinate, basisResidueLift_coordinate]
    have hzero := b.repr_eq_zero_of_notMem_range ⟨x - y, hK⟩ hi
    simp only [map_sub, Finsupp.sub_apply, sub_eq_zero] at hzero
    rw [hzero, sub_self]

theorem smith_residueLift_mem
    (hsat : ∀ (q : ℕ), q.Coprime p → ∀ x : M, q • x ∈ K → x ∈ K)
    (x : M) (hK : x ∈ K) (hm : ∃ z, p ^ s • z = x) :
    ∃ z ∈ K, p ^ s • z = basisResidueLift b.bM p s x := by
  simpa only [sub_zero, basisResidueLift_zero] using
    smith_residueLift_sub b p s hsat x 0 (by simpa only [sub_zero] using hK)
      (by simpa only [sub_zero] using hm)

end

end Plotkin
