import Plotkin.PrimeSaturation
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Int

/-! # Coordinate membership in integral lattices in Smith normal form -/

namespace Plotkin

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {M ι : Type*} [AddCommGroup M]
variable {K : Submodule ℤ M} {n : ℕ} (b : Module.Basis.SmithNormalForm K ι n)

theorem smith_coordinate_dvd {x : M} (hx : x ∈ K) (i : Fin n) :
    b.a i ∣ b.bM.repr x (b.f i) := by
  let m : K := ⟨x, hx⟩
  refine ⟨b.bN.repr m i, ?_⟩
  have h := b.repr_apply_embedding_eq_repr_smul m (i := i)
  simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using h

theorem smith_mem_iff [Fintype ι] (x : M) : x ∈ K ↔
    (∀ i : Fin n, b.a i ∣ b.bM.repr x (b.f i)) ∧
      (∀ i : ι, i ∉ Set.range b.f → b.bM.repr x i = 0) := by
  classical
  constructor
  · intro hx
    exact ⟨smith_coordinate_dvd b hx, fun i hi => b.repr_eq_zero_of_notMem_range ⟨x, hx⟩ hi⟩
  · rintro ⟨hdiv, hzero⟩
    rw [← b.bM.sum_repr x]
    apply K.sum_mem
    intro i _
    by_cases hi : i ∈ Set.range b.f
    · obtain ⟨j, rfl⟩ := hi
      obtain ⟨z, hz⟩ := hdiv j
      rw [hz, mul_smul, smul_comm, ← b.snf]
      exact K.smul_mem z (b.bN j).property
    · rw [hzero i hi, zero_smul]
      exact K.zero_mem

theorem smith_diagonal_ne_zero (i : Fin n) : b.a i ≠ 0 := by
  intro hi
  have he : (b.bN i : M) = 0 := by rw [b.snf, hi, zero_smul]
  exact b.bN.ne_zero i (Subtype.ext he)

theorem smith_natAbs_diagonal_mem (i : Fin n) :
    (b.a i).natAbs • b.bM (b.f i) ∈ K := by
  have h := (b.bN i).property
  rw [b.snf] at h
  rw [← Nat.cast_smul_eq_nsmul ℤ]
  obtain he | he := Int.natAbs_eq (b.a i)
  · exact he ▸ h
  · have hn := K.neg_mem h
    rw [← neg_smul, he, neg_neg] at hn
    exact hn

theorem smith_diagonal_prime_power (p : ℕ) [Fact p.Prime]
    (hsat : ∀ (q : ℕ), q.Coprime p → ∀ x : M, q • x ∈ K → x ∈ K) (i : Fin n) :
    (b.a i).natAbs = p ^ padicValNat p (b.a i).natAbs := by
  let d := (b.a i).natAbs
  have hd : d ≠ 0 := Int.natAbs_ne_zero.mpr (smith_diagonal_ne_zero b i)
  have hq : (Nat.divMaxPow d p).Coprime p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt hd)).symm
  have hm : p ^ padicValNat p d • b.bM (b.f i) ∈ K := by
    apply hsat (Nat.divMaxPow d p) hq
    rw [← mul_nsmul, Nat.pow_padicValNat_mul_divMaxPow]
    exact smith_natAbs_diagonal_mem b i
  have hdiv := smith_coordinate_dvd b hm i
  have hdiv' : d ∣ p ^ padicValNat p d := by
    simpa only [map_nsmul, Module.Basis.repr_self, Finsupp.nsmul_apply, Finsupp.single_eq_same,
      nsmul_eq_mul, mul_one, Int.dvd_natCast, Int.natAbs_natCast] using hdiv
  exact Nat.dvd_antisymm hdiv' pow_padicValNat_dvd

theorem basis_exists_nsmul_iff [Fintype ι] (e : Module.Basis ι ℤ M) (m : ℕ) (x : M) :
    (∃ y, m • y = x) ↔ ∀ i, (m : ℤ) ∣ e.repr x i := by
  classical
  constructor
  · rintro ⟨y, rfl⟩ i
    refine ⟨e.repr y i, ?_⟩
    simp only [map_nsmul, Finsupp.nsmul_apply, nsmul_eq_mul]
  · intro h
    choose z hz using h
    refine ⟨∑ i, z i • e i, ?_⟩
    rw [Finset.smul_sum, ← e.sum_repr x]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Nat.cast_smul_eq_nsmul ℤ, ← mul_smul, ← hz i]

theorem smith_exists_mem_nsmul_iff [Fintype ι] (m : ℕ) (hm : m ≠ 0) (x : M) :
    (∃ y ∈ K, m • y = x) ↔
      (∀ i : Fin n, (m : ℤ) * b.a i ∣ b.bM.repr x (b.f i)) ∧
      (∀ i : ι, i ∉ Set.range b.f → b.bM.repr x i = 0) := by
  classical
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  constructor
  · rintro ⟨y, hy, rfl⟩
    constructor
    · intro i
      simpa only [map_nsmul, Finsupp.nsmul_apply, nsmul_eq_mul] using
        mul_dvd_mul_left (m : ℤ) (smith_coordinate_dvd b hy i)
    · intro i hi
      simp only [map_nsmul, Finsupp.nsmul_apply,
        b.repr_eq_zero_of_notMem_range ⟨y, hy⟩ hi, nsmul_zero]
  · rintro ⟨hdiv, hzero⟩
    have hall : ∀ i, (m : ℤ) ∣ b.bM.repr x i := by
      intro i
      by_cases hi : i ∈ Set.range b.f
      · obtain ⟨j, rfl⟩ := hi
        exact dvd_trans (dvd_mul_right _ _) (hdiv j)
      · rw [hzero i hi]
        exact dvd_zero _
    obtain ⟨y, rfl⟩ := (basis_exists_nsmul_iff b.bM m x).mpr hall
    refine ⟨y, (smith_mem_iff b y).mpr ⟨?_, ?_⟩, rfl⟩
    · intro i
      have h := hdiv i
      simp only [map_nsmul, Finsupp.nsmul_apply, nsmul_eq_mul] at h
      exact (mul_dvd_mul_iff_left hmZ).mp h
    · intro i hi
      have h := hzero i hi
      simp only [map_nsmul, Finsupp.nsmul_apply, nsmul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hmZ

end

end Plotkin
