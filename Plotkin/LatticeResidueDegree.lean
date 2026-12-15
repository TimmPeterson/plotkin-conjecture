import Plotkin.LatticeResidueLift

/-! # Degree of flat lattice lifts modulo a multiple of the lattice -/

namespace Plotkin.BooleanCube

noncomputable section

variable {B : Type*} [AddCommGroup B]

theorem DegreeLE.zsmul_of_mod {m n d : ℕ} (f : Cube ℤ n) (b : B) (hb : m • b = 0)
    (hf : DegreeLE d (fun t => (f t : ZMod m))) :
    DegreeLE d (fun t => f t • b) := by
  let φ : ℤ →+ B :=
    { toFun := fun z => z • b
      map_zero' := zero_smul _ _
      map_add' := fun x y => add_smul x y b }
  have hφ : φ m = 0 := by simpa only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Nat.cast_smul_eq_nsmul] using hb
  simpa only [ZMod.lift_coe] using hf.map (ZMod.lift m ⟨φ, hφ⟩)

end

end Plotkin.BooleanCube

namespace Plotkin

noncomputable section

open BooleanCube

variable {M B ι : Type*} [AddCommGroup M] [AddCommGroup B] [Fintype ι]
variable {K : Submodule ℤ M} {n : ℕ} (b : Module.Basis.SmithNormalForm K ι n)
variable (p : ℕ) [Fact p.Prime] (s : ℕ)

theorem zsmul_eq_of_dvd_sub (m : ℕ) (v : B) (hv : m • v = 0) {x y : ℤ}
    (hxy : (m : ℤ) ∣ x - y) : x • v = y • v := by
  apply sub_eq_zero.mp
  rw [← sub_smul]
  obtain ⟨z, hz⟩ := hxy
  rw [hz, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, hv, smul_zero]

theorem smith_residueLift_degree
    (hsat : ∀ (q : ℕ), q.Coprime p → ∀ x : M, q • x ∈ K → x ∈ K)
    (q : M →+ B) (hq : ∀ x ∈ K, q (p ^ s • x) = 0)
    {r d : ℕ} (f g : Cube M r) (hf : DegreeLE d f) (hfg : ∀ t, g t - f t ∈ K)
    (hg : ∀ (i : ι) (l : Fin s), DegreeLE (d * p ^ l.val)
      (fun t => ((((b.bM.repr (g t) i : ZMod (p ^ s)).val / p ^ l.val) % p : ℕ) : ZMod p))) :
    DegreeLE (d * p ^ s * flatDigitExponent p (liftParameter p s))
      (fun t => q (basisResidueLift b.bM p s (g t))) := by
  classical
  have hsum : DegreeLE (d * p ^ s * flatDigitExponent p (liftParameter p s))
      (∑ i : ι, fun t => residueLift p s (b.bM.repr (g t) i) • q (b.bM i)) := by
    apply Filtered.sum
    intro i _
    have hfi : DegreeLE d (fun t => b.bM.repr (f t) i) :=
      hf.map (b.bM.coord i).toAddMonoidHom
    have hpoly := residueLift_degree p s hfi
    let φ : ℤ →+ B :=
      { toFun := fun z => z • q (b.bM i)
        map_zero' := zero_smul _ _
        map_add' := fun x y => add_smul x y _ }
    by_cases hi : i ∈ Set.range b.f
    · obtain ⟨j, rfl⟩ := hi
      let a := padicValNat p (b.a j).natAbs
      have ha : (b.a j).natAbs = p ^ a := smith_diagonal_prime_power b p hsat j
      have heK : p ^ a • b.bM (b.f j) ∈ K := by
        rw [← ha]
        exact smith_natAbs_diagonal_mem b j
      have hz : p ^ (s + a) • q (b.bM (b.f j)) = 0 := by
        rw [← map_nsmul, pow_add, mul_nsmul, smul_comm]
        exact hq _ heK
      by_cases has : a < s
      · have ht : s + a ≤ liftParameter p s + 1 := by unfold liftParameter; omega
        exact (residueLift_mod_degree_from_digits p s (fun t => b.bM.repr (g t) (b.f j))
          (s + a) ht (hg (b.f j))).zsmul_of_mod _ _ hz
      · have heq (t) : residueLift p s (b.bM.repr (g t) (b.f j)) • q (b.bM (b.f j)) =
            residueLift p s (b.bM.repr (f t) (b.f j)) • q (b.bM (b.f j)) := by
          apply zsmul_eq_of_dvd_sub (p ^ (s + a)) _ hz
          rw [Nat.cast_pow, Nat.add_comm s a]
          apply residueLift_flat p s _ _ a (by omega)
          rw [← Nat.cast_pow, ← ha, Int.natAbs_dvd]
          simpa only [map_sub, Finsupp.sub_apply] using smith_coordinate_dvd b (hfg t) j
        simpa only [heq] using hpoly.map φ
    · have heq (t) : b.bM.repr (g t) i = b.bM.repr (f t) i := by
        have h := b.repr_eq_zero_of_notMem_range ⟨g t - f t, hfg t⟩ hi
        simpa only [map_sub, Finsupp.sub_apply, sub_eq_zero] using h
      simpa only [heq] using hpoly.map φ
  convert hsum using 1
  ext t
  simp only [basisResidueLift, map_sum, map_zsmul, Finset.sum_apply]

end

end Plotkin
