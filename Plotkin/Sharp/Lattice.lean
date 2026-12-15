import Plotkin.Sharp.Witt
import Plotkin.SmithCoordinates

/-! # Witt sums in Smith coordinates of an integral lattice -/

namespace Plotkin.Sharp

noncomputable section

open BooleanCube

variable {E ι : Type*} [AddCommGroup E] {J : Submodule ℤ E} {k : ℕ}

def times (m : ℕ) (K : Submodule ℤ E) : Submodule ℤ E :=
  K.map (m • LinearMap.id)

theorem mem_times {m : ℕ} {a : E} : a ∈ times m J ↔ ∃ z ∈ J, m • z = a :=
  Submodule.mem_map

theorem mem_times_top {m : ℕ} {a : E} :
    a ∈ times m (⊤ : Submodule ℤ E) ↔ ∃ z, m • z = a := by
  simp only [mem_times, Submodule.mem_top, true_and]

theorem times_mono {m n : ℕ} (h : m ∣ n) : times n J ≤ times m J := by
  obtain ⟨r, rfl⟩ := h
  rintro a ⟨z, hz, rfl⟩
  exact mem_times.mpr ⟨r • z, J.toAddSubgroup.nsmul_mem hz _, (mul_smul m r z).symm⟩

theorem times_le (m : ℕ) : times m J ≤ J := by
  rintro a ⟨z, hz, rfl⟩
  exact J.toAddSubgroup.nsmul_mem hz m

/-- Each ambient basis vector has one Smith divisor, taken to be zero
outside the image of the basis of the submodule. -/
theorem smith_divisor (b : Module.Basis.SmithNormalForm J ι k) (i : ι) :
    ∃ d : ℕ, d • b.bM i ∈ J ∧ ∀ z ∈ J, (d : ℤ) ∣ b.bM.repr z i := by
  by_cases hi : i ∈ Set.range b.f
  · obtain ⟨j, rfl⟩ := hi
    exact ⟨_, smith_natAbs_diagonal_mem b j, fun z hz =>
      Int.natAbs_dvd.mpr (smith_coordinate_dvd b hz j)⟩
  · refine ⟨0, by simp, fun z hz => ?_⟩
    rw [b.repr_eq_zero_of_notMem_range ⟨z, hz⟩ hi]
    exact dvd_zero _

theorem smul_mem_times {m d : ℕ} {v : E} {z : ℤ}
    (hd : d • v ∈ J) (hz : (m : ℤ) * d ∣ z) : z • v ∈ times m J := by
  obtain ⟨a, rfl⟩ := hz
  rw [mul_comm _ a, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact (times m J).smul_mem a (mem_times.mpr ⟨_, hd, rfl⟩)

theorem smul_mem_times_top {m : ℕ} {v : E} {z : ℤ}
    (hz : (m : ℤ) ∣ z) : z • v ∈ times m (⊤ : Submodule ℤ E) := by
  obtain ⟨a, rfl⟩ := hz
  rw [mul_smul, Nat.cast_smul_eq_nsmul]
  exact mem_times_top.mpr ⟨_, rfl⟩

variable [Fintype ι] (b : Module.Basis.SmithNormalForm J ι k)
variable (p : ℕ) [Fact p.Prime]

def block (i t : ℕ) (x : E) : E := ∑ r, piece p i t (b.bM.repr x r) • b.bM r

def start (j t : ℕ) (x : E) : E := ∑ i ∈ Finset.range j, block b p i t x

@[simp]
theorem block_zero (i t : ℕ) : block b p i t 0 = 0 := by
  simp [block, piece_zero]

@[simp]
theorem start_zero (j t : ℕ) : start b p j t 0 = 0 := by
  simp [start]

theorem block_mem (i t : ℕ) (x : E) :
    block b p i t x ∈ times (p ^ i) (⊤ : Submodule ℤ E) := by
  apply Submodule.sum_mem
  intro r _
  apply smul_mem_times_top
  rw [Nat.cast_pow]
  exact term_dvd p i t _

theorem sub_start_mem {j t : ℕ} (hj : j ≤ t + 1) (x : E) :
    x - start b p j t x ∈ times (p ^ j) (⊤ : Submodule ℤ E) := by
  unfold start block
  rw [Finset.sum_comm]
  nth_rw 1 [← b.bM.sum_repr x]
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro r _
  rw [← Finset.sum_smul, ← sub_smul]
  apply smul_mem_times_top
  rw [Nat.cast_pow]
  exact tail_dvd p hj _

/-- Precision in two lattices. The power on `J` decreases with the index
of the Witt component. -/
def precision (K : Submodule ℤ E) (p s j : ℕ) :=
  times (p ^ s) (⊤ : Submodule ℤ E) ⊓ times (p ^ (s - j)) K

omit [Fact p.Prime] in
theorem precision_le {i j s t : ℕ} (hst : s ≤ t + 1) (hij : s - j ≤ t - i) :
    precision J p (t + 1) (i + 1) ≤ precision J p s j :=
  inf_le_inf (times_mono (pow_dvd_pow _ hst)) (times_mono (pow_dvd_pow _ (by omega)))

omit [Fact p.Prime] in
theorem smul_mem_precision {t i d : ℕ} {v : E} (hd : d • v ∈ J)
    {z : ℤ} (hz : (p : ℤ) ^ (t + 1) ∣ z ∧ (p : ℤ) ^ (t - i) * d ∣ z) :
    z • v ∈ precision J p (t + 1) (i + 1) := by
  constructor
  · apply smul_mem_times_top
    rw [Nat.cast_pow]
    exact hz.1
  · apply smul_mem_times hd
    rw [Nat.cast_pow, Nat.add_sub_add_right]
    exact hz.2

theorem block_sub {x y : E} {i t : ℕ} (hit : i ≤ t)
    (hd : x - y ∈ J) (hp : x - y ∈ times (p ^ (i + 1)) (⊤ : Submodule ℤ E)) :
    block b p i t x - block b p i t y ∈ precision J p (t + 1) (i + 1) := by
  unfold block
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro r _
  obtain ⟨d, hv, he⟩ := smith_divisor b r
  have hd' := he _ hd
  have hp' := (basis_exists_nsmul_iff b.bM _ _).mp (mem_times_top.mp hp) r
  rw [map_sub, Finsupp.sub_apply] at hd' hp'
  rw [Nat.cast_pow] at hp'
  rw [← sub_smul]
  exact smul_mem_precision p hv (piece_sub p hd' hit hp')

/-- Bounds on the reductions that enter the lifting lemma. -/
structure Controlled (J : Submodule ℤ E) (p s d : ℕ) {n : ℕ} (z : Cube E n) : Prop where
  base : ∃ f : Cube E n, DegreeLE d f ∧ ∀ e, z e - f e ∈ J
  powers : ∀ (ℓ : E →ₗ[ℤ] ℤ) (i : ℕ), i < s →
    DegreeLE (d * p ^ i) (fun e => (ℓ (z e) : ZMod (p ^ (i + 1))))

theorem block_lift {n d s i t : ℕ} {z : Cube E n} (hz : Controlled J p s d z)
    (his : i < s) (hit : i ≤ t) :
    ∃ a : Cube E n, DegreeLE (d * p ^ t) a ∧
      ∀ e, block b p i t (z e) - a e ∈ precision J p (t + 1) (i + 1) := by
  classical
  obtain ⟨f, hf, he⟩ := hz.base
  have coord (r : ι) : ∃ a : Cube E n, DegreeLE (d * p ^ t) a ∧
      ∀ e, piece p i t (b.bM.repr (z e) r) • b.bM r - a e ∈
        precision J p (t + 1) (i + 1) := by
    obtain ⟨m, hm, hv⟩ := smith_divisor b r
    have hbase : DegreeLE d (fun e => (b.bM.repr (z e) r : ZMod m)) := by
      convert (hf.map (b.bM.coord r).toAddMonoidHom).map (Int.castAddHom (ZMod m)) using 1
      funext e
      symm
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr
      simpa only [map_sub, Finsupp.sub_apply] using hv _ (he e)
    obtain ⟨a, ha, he'⟩ := piece_lift p _ hbase hit
      (fun j hj => hz.powers (b.bM.coord r) j (hj.trans_lt his))
    refine ⟨_, ha.map (zmultiplesHom E (b.bM r)), fun e => ?_⟩
    change _ - a e • b.bM r ∈ _
    rw [← sub_smul]
    exact smul_mem_precision p hm (he' e)
  choose a ha he' using coord
  refine ⟨∑ r, a r, Filtered.sum _ _ (fun r _ => ha r), fun e => ?_⟩
  rw [block, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ (fun r _ => he' r e)

end

end Plotkin.Sharp
