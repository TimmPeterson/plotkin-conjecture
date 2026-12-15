import Plotkin.Sharp.Lattice

/-!
# The bilinear congruence

We use a bilinear map directly in place of its factorization through a tensor
product. The Witt sum below packages the correction depending on the two
normalized coordinates. This gives a pointwise invariant to which we can apply
the existing Boolean-cube separation theorem.
-/

namespace Plotkin.Sharp

noncomputable section

open BooleanCube

variable {E T ι : Type*} [AddCommGroup E] [AddCommGroup T]

theorem degree_bilinear (B : E →ₗ[ℤ] E →ₗ[ℤ] T)
    {n d e : ℕ} {f g : Cube E n} (hf : DegreeLE d f) (hg : DegreeLE e g) :
    DegreeLE (d + e) (fun t => B (f t) (g t)) := by
  suffices ∀ {i j : ℕ}, Filtered (degreeFiltration E d) i f →
      Filtered (degreeFiltration E e) j g →
      Filtered (degreeFiltration T (d + e)) (i + j) (fun t => B (f t) (g t)) from
    this hf hg
  clear hf hg
  intro i j h₁ h₂
  induction n generalizing i j with
  | zero =>
    by_cases hi : i ≤ d
    · by_cases hj : j ≤ e
      · simp [Filtered, degreeFiltration, Nat.add_le_add hi hj]
      · simp only [Filtered, degreeFiltration, if_neg hj, AddSubgroup.mem_bot] at h₂
        simp [Filtered, h₂]
    · simp only [Filtered, degreeFiltration, if_neg hi, AddSubgroup.mem_bot] at h₁
      simp [Filtered, h₁]
  | succ n ih =>
    refine ⟨ih h₁.1 h₂.1, ?_⟩
    have hl := ih (h₁.face_true (degreeFiltration_antitone d)) h₂.2
    have hr := ih h₁.2 h₂.1
    rw [← Nat.add_assoc] at hl
    rw [Nat.add_right_comm] at hr
    convert hl.add hr using 1
    funext t
    simp only [face, Pi.add_apply, Pi.sub_apply, map_sub, LinearMap.sub_apply]
    abel

variable {J : Submodule ℤ E} {k : ℕ} [Fintype ι]
variable (b : Module.Basis.SmithNormalForm J ι k)
variable (p : ℕ) [Fact p.Prime] (s : ℕ)

theorem start_sub {x y : E} {j : ℕ} (hj : j < s)
    (hd : x - y ∈ J) (hp : x - y ∈ times (p ^ s) (⊤ : Submodule ℤ E)) :
    start b p j (s - 1) x - start b p j (s - 1) y ∈ precision J p s j := by
  unfold start
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i hi
  have hij := Finset.mem_range.mp hi
  exact precision_le p (i := i) (t := s - 1) (by omega) (by omega)
    (block_sub b p (by omega) hd (times_mono (pow_dvd_pow _ (by omega)) hp))

theorem start_lift {n d j : ℕ} {z : Cube E n} (hz : Controlled J p s d z) (hj : j < s) :
    ∃ a : Cube E n, DegreeLE (d * p ^ (s - 1)) a ∧
      ∀ e, start b p j (s - 1) (z e) - a e ∈ precision J p s j := by
  classical
  have h (i : ℕ) (hi : i < j) :=
    block_lift b p (i := i) (t := s - 1) hz (by omega) (by omega)
  choose! a ha he using h
  refine ⟨∑ i ∈ Finset.range j, a i,
    Filtered.sum _ _ (fun i hi => ha i (Finset.mem_range.mp hi)), ?_⟩
  intro e
  rw [start, Finset.sum_apply, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i hi
  have hij := Finset.mem_range.mp hi
  exact precision_le p (i := i) (t := s - 1) (by omega) (by omega) (he i hij e)

variable (B : E →ₗ[ℤ] E →ₗ[ℤ] T)

structure Kills (J : Submodule ℤ E) (m : ℕ) (B : E →ₗ[ℤ] E →ₗ[ℤ] T) : Prop where
  left : ∀ x ∈ J, ∀ y, m • B x y = 0
  right : ∀ x, ∀ y ∈ J, m • B x y = 0

def cross (X x y : E) : T :=
  ∑ j ∈ Finset.range s, B (block b p j s y) (X - start b p j (s - 1) x)

@[simp]
theorem cross_zero (X x : E) : cross b p s B X x 0 = 0 := by
  simp [cross]

variable {B p s} (hB : Kills J (p ^ s) B)

include hB

omit [Fact p.Prime] in
theorem Kills.right_zero {u v : E} (hu : u ∈ times (p ^ s) (⊤ : Submodule ℤ E))
    (hv : v ∈ J) : B u v = 0 := by
  obtain ⟨z, rfl⟩ := mem_times_top.mp hu
  rw [map_nsmul, LinearMap.smul_apply]
  exact hB.right _ _ hv

omit [Fact p.Prime] in
theorem Kills.cancel {X x y y' a a' : E} {j : ℕ} (hj : j < s) (hX : X - x ∈ J)
    (hy : y ∈ times (p ^ j) (⊤ : Submodule ℤ E))
    (ha : x - a ∈ times (p ^ j) (⊤ : Submodule ℤ E))
    (hyy : y - y' ∈ precision J p s j) (haa : a - a' ∈ precision J p s j) :
    B y (X - a) = B y' (X - a') := by
  have hy' : y' ∈ times (p ^ j) (⊤ : Submodule ℤ E) := by
    have h := times_mono (pow_dvd_pow p hj.le) hyy.1
    simpa only [sub_sub_cancel] using Submodule.sub_mem _ hy h
  have h₁ := hB.right_zero hyy.1 hX
  have h₂ : B (y - y') (x - a) = 0 := by
    obtain ⟨u, hu, he⟩ := mem_times.mp hyy.2
    obtain ⟨v, hv⟩ := mem_times_top.mp ha
    rw [← he, ← hv, map_nsmul B, LinearMap.smul_apply, map_nsmul, ← mul_smul,
      ← pow_add, Nat.sub_add_cancel hj.le]
    exact hB.left _ hu _
  have h₃ : B y' (a - a') = 0 := by
    obtain ⟨u, he⟩ := mem_times_top.mp hy'
    obtain ⟨v, hv, he'⟩ := mem_times.mp haa.2
    rw [← he, ← he', map_nsmul B, LinearMap.smul_apply, map_nsmul, ← mul_smul,
      ← pow_add, Nat.add_sub_of_le hj.le]
    exact hB.right _ _ hv
  apply sub_eq_zero.mp
  calc
    _ = B (y - y') (X - x) + B (y - y') (x - a) - B y' (a - a') := by
      simp only [map_sub, LinearMap.sub_apply]
      abel
    _ = 0 := by rw [h₁, h₂, h₃]; abel

theorem cross_congr {X x x' y y' : E} (hX : X - x ∈ J)
    (hxx : x - x' ∈ J) (hyy : y - y' ∈ J)
    (hx : x - x' ∈ times (p ^ s) (⊤ : Submodule ℤ E))
    (hy : y - y' ∈ times (p ^ s) (⊤ : Submodule ℤ E)) :
    cross b p s B X x y = cross b p s B X x' y' := by
  apply Finset.sum_congr rfl
  intro j hj
  have hjs := Finset.mem_range.mp hj
  apply hB.cancel hjs hX (block_mem b p _ _ _) (sub_start_mem b p (by omega) x)
  · apply precision_le p (i := j) (t := s) (by omega) le_rfl
    exact block_sub b p hjs.le hyy (times_mono (pow_dvd_pow _ hjs) hy)
  · exact start_sub b p s hjs hxx hx

theorem cross_sub {X X' x y : E} (hX : X - X' ∈ J) :
    cross b p s B X x y - cross b p s B X' x y = B y (X - X') := by
  have h := hB.right_zero (sub_start_mem b p (j := s) (t := s) (by omega) y) hX
  rw [map_sub B, LinearMap.sub_apply, sub_eq_zero] at h
  rw [cross, cross, ← Finset.sum_sub_distrib, h, start, map_sum B, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [← map_sub, sub_sub_sub_cancel_right]

theorem cross_degree {n d : ℕ} {X x y : Cube E n} (hX : DegreeLE d X)
    (hx : Controlled J p s d x) (hy : Controlled J p s d y) (he : ∀ t, X t - x t ∈ J) :
    DegreeLE (d * p ^ s + d * p ^ (s - 1)) (fun t => cross b p s B (X t) (x t) (y t)) := by
  have h : DegreeLE (d * p ^ s + d * p ^ (s - 1))
      (∑ j ∈ Finset.range s, fun t =>
        B (block b p j s (y t)) (X t - start b p j (s - 1) (x t))) := by
    apply Filtered.sum
    intro j hj
    have hjs := Finset.mem_range.mp hj
    obtain ⟨a, ha, hea⟩ := start_lift b p s hx hjs
    obtain ⟨u, hu, heu⟩ := block_lift b p hy hjs hjs.le
    have hw := hX.mono (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos (s - 1)))
    have hpoly := degree_bilinear B hu (hw.sub ha)
    unfold DegreeLE at hpoly
    convert hpoly using 1
    funext t
    exact hB.cancel hjs (he t) (block_mem b p _ _ _) (sub_start_mem b p (by omega) _)
      (precision_le p (i := j) (t := s) (by omega) le_rfl (heu t)) (hea t)
  convert h using 1
  funext t
  rw [cross, Finset.sum_apply]

end

end Plotkin.Sharp
