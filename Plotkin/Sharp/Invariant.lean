import Plotkin.Sharp.Correction
import Plotkin.Sharp.Cross
import Plotkin.FlatClass

/-! # A coset invariant modulo a multiple of the relation ideal

The correction is on the right, following the normalization in this library.
The order of the two arguments of the bilinear pairing is therefore the
reverse of the order for a left correction.
-/

namespace Plotkin.Sharp

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BooleanCube

variable {G A D E : Type*} [Group G] [Ring A] [Ring D] [AddCommGroup E]

/-- Comparison of the two truncations and their modular reduction. -/
structure Comparison (N : Subgroup G) (I : Ideal A) [I.IsTwoSided]
    (J : Submodule ℤ E) (D : Type*) [Ring D] (m : ℕ) where
  ρ : G →* A
  reduce : A →+* D
  project : A →ₗ[ℤ] E
  ann : Annihilates I reduce m
  rel : ∀ u ∈ N, ρ u - 1 ∈ I
  image : ∀ a ∈ I, project a ∈ J
  kernel : ∀ a, reduce a = 0 → project a ∈ times m (⊤ : Submodule ℤ E)
  pair : E →ₗ[ℤ] E →ₗ[ℤ] (A ⧸ multipleIdeal m I)
  kills : Kills J m pair
  product : ∀ g h, pair (project (ρ g - 1)) (project (ρ h - 1)) =
    Ideal.Quotient.mk (multipleIdeal m I) ((ρ g - 1) * (ρ h - 1))

namespace Comparison

variable {N : Subgroup G} {I : Ideal A} [I.IsTwoSided] {J : Submodule ℤ E}
variable {m : ℕ} (C : Comparison N I J D m)

def q : A →+* A ⧸ multipleIdeal m I := Ideal.Quotient.mk _

def x (g : G) : E := C.project (C.ρ g - 1)

@[simp] theorem x_one : C.x 1 = 0 := by simp [x]

theorem sub_rel {a b : G} (hab : a⁻¹ * b ∈ N) : C.ρ b - C.ρ a ∈ I := by
  have h := I.mul_mem_left (C.ρ a) (C.rel _ hab)
  rwa [mul_sub, ← map_mul, mul_inv_cancel_left, mul_one] at h

theorem sub_image {a b : G} (hab : C.ρ b - C.ρ a ∈ I) : C.x b - C.x a ∈ J := by
  rw [x, x, ← map_sub, sub_sub_sub_cancel_right]
  exact C.image _ hab

theorem sub_kernel {a b : G} (hab : C.reduce (C.ρ b) = C.reduce (C.ρ a)) :
    C.x b - C.x a ∈ times m (⊤ : Submodule ℤ E) := by
  rw [x, x, ← map_sub, sub_sub_sub_cancel_right]
  exact C.kernel _ (by rw [map_sub, hab, sub_self])

theorem inv_eq {R : Type*} [Ring R] (f : A →+* R)
    {a b : G} (h : f (C.ρ a) = f (C.ρ b)) : f (C.ρ a⁻¹) = f (C.ρ b⁻¹) := by
  calc
    _ = f (C.ρ a⁻¹) * (f (C.ρ b) * f (C.ρ b⁻¹)) := by
      rw [← map_mul f (C.ρ b), ← map_mul C.ρ, mul_inv_cancel, map_one, map_one, mul_one]
    _ = _ := by
      rw [← mul_assoc, ← h, ← map_mul f (C.ρ a⁻¹), ← map_mul C.ρ, inv_mul_cancel,
        map_one, map_one, one_mul]

theorem inv_sub_rel {a b : G} (h : C.ρ b - C.ρ a ∈ I) : C.ρ b⁻¹ - C.ρ a⁻¹ ∈ I :=
  Ideal.Quotient.eq.mp (C.inv_eq (Ideal.Quotient.mk I) (Ideal.Quotient.eq.mpr h))

theorem mul_reduced {a b : G} (ha : C.reduce (C.ρ a) = 1) (hb : b ∈ N) :
    q (I := I) (m := m) (C.ρ (a * b) - 1) =
      q (C.ρ a - 1) + q (C.ρ b - 1) := by
  rw [← map_add]
  apply Ideal.Quotient.eq.mpr
  have h := C.ann.left (C.ρ a - 1) (by rw [map_sub, map_one, ha, sub_self]) _ (C.rel _ hb)
  rw [map_mul]
  convert h using 1
  noncomm_ring

/-- Additive image of the relations whose reduction is trivial. -/
def relations : AddSubgroup (A ⧸ multipleIdeal m I) where
  carrier := {z | ∃ g ∈ N, C.reduce (C.ρ g) = 1 ∧ q (C.ρ g - 1) = z}
  zero_mem' := ⟨1, N.one_mem, by simp, by simp⟩
  add_mem' := by
    rintro u v ⟨a, ha, h₁, rfl⟩ ⟨b, hb, h₂, rfl⟩
    exact ⟨a * b, N.mul_mem ha hb, by rw [map_mul, map_mul, h₁, h₂, one_mul],
      C.mul_reduced h₁ hb⟩
  neg_mem' := by
    rintro u ⟨a, ha, h₁, rfl⟩
    refine ⟨a⁻¹, N.inv_mem ha, ?_, ?_⟩
    · simpa only [inv_one, map_one] using C.inv_eq C.reduce
        (a := a) (b := 1) (by rw [h₁, map_one, map_one])
    · have h := C.mul_reduced h₁ (N.inv_mem ha)
      rw [mul_inv_cancel, map_one, sub_self, map_zero] at h
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)

instance relationsNormal : C.relations.Normal := AddSubgroup.normal_of_comm _

theorem sub_pair (a b g : G) :
    C.pair (C.x g⁻¹) (C.x b - C.x a) =
      q (C.ρ (g⁻¹ * b) - C.ρ (g⁻¹ * a)) - q (C.ρ b - C.ρ a) := by
  rw [map_sub, x, x, x, C.product, C.product, map_mul C.ρ, map_mul C.ρ]
  unfold q
  rw [← map_sub, ← map_sub]
  congr 1
  noncomm_ring

variable {ι : Type*} [Fintype ι] {k : ℕ}
variable (b : Module.Basis.SmithNormalForm J ι k)
variable {p s : ℕ} [Fact p.Prime] (C : Comparison N I J D (p ^ s))

def value (g : G) : A ⧸ multipleIdeal (p ^ s) I :=
  q (C.ρ g - 1) + cross b p s C.pair (C.x g) (C.x g) (C.x g⁻¹)

def invariant (g : G) : (A ⧸ multipleIdeal (p ^ s) I) ⧸ C.relations :=
  QuotientAddGroup.mk' _ (C.value b g)

@[simp] theorem value_one : C.value b 1 = 0 := by simp [value]

@[simp] theorem invariant_one : C.invariant b 1 = 0 := by simp [invariant]

theorem value_sub {a g : G} (hI : C.ρ g - C.ρ a ∈ I)
    (hφ : C.reduce (C.ρ g) = C.reduce (C.ρ a)) :
    C.value b g - C.value b a = q (C.ρ (a⁻¹ * g) - 1) := by
  have hx := C.sub_image hI
  have he := cross_congr b C.kills (X := C.x g) (by rw [sub_self]; exact J.zero_mem)
    hx (C.sub_image (C.inv_sub_rel hI)) (C.sub_kernel hφ) (C.sub_kernel (C.inv_eq C.reduce hφ))
  have hs := cross_sub b C.kills (x := C.x a) (y := C.x a⁻¹) hx
  rw [C.sub_pair, inv_mul_cancel, map_one] at hs
  rw [value, value, he, add_sub_add_comm, hs, ← map_sub, sub_sub_sub_cancel_right]
  abel

theorem invariant_eq {a g : G} (ha : a⁻¹ * g ∈ N)
    (hφ : C.reduce (C.ρ g) = C.reduce (C.ρ a)) :
    C.invariant b g = C.invariant b a := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [C.value_sub b (C.sub_rel ha) hφ]
  exact ⟨a⁻¹ * g, ha, by rw [map_mul, map_mul, hφ, ← map_mul, ← map_mul, inv_mul_cancel,
    map_one, map_one], rfl⟩

theorem separates (g : G) (hgI : C.ρ g - 1 ∈ I) (hgφ : C.reduce (C.ρ g) = 1)
    (hg : C.invariant b g = 0) : ∃ r ∈ N, C.ρ (g * r⁻¹) - 1 ∈ multipleIdeal (p ^ s) I := by
  have h : C.value b g ∈ C.relations := (QuotientAddGroup.eq_zero_iff _).mp hg
  have he := C.value_sub b (a := 1) (g := g) (by rwa [map_one]) (by rwa [map_one, map_one])
  rw [value_one, sub_zero, inv_one, one_mul] at he
  rw [he] at h
  obtain ⟨r, hr, _, hgr⟩ := h
  refine ⟨r, hr, ?_⟩
  have hm := Ideal.Quotient.eq.mp hgr.symm
  rw [sub_sub_sub_cancel_right] at hm
  have hmul := Ideal.mul_mem_right (C.ρ r⁻¹) _ hm
  rwa [sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one] at hmul

theorem value_mul (f r : G) (hr : r ∈ N) :
    C.value b (f * r) = q (C.ρ f - C.ρ r⁻¹) +
      cross b p s C.pair (C.x f) (C.x (f * r)) (C.x (f * r)⁻¹) := by
  have hx := C.sub_image (C.sub_rel (a := f) (b := f * r) (by simpa using hr))
  have hs := cross_sub b C.kills (x := C.x (f * r)) (y := C.x (f * r)⁻¹) hx
  rw [C.sub_pair, inv_mul_cancel, map_one, show (f * r)⁻¹ * f = r⁻¹ by group] at hs
  rw [value, sub_eq_iff_eq_add.mp hs]
  simp only [map_sub]
  abel

theorem invariant_degree {n d : ℕ} (f r : Cube G n) (hr : ∀ t, r t ∈ N)
    (hf : DegreeLE (d * p ^ s + d * p ^ (s - 1)) (fun t => C.ρ (f t)))
    (hri : DegreeLE (d * p ^ s + d * p ^ (s - 1))
      (fun t => q (I := I) (m := p ^ s) (C.ρ (r t)⁻¹)))
    (hX : DegreeLE d (fun t => C.x (f t)))
    (hx : Controlled J p s d (fun t => C.x (f t * r t)))
    (hy : Controlled J p s d (fun t => C.x (f t * r t)⁻¹)) :
    DegreeLE (d * p ^ s + d * p ^ (s - 1)) (fun t => C.invariant b (f t * r t)) := by
  have he (t) : C.x (f t) - C.x (f t * r t) ∈ J :=
    C.sub_image (C.sub_rel (by simpa using N.inv_mem (hr t)))
  have hc := cross_degree b C.kills hX hx hy he
  have h := ((hf.map (q (I := I) (m := p ^ s)).toAddMonoidHom).sub hri).add hc
  apply DegreeLE.map (QuotientAddGroup.mk' C.relations) (f := fun t => C.value b (f t * r t))
  unfold DegreeLE
  convert h using 1
  funext t
  rw [C.value_mul b _ _ (hr t), map_sub]
  rfl

end Comparison

end

end Plotkin.Sharp
