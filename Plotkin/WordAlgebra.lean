import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NoncommRing

/-! # The word-length filtration on noncommutative polynomials -/

namespace Plotkin.WordAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (R X : Type*) [CommRing R]

abbrev Algebra := MonoidAlgebra R (FreeMonoid X)

def generator (x : X) : Algebra R X := MonoidAlgebra.single (FreeMonoid.of x) 1

def high (n : ℕ) : Submodule R (Algebra R X) :=
  Finsupp.supported R R {w | n ≤ w.toList.length}

theorem mem_high (n : ℕ) (P : Algebra R X) :
    P ∈ high R X n ↔ ∀ w ∈ P.support, n ≤ w.toList.length :=
  Finsupp.mem_supported R P

theorem mem_high_iff_coeff (n : ℕ) (P : Algebra R X) :
    P ∈ high R X n ↔ ∀ w, w.toList.length < n → P w = 0 := by
  classical
  rw [mem_high]
  constructor
  · intro h w hw
    by_contra hn
    exact (Nat.not_le_of_lt hw) (h w (Finsupp.mem_support_iff.mpr hn))
  · intro h w hw
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hw) (h w (by omega))

theorem high_antitone : Antitone (high R X) := by
  intro m n h P hP
  exact (mem_high R X m P).mpr fun w hw => h.trans ((mem_high R X n P).mp hP w hw)

theorem mem_high_zero (P : Algebra R X) : P ∈ high R X 0 :=
  (mem_high R X 0 P).mpr fun _ _ => Nat.zero_le _

theorem mul_mem_high {m n : ℕ} {P Q : Algebra R X}
    (hP : P ∈ high R X m) (hQ : Q ∈ high R X n) :
    P * Q ∈ high R X (m + n) := by
  classical
  rw [mem_high] at hP hQ ⊢
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_mul _ _ hw)
  simpa only [FreeMonoid.toList_mul, List.length_append] using
    Nat.add_le_add (hP u hu) (hQ v hv)

def degreeIdeal (n : ℕ) : Ideal (Algebra R X) where
  carrier := high R X n
  zero_mem' := (high R X n).zero_mem
  add_mem' := (high R X n).add_mem
  smul_mem' P Q hQ := by
    simpa only [Nat.zero_add] using mul_mem_high R X (mem_high_zero R X P) hQ

instance degreeIdeal_isTwoSided (n : ℕ) : (degreeIdeal R X n).IsTwoSided where
  mul_mem_of_left Q hP := by
    simpa only [Nat.add_zero] using mul_mem_high R X hP (mem_high_zero R X Q)

theorem degreeIdeal_antitone : Antitone (degreeIdeal R X) := high_antitone R X

theorem degreeIdeal_pow_le (n : ℕ) : degreeIdeal R X 1 ^ n ≤ degreeIdeal R X n := by
  induction n with
  | zero => exact fun _ _ => mem_high_zero R X _
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ]
    apply Ideal.mul_le.mpr
    intro P hP Q hQ
    simpa only [Nat.add_comm 1 n] using mul_mem_high R X hP (ih hQ)

theorem generator_mem (x : X) : generator R X x ∈ degreeIdeal R X 1 := by
  classical
  apply (mem_high R X 1 _).mpr
  intro w hw
  have hw' : w = FreeMonoid.of x := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst w
  exact le_rfl

def component (n : ℕ) : Algebra R X →ₗ[R] Algebra R X := by
  classical
  exact
    { toFun := Finsupp.filter (fun w => w.toList.length = n)
      map_add' := fun _ _ => Finsupp.filter_add
      map_smul' := fun _ _ => Finsupp.filter_smul }

@[simp]
theorem component_apply (n : ℕ) (P : Algebra R X) (w : FreeMonoid X) :
    component R X n P w = if w.toList.length = n then P w else 0 := by
  classical
  exact Finsupp.filter_apply _ _ _

theorem component_eq_zero_of_mem_high {n k : ℕ} {P : Algebra R X}
    (hP : P ∈ high R X k) (hn : n < k) : component R X n P = 0 := by
  ext w
  rw [component_apply]
  split_ifs with hw
  · exact (mem_high_iff_coeff R X k P).mp hP w (hw ▸ hn)
  · rfl

theorem component_support (n : ℕ) (P : Algebra R X) {w : FreeMonoid X}
    (hw : w ∈ (component R X n P).support) : w.toList.length = n := by
  classical
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hw) (by simp [component_apply, hn])

theorem component_eq_self {n : ℕ} {P : Algebra R X}
    (hP : ∀ w ∈ P.support, w.toList.length = n) : component R X n P = P := by
  classical
  ext w
  rw [component_apply]
  split_ifs with hw
  · rfl
  · symm
    by_contra hn
    exact hw (hP w (Finsupp.mem_support_iff.mpr hn))

@[simp]
theorem component_generator (x : X) : component R X 1 (generator R X x) = generator R X x := by
  classical
  apply component_eq_self
  intro w hw
  have hw' : w = FreeMonoid.of x := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst w
  rfl

@[simp]
theorem component_idempotent (n : ℕ) (P : Algebra R X) :
    component R X n (component R X n P) = component R X n P :=
  component_eq_self R X fun _ hw => component_support R X n P hw

theorem component_mem_high (n : ℕ) (P : Algebra R X) :
    component R X n P ∈ high R X n :=
  (mem_high R X n _).mpr fun _ hw => (component_support R X n P hw).ge

theorem component_preserves_high {k : ℕ} (n : ℕ) {P : Algebra R X}
    (hP : P ∈ high R X k) : component R X n P ∈ high R X k := by
  apply (mem_high_iff_coeff R X _ _).mpr
  intro w hw
  rw [component_apply, (mem_high_iff_coeff R X _ _).mp hP w hw]
  split_ifs <;> rfl

theorem sub_component_mem_high {n : ℕ} {P : Algebra R X} (hP : P ∈ high R X n) :
    P - component R X n P ∈ high R X (n + 1) := by
  apply (mem_high_iff_coeff R X _ _).mpr
  intro w hw
  change P w - component R X n P w = 0
  rw [component_apply]
  split_ifs with hn
  · exact sub_self _
  · rw [(mem_high_iff_coeff R X n P).mp hP w (by omega), sub_zero]

theorem component_mul {m n : ℕ} {P Q : Algebra R X}
    (hP : P ∈ high R X m) (hQ : Q ∈ high R X n) :
    component R X (m + n) (P * Q) = component R X m P * component R X n Q := by
  classical
  have hd : P * Q - component R X m P * component R X n Q ∈ high R X (m + n + 1) := by
    have h₁ := mul_mem_high R X (sub_component_mem_high R X hP) hQ
    have h₂ := mul_mem_high R X (component_mem_high R X m P) (sub_component_mem_high R X hQ)
    have he : P * Q - component R X m P * component R X n Q =
        (P - component R X m P) * Q + component R X m P * (Q - component R X n Q) := by
      noncomm_ring
    rw [he]
    exact (high R X _).add_mem
      (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h₁)
      (by simpa only [Nat.add_assoc] using h₂)
  have hz := component_eq_zero_of_mem_high R X hd (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at hz
  refine hz.trans (component_eq_self R X ?_)
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_mul _ _ hw)
  simp only [FreeMonoid.toList_mul, List.length_append,
    component_support R X m P hu, component_support R X n Q hv]

@[simp]
theorem component_zero_one : component R X 0 1 = 1 := by
  classical
  apply component_eq_self
  intro w hw
  have hw' : w = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst w
  rfl

theorem component_list_prod {ι : Type*} (P : ι → Algebra R X) (w : ι → ℕ)
    (hP : ∀ i, component R X (w i) (P i) = P i) (xs : List ι) :
    component R X (xs.map w).sum (xs.map P).prod = (xs.map P).prod := by
  induction xs with
  | nil => exact component_zero_one R X
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [component_mul R X (hP i ▸ component_mem_high R X (w i) (P i))
      (ih ▸ component_mem_high R X (xs.map w).sum (xs.map P).prod), hP, ih]

def lowPart (c : ℕ) : Algebra R X →ₗ[R] Algebra R X := by
  classical
  exact
    { toFun := Finsupp.filter (fun w => w.toList.length ≤ c)
      map_add' := fun _ _ => Finsupp.filter_add
      map_smul' := fun _ _ => Finsupp.filter_smul }

@[simp]
theorem lowPart_apply (c : ℕ) (P : Algebra R X) (w : FreeMonoid X) :
    lowPart R X c P w = if w.toList.length ≤ c then P w else 0 := by
  classical
  exact Finsupp.filter_apply _ _ _

theorem lowPart_eq_zero_of_mem_high {c : ℕ} {P : Algebra R X}
    (hP : P ∈ high R X (c + 1)) : lowPart R X c P = 0 := by
  ext w
  rw [lowPart_apply]
  split_ifs with hw
  · exact (mem_high_iff_coeff R X _ P).mp hP w (by omega)
  · rfl

theorem sub_lowPart_mem_high (c : ℕ) (P : Algebra R X) :
    P - lowPart R X c P ∈ high R X (c + 1) := by
  apply (mem_high_iff_coeff R X _ _).mpr
  intro w hw
  change P w - lowPart R X c P w = 0
  rw [lowPart_apply, if_pos (by omega), sub_self]

theorem lowPart_mem_high {c n : ℕ} {P : Algebra R X} (hP : P ∈ high R X n) :
    lowPart R X c P ∈ high R X n := by
  apply (mem_high_iff_coeff R X _ _).mpr
  intro w hw
  rw [lowPart_apply, (mem_high_iff_coeff R X _ _).mp hP w hw]
  split_ifs <;> rfl

theorem component_lowPart (c n : ℕ) (P : Algebra R X) :
    component R X n (lowPart R X c P) =
      if n ≤ c then component R X n P else 0 := by
  classical
  ext w
  simp only [component_apply, lowPart_apply]
  split_ifs with hn hc hnc <;> simp_all

end

end Plotkin.WordAlgebra
