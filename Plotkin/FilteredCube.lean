import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# Filtered functions on Boolean cubes

The recursive definition records the coefficient condition in §2 of the paper.
Taking the difference of the two faces increases the filtration index by one.
It avoids choosing a separate representation by a multilinear polynomial.
-/

namespace Plotkin.BooleanCube

abbrev Cube (A : Type*) (n : ℕ) := (Fin n → Bool) → A

def face {A : Type*} {n : ℕ} (b : Bool) (f : Cube A (n + 1)) : Cube A n :=
  fun e => f (Fin.cons b e)

/-- The usual ordered cube `a x₀^ε₀ ⋯ xₙ₋₁^εₙ₋₁`. -/
def product {M : Type*} [Monoid M] {n : ℕ} (a : M) (x : Fin n → M) : Cube M n :=
  fun e => a * (List.ofFn fun i => if e i then x i else 1).prod

@[simp]
theorem face_product {M : Type*} [Monoid M] {n : ℕ} (a : M) (x : Fin (n + 1) → M)
    (b : Bool) :
    face b (product a x) = product (a * (if b then x 0 else 1)) (fun i => x i.succ) := by
  ext e
  simp [face, product, List.ofFn_succ, mul_assoc]

theorem map_product {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N)
    {n : ℕ} (a : M) (x : Fin n → M) :
    (fun e => φ (product a x e)) = product (φ a) (fun i => φ (x i)) := by
  ext e
  simp [product, map_list_prod, List.map_ofFn, Function.comp_def, apply_ite]

variable {A : Type*} [AddCommGroup A]

/-- Every coefficient indexed by a set of size `r` belongs to `F (k+r)`. -/
def Filtered (F : ℕ → AddSubgroup A) : {n : ℕ} → ℕ → Cube A n → Prop
  | 0, k, f => f Fin.elim0 ∈ F k
  | _ + 1, k, f =>
    Filtered F k (face false f) ∧
      Filtered F (k + 1) (face true f - face false f)

theorem Filtered.mono {F H : ℕ → AddSubgroup A} (h : ∀ i, F i ≤ H i)
    {n k : ℕ} {f : Cube A n} (hf : Filtered F k f) : Filtered H k f := by
  induction n generalizing k with
  | zero => exact h k hf
  | succ n ih => exact ⟨ih hf.1, ih hf.2⟩

theorem filtered_shift (F : ℕ → AddSubgroup A) {n k j : ℕ} {f : Cube A n} :
    Filtered (fun i => F (j + i)) k f ↔ Filtered F (j + k) f := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [Filtered, ih, Nat.add_assoc]

theorem Filtered.of_le {F : ℕ → AddSubgroup A} (hF : Antitone F)
    {n i j : ℕ} (hij : i ≤ j) {f : Cube A n} (hf : Filtered F j f) :
    Filtered F i f := by
  induction n generalizing i j with
  | zero => exact hF hij hf
  | succ n ih => exact ⟨ih hij hf.1, ih (Nat.add_le_add_right hij 1) hf.2⟩

theorem filtered_zero (F : ℕ → AddSubgroup A) (n k : ℕ) :
    Filtered F k (0 : Cube A n) := by
  induction n generalizing k with
  | zero => exact (F k).zero_mem
  | succ n ih =>
    refine ⟨ih k, ?_⟩
    change Filtered F (k + 1) (0 - 0)
    simpa only [sub_self] using ih (k + 1)

theorem Filtered.add {F : ℕ → AddSubgroup A} {n k : ℕ} {f g : Cube A n}
    (hf : Filtered F k f) (hg : Filtered F k g) : Filtered F k (f + g) := by
  induction n generalizing k with
  | zero => exact (F k).add_mem hf hg
  | succ n ih =>
    refine ⟨ih hf.1 hg.1, ?_⟩
    convert ih hf.2 hg.2 using 1
    ext e
    simp only [face, Pi.add_apply, Pi.sub_apply]
    abel

theorem Filtered.neg {F : ℕ → AddSubgroup A} {n k : ℕ} {f : Cube A n}
    (hf : Filtered F k f) : Filtered F k (-f) := by
  induction n generalizing k with
  | zero => exact (F k).neg_mem hf
  | succ n ih =>
    refine ⟨ih hf.1, ?_⟩
    convert ih hf.2 using 1
    ext e
    simp only [face, Pi.neg_apply, Pi.sub_apply]
    abel

theorem Filtered.sub {F : ℕ → AddSubgroup A} {n k : ℕ} {f g : Cube A n}
    (hf : Filtered F k f) (hg : Filtered F k g) : Filtered F k (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Filtered.sum {ι : Type*} {F : ℕ → AddSubgroup A} {n k : ℕ}
    (s : Finset ι) (f : ι → Cube A n) (hf : ∀ i ∈ s, Filtered F k (f i)) :
    Filtered F k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using filtered_zero F n k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem Filtered.map {B : Type*} [AddCommGroup B] {F : ℕ → AddSubgroup A}
    {H : ℕ → AddSubgroup B} (φ : A →+ B)
    (hφ : ∀ i a, a ∈ F i → φ a ∈ H i) {n k : ℕ} {f : Cube A n}
    (hf : Filtered F k f) : Filtered H k (fun e => φ (f e)) := by
  induction n generalizing k with
  | zero => exact hφ k _ hf
  | succ n ih =>
    refine ⟨ih hf.1, ?_⟩
    convert ih hf.2 using 1
    ext e
    exact (map_sub φ _ _).symm

theorem filtered_const (F : ℕ → AddSubgroup A) (n k : ℕ) {a : A} (ha : a ∈ F k) :
    Filtered F k (fun _ : Fin n → Bool => a) := by
  induction n generalizing k with
  | zero => exact ha
  | succ n ih =>
    refine ⟨ih k ha, ?_⟩
    change Filtered F (k + 1) ((fun _ => a) - (fun _ => a))
    simpa only [sub_self] using filtered_zero F n (k + 1)

theorem Filtered.face_true {F : ℕ → AddSubgroup A} (hF : Antitone F)
    {n k : ℕ} {f : Cube A (n + 1)} (hf : Filtered F k f) :
    Filtered F k (face true f) := by
  have h := (hf.2.of_le hF (Nat.le_succ k)).add hf.1
  simpa only [sub_add_cancel] using h

/-- The alternating sum over the cube, defined by taking successive differences. -/
def alternating : {n : ℕ} → Cube A n → A
  | 0, f => f Fin.elim0
  | _ + 1, f => alternating (face true f - face false f)

theorem alternating_map {B : Type*} [AddCommGroup B] (φ : A →+ B)
    {n : ℕ} (f : Cube A n) :
    alternating (fun e => φ (f e)) = φ (alternating f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change alternating (face true (fun e => φ (f e)) -
      face false (fun e => φ (f e))) = _
    rw [show face true (fun e => φ (f e)) - face false (fun e => φ (f e)) =
      (fun e => φ ((face true f - face false f) e)) from by
        ext e; exact (map_sub φ _ _).symm]
    exact ih _

theorem Filtered.alternating_mem {F : ℕ → AddSubgroup A} {n k : ℕ}
    {f : Cube A n} (hf : Filtered F k f) : alternating f ∈ F (k + n) := by
  induction n generalizing k with
  | zero => exact hf
  | succ n ih =>
    simpa only [Nat.add_assoc, Nat.add_comm 1 n] using ih hf.2

theorem Filtered.alternating_eq_zero {F : ℕ → AddSubgroup A} {n k : ℕ}
    {f : Cube A n} (hf : Filtered F k f) (hF : F (k + n) = ⊥) :
    alternating f = 0 := by
  have h := hf.alternating_mem
  simpa only [hF, AddSubgroup.mem_bot] using h

section Multiplication

variable {B : Type*} [Ring B] {F : ℕ → AddSubgroup B}

theorem sub_product {n : ℕ} (a b : B) (x : Fin n → B) :
    product a x - product b x = product (a - b) x := by
  ext e
  exact (sub_mul _ _ _).symm

theorem difference_product {n : ℕ} (a : B) (x : Fin (n + 1) → B) :
    face true (product a x) - face false (product a x) =
      product (a * (x 0 - 1)) (fun i => x i.succ) := by
  rw [face_product, face_product]
  simp only [↓reduceIte, Bool.false_eq_true, mul_one, sub_product, mul_sub]

theorem filtered_product
    (hmul : ∀ {i j : ℕ} {a b : B}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j))
    {n k : ℕ} {a : B} (ha : a ∈ F k) (x : Fin n → B)
    (hx : ∀ i, x i - 1 ∈ F 1) : Filtered F k (product a x) := by
  induction n generalizing k a with
  | zero => simpa [Filtered, product] using ha
  | succ n ih =>
    constructor
    · rw [face_product]
      simpa only [Bool.false_eq_true, ↓reduceIte, mul_one] using
        ih ha (fun i => x i.succ) (fun i => hx i.succ)
    · rw [difference_product]
      exact ih (hmul ha (hx 0)) (fun i => x i.succ) (fun i => hx i.succ)

theorem alternating_product {n : ℕ} (a : B) (x : Fin n → B) :
    alternating (product a x) = a * (List.ofFn fun i => x i - 1).prod := by
  induction n generalizing a with
  | zero => simp [alternating, product]
  | succ n ih =>
    change alternating (face true (product a x) - face false (product a x)) = _
    rw [difference_product, ih, List.ofFn_succ, List.prod_cons, mul_assoc]

theorem Filtered.mul (hF : Antitone F)
    (hmul : ∀ {i j : ℕ} {a b : B}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j))
    {n i j : ℕ} {f g : Cube B n} (hf : Filtered F i f) (hg : Filtered F j g) :
    Filtered F (i + j) (f * g) := by
  induction n generalizing i j with
  | zero => exact hmul hf hg
  | succ n ih =>
    refine ⟨ih hf.1 hg.1, ?_⟩
    have h₁ := ih (hf.face_true hF) hg.2
    have h₂ := ih hf.2 hg.1
    have h : Filtered F (i + j + 1)
        (face true f * (face true g - face false g) +
          (face true f - face false f) * face false g) := by
      apply Filtered.add
      · simpa only [Nat.add_assoc] using h₁
      · simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h₂
    convert h using 1
    ext e
    simp only [face, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    noncomm_ring

theorem Filtered.pow (hF : Antitone F)
    (hmul : ∀ {i j : ℕ} {a b : B}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j))
    (h1 : (1 : B) ∈ F 0) {n : ℕ} {f : Cube B n} (hf : Filtered F 0 f) (k : ℕ) :
    Filtered F 0 (f ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using filtered_const F n 0 h1
  | succ k ih => simpa only [pow_succ] using ih.mul hF hmul hf

end Multiplication

end Plotkin.BooleanCube
