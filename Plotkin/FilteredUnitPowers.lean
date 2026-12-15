import Plotkin.BinomialCubeDegree
import Plotkin.IntegralBinomialExpansion

/-! # Polynomial unipotent corrections preserve the weighted cube condition -/

namespace Plotkin.BooleanCube

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Ring A]

theorem Filtered.list_prod {F : ℕ → AddSubgroup A} (hF : Antitone F)
    (hmul : ∀ {i j : ℕ} {a b : A}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j))
    (h1 : (1 : A) ∈ F 0) {n : ℕ} (xs : List (Cube A n))
    (hxs : ∀ f ∈ xs, Filtered F 0 f) : Filtered F 0 xs.prod := by
  induction xs with
  | nil => exact filtered_const F n 0 h1
  | cons f xs ih =>
    exact (hxs f (List.mem_cons_self ..)).mul hF hmul
      (ih fun g hg => hxs g (List.mem_cons_of_mem _ hg))

theorem DegreeLE.unit_zpow {n d : ℕ} {f : Cube ℤ n} (hf : DegreeLE d f)
    (u : Aˣ) (c : ℕ) (hu : ((u : A) - 1) ^ (c + 1) = 0) :
    DegreeLE (d * c) (fun e => ((u ^ f e : Aˣ) : A)) := by
  have hs : DegreeLE (d * c)
      (∑ k ∈ Finset.range (c + 1), fun e => Ring.choose (f e) k • ((u : A) - 1) ^ k) := by
    apply Filtered.sum
    intro k hk
    exact ((hf.choose k).map (zmultiplesHom A (((u : A) - 1) ^ k))).mono
      (Nat.mul_le_mul_left d (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  convert hs using 1
  ext e
  simpa only [Finset.sum_apply, binomialSum] using unit_zpow_eq_binomialSum u c hu (f e)

theorem DegreeLE.unit_zpow_filtered {F : ℕ → AddSubgroup A} (hF : Antitone F)
    (hmul : ∀ {i j : ℕ} {a b : A}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j))
    (h1 : (1 : A) ∈ F 0) {n j : ℕ} {f : Cube ℤ n} (hf : DegreeLE j f)
    (u : Aˣ) (c : ℕ) (hu : ((u : A) - 1) ^ (c + 1) = 0)
    (hj : (u : A) - 1 ∈ F j) : Filtered F 0 (fun e => ((u ^ f e : Aˣ) : A)) := by
  have hpow : ∀ k, ((u : A) - 1) ^ k ∈ F (j * k) := by
    intro k
    induction k with
    | zero => simpa only [pow_zero, Nat.mul_zero] using h1
    | succ k ih => simpa only [pow_succ, Nat.mul_succ] using hmul ih hj
  have hs : Filtered F 0
      (∑ k ∈ Finset.range (c + 1), fun e => Ring.choose (f e) k • ((u : A) - 1) ^ k) := by
    apply Filtered.sum
    intro k _
    exact (hf.choose k).zsmul_filtered hF (hpow k)
  convert hs using 1
  ext e
  simpa only [Finset.sum_apply, binomialSum] using unit_zpow_eq_binomialSum u c hu (f e)

theorem filtered_unit_powers {F : ℕ → AddSubgroup A} (hF : Antitone F)
    (hmul : ∀ {i j : ℕ} {a b : A}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j))
    (h1 : (1 : A) ∈ F 0) {n j r : ℕ} (u : Fin r → Aˣ) (f : Fin r → Cube ℤ n)
    (hf : ∀ i, DegreeLE j (f i)) (c : ℕ) (hu : ∀ i, ((u i : A) - 1) ^ (c + 1) = 0)
    (hj : ∀ i, (u i : A) - 1 ∈ F j) :
    Filtered F 0 (fun e => ((List.ofFn fun i => u i ^ f i e).prod : Aˣ)) := by
  induction r with
  | zero => simpa using filtered_const F n 0 h1
  | succ r ih =>
    have hfirst := (hf 0).unit_zpow_filtered hF hmul h1 (u 0) c (hu 0) (hj 0)
    have hrest := ih (fun i => u i.succ) (fun i => f i.succ) (fun i => hf i.succ)
      (fun i => hu i.succ) (fun i => hj i.succ)
    convert hfirst.mul hF hmul hrest using 1
    ext e
    simp only [List.ofFn_succ, List.prod_cons, Units.val_mul, Pi.mul_apply]

end

end Plotkin.BooleanCube
