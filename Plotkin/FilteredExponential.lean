import Plotkin.FilteredCube
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Pi

/-! # Exponential maps and inversion preserve filtered Boolean cubes -/

namespace Plotkin.BooleanCube

variable {A B : Type*} [AddCommGroup A] [Ring B]

theorem Filtered.exponential {F : ℕ → AddSubgroup A} {H : ℕ → AddSubgroup B}
    (hH : Antitone H)
    (hmul : ∀ {i j : ℕ} {a b : B}, a ∈ H i → b ∈ H j → a * b ∈ H (i + j))
    (h1 : (1 : B) ∈ H 0) (φ : A → B) (hadd : ∀ a b, φ (a + b) = φ a * φ b)
    (hφ : ∀ i a, a ∈ F i → φ a - 1 ∈ H i)
    {n k : ℕ} {f : Cube A n} (hf : Filtered F k f) :
    Filtered H k (fun e => φ (f e) - 1) := by
  induction n generalizing k with
  | zero => exact hφ k _ hf
  | succ n ih =>
    refine ⟨ih hf.1, ?_⟩
    have hfalse := (ih hf.1).of_le hH (Nat.zero_le k)
    have hbase : Filtered H 0 (fun e => φ (face false f e)) := by
      convert hfalse.add (filtered_const H n 0 h1) using 1
      ext e
      exact (sub_add_cancel _ _).symm
    have hprod := hbase.mul hH hmul (ih hf.2)
    simp only [Nat.zero_add] at hprod
    convert hprod using 1
    ext e
    change (φ (f (Fin.cons true e)) - 1) - (φ (f (Fin.cons false e)) - 1) =
      φ (f (Fin.cons false e)) * (φ (f (Fin.cons true e) - f (Fin.cons false e)) - 1)
    rw [mul_sub, ← hadd, ← add_sub_assoc, add_sub_cancel_left]
    noncomm_ring

theorem unit_inv_eq_geometric (u : Bˣ) (c : ℕ) (hu : ((u : B) - 1) ^ (c + 1) = 0) :
    ((u⁻¹ : Bˣ) : B) = ∑ i ∈ Finset.range (c + 1), (1 - (u : B)) ^ i := by
  have hz : (1 - (u : B)) ^ (c + 1) = 0 := by
    rw [← neg_sub, neg_pow, hu, mul_zero]
  have hm := geom_sum_mul_neg (1 - (u : B)) (c + 1)
  rw [sub_sub_cancel, hz, sub_zero] at hm
  have he := congrArg (fun x : B => x * ((u⁻¹ : Bˣ) : B)) hm
  simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, one_mul] using he.symm

theorem Filtered.unit_inv {F : ℕ → AddSubgroup B} (hF : Antitone F)
    (hmul : ∀ {i j : ℕ} {a b : B}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j))
    (h1 : (1 : B) ∈ F 0) {n : ℕ} (u : Cube Bˣ n) (c : ℕ)
    (hu : ∀ e, ((u e : B) - 1) ^ (c + 1) = 0)
    (hf : Filtered F 0 (fun e => (u e : B))) :
    Filtered F 0 (fun e => ((u e)⁻¹ : Bˣ).val) := by
  have hy : Filtered F 0 (fun e => 1 - (u e : B)) := (filtered_const F n 0 h1).sub hf
  have hs := Filtered.sum (Finset.range (c + 1))
    (fun i : ℕ => (fun e => 1 - (u e : B)) ^ i) (fun i _ => hy.pow hF hmul h1 i)
  convert hs using 1
  ext e
  simpa only [Finset.sum_apply, Pi.pow_apply] using unit_inv_eq_geometric (u e) c (hu e)

end Plotkin.BooleanCube
