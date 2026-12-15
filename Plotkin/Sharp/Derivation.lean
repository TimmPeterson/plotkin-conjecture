import Plotkin.Sharp.Jacobson
import Mathlib.FieldTheory.Finite.Basic

/-! # Newton components for a derivation plus multiplication

Over a ring killed by a prime `p`, if `u` is central and `D` is a derivation,
the values of `(D + u)^n` at 1 are central. Their values at consecutive
powers of `p` satisfy a two-term recursion. We do not assume the ambient
ring commutative or nontrivial.
-/

namespace Plotkin.Sharp

noncomputable section

open Finset

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Ring A]

section Derivation

variable (D : Module.End ℤ A) (hD : ∀ a b, D (a * b) = D a * b + a * D b)

include hD in
theorem deriv_one : D 1 = 0 := by
  have h := hD 1 1
  rw [one_mul, mul_one, one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

include hD in
theorem deriv_center {u : A} (hu : ∀ a, Commute u a) (a : A) : Commute (D u) a := by
  have h := congrArg D (hu a).eq
  rw [hD, hD, (hu (D a)).eq, add_comm (D a * u)] at h
  exact add_right_cancel h

include hD in
theorem iterAd_mulLeft (u : A) (n : ℕ) :
    iterAd D n (LinearMap.mulLeft ℤ u) = LinearMap.mulLeft ℤ ((D ^ n) u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterAd_succ, ih, LieRing.of_associative_ring_bracket, pow_succ', Module.End.mul_apply]
    apply LinearMap.ext
    intro a
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      hD, add_sub_cancel_right]

theorem commute_left {u : A} (hu : ∀ a, Commute u a) (z : A) :
    Commute (LinearMap.mulLeft ℤ u) (LinearMap.mulLeft ℤ z) := by
  change _ * _ = _ * _
  apply LinearMap.ext
  intro a
  simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, ← mul_assoc, (hu z).eq]

def bell (D : Module.End ℤ A) (u : A) (n : ℕ) : A :=
  ((D + LinearMap.mulLeft ℤ u) ^ n) 1

@[simp]
theorem bell_zero (u : A) : bell D u 0 = 1 := rfl

theorem bell_succ (u : A) (n : ℕ) :
    bell D u (n + 1) = D (bell D u n) + u * bell D u n := by
  unfold bell
  rw [pow_succ', Module.End.mul_apply]
  rfl

include hD in
theorem bell_center {u : A} (hu : ∀ a, Commute u a) (n : ℕ) :
    ∀ a, Commute (bell D u n) a := by
  induction n with
  | zero => exact fun a => Commute.one_left a
  | succ n ih =>
    intro a
    rw [bell_succ]
    exact (deriv_center D hD ih a).add_left ((hu a).mul_left (ih a))

include hD in
theorem deriv_pow_one {n : ℕ} (hn : 0 < n) : (D ^ n) 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ, Module.End.mul_apply, deriv_one D hD, map_zero]

include hD in
theorem bell_prime_pow {p : ℕ} (hp : p.Prime) (hz : (p : A) = 0)
    (s : ℕ) (u : A) (hu : ∀ a, Commute u a) :
    bell D u (p ^ (s + 1)) = bell D u (p ^ s) ^ p + (D ^ (p ^ (s + 1) - 1)) u := by
  let L : Module.End ℤ A := LinearMap.mulLeft ℤ u
  let B := (D + L) ^ (p ^ s) - D ^ (p ^ s)
  have hz' : (p : Module.End ℤ A) = 0 := by
    apply LinearMap.ext
    intro x
    rw [Module.End.natCast_apply, nsmul_eq_mul, hz, zero_mul, LinearMap.zero_apply]
  have hc : ∀ a : A, Commute B (LinearMap.mulLeft ℤ a) := by
    intro a
    apply commute_diff_pow hp hz'
    intro i
    rw [iterAd_mulLeft D hD]
    exact commute_left hu _
  have hb (a : A) : B a = a * bell D u (p ^ s) := by
    have h := LinearMap.congr_fun (hc a).eq 1
    rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply, mul_one,
      LinearMap.mulLeft_apply] at h
    rw [h]
    unfold B
    rw [LinearMap.sub_apply, deriv_pow_one D hD (pow_pos hp.pos _), sub_zero]
    rfl
  have hb' (i : ℕ) : (B ^ i) 1 = bell D u (p ^ s) ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Module.End.mul_apply, hb, ih, pow_succ]
  have he := jacobson_step hp hz' s D (LinearMap.mulLeft ℤ u) (by
    intro i
    rw [iterAd_mulLeft D hD]
    exact commute_left hu _)
  have h := LinearMap.congr_fun he 1
  rw [LinearMap.sub_apply, deriv_pow_one D hD (pow_pos hp.pos _), sub_zero,
    LinearMap.add_apply, iterAd_mulLeft D hD, LinearMap.mulLeft_apply, mul_one,
    hb' p] at h
  exact h

end Derivation

section Frobenius

variable {p : ℕ} (hp : p.Prime) (hz : (p : A) = 0)

include hp hz in
theorem commute_add_pow {x y : A} (h : Commute x y) :
    (x + y) ^ p = x ^ p + y ^ p := by
  have he : ∀ n : ℕ, 0 < n → iterAd x n y = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro _
      rw [iterAd_succ]
      cases n with
      | zero => rw [iterAd_zero, LieRing.of_associative_ring_bracket, h.eq, sub_self]
      | succ n => rw [ih (Nat.succ_pos _), lie_zero]
  have hj := jacobson hp hz x y (fun i => by
    cases i with
    | zero => exact Commute.refl _
    | succ i => rw [he _ (Nat.succ_pos _)]; exact Commute.zero_right _)
  rw [he _ (Nat.sub_pos_of_lt hp.one_lt), add_zero, sub_eq_iff_eq_add, add_comm (y ^ p)] at hj
  exact hj

include hp hz in
theorem zsmul_pow (n : ℤ) (a : A) : (n • a) ^ p = n • a ^ p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hd : (p : ℤ) ∣ n ^ p - n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
  obtain ⟨k, hk⟩ := hd
  have he := congrArg (Int.cast : ℤ → A) hk
  rw [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast, hz, zero_mul,
    sub_eq_zero] at he
  rw [zsmul_eq_mul, zsmul_eq_mul, (show Commute (n : A) a from Int.cast_comm n a).mul_pow, he]

include hp hz in
theorem central_sum_pow {ι : Type*} (t : Finset ι) (n : ι → ℤ) (z : ι → A)
    (hc : ∀ i ∈ t, ∀ b, Commute (z i) b) :
    (∑ i ∈ t, n i • z i) ^ p = ∑ i ∈ t, n i • z i ^ p := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hp.ne_zero]
  | @insert i t hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have h : Commute (n i • z i) (∑ j ∈ t, n j • z j) := by
      rw [zsmul_eq_mul]
      exact (show Commute (n i : A) _ from Int.cast_comm _ _).mul_left
        (hc i (mem_insert_self _ _) _)
    rw [commute_add_pow hp hz h, zsmul_pow hp hz, ih (fun j hj => hc j (mem_insert_of_mem hj))]

end Frobenius

end

end Plotkin.Sharp
