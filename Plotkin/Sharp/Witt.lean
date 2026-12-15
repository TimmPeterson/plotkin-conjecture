import Plotkin.BinomialCubeDegree
import Plotkin.FlatPowers
import Mathlib.RingTheory.WittVector.Basic

/-!
# Simultaneous lifts of Witt coordinates

The components of the integer `x` in the Witt ring have constant ghost sequence
`x, x, ...`. On a Boolean cube we lift a coordinate simultaneously modulo the
Smith divisor and modulo a power of `p`. The two reductions can be lifted
together because the pair takes values in the image of one additive map.
-/

namespace Plotkin.Sharp

noncomputable section

open BooleanCube

theorem degree_pair {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (φ : A →+ B) (ψ : A →+ C) (h : ∀ a, φ a = 0 → ψ a = 0 → a = 0)
    {n k d : ℕ} (f : Cube A n)
    (hφ : Filtered (degreeFiltration B d) k (fun e => φ (f e)))
    (hψ : Filtered (degreeFiltration C d) k (fun e => ψ (f e))) :
    Filtered (degreeFiltration A d) k f := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k ≤ d
    · simp [Filtered, degreeFiltration, hk]
    simp only [Filtered, degreeFiltration, if_neg hk, AddSubgroup.mem_bot] at hφ hψ ⊢
    exact h _ hφ hψ
  | succ n ih =>
    refine ⟨ih _ hφ.1 hψ.1, ih _ ?_ ?_⟩
    · simpa only [face, Pi.sub_apply, map_sub] using hφ.2
    · simpa only [face, Pi.sub_apply, map_sub] using hψ.2

theorem exists_pair_lift {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (φ : A →+ B) (ψ : A →+ C) {n d : ℕ} (f : Cube A n)
    (hφ : DegreeLE d (fun e => φ (f e))) (hψ : DegreeLE d (fun e => ψ (f e))) :
    ∃ g : Cube A n, DegreeLE d g ∧ ∀ e, φ (g e) = φ (f e) ∧ ψ (g e) = ψ (f e) := by
  let q := φ.prod ψ
  have h : DegreeLE d (fun e => q.rangeRestrict (f e)) := by
    apply DegreeLE.of_map q.range.subtype q.range.subtype_injective
    exact degree_pair (AddMonoidHom.fst B C) (AddMonoidHom.snd B C)
      (fun _ hx hy => Prod.ext hx hy) _ hφ hψ
  obtain ⟨g, hg, he⟩ := exists_degree_lift q.rangeRestrict q.rangeRestrict_surjective h
  exact ⟨g, hg, fun e => Prod.mk.inj (congrArg Subtype.val (he e))⟩

variable (p : ℕ) [Fact p.Prime]

def digit (i : ℕ) (x : ℤ) := (x : WittVector p ℤ).coeff i

def term (i t : ℕ) (a : ℤ) := (p : ℤ) ^ i * a ^ (p ^ (t - i))

def piece (i t : ℕ) (x : ℤ) := term p i t (digit p i x)

theorem ghost (t : ℕ) (x : ℤ) :
    ∑ i ∈ Finset.range (t + 1), piece p i t x = x := by
  have h := map_intCast (WittVector.ghostComponent (p := p) (R := ℤ) t) x
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, Int.cast_id] at h
  exact h

theorem digit_eq (i : ℕ) (x : ℤ) :
    (p : ℤ) ^ i * digit p i x = x - ∑ j ∈ Finset.range i, piece p j i x := by
  have h := ghost p i x
  rw [Finset.sum_range_succ, show piece p i i x = (p : ℤ) ^ i * digit p i x by
    simp [piece, term]] at h
  exact eq_sub_of_add_eq' h

theorem piece_zero (i t : ℕ) : piece p i t 0 = 0 := by
  simp [piece, digit, term, zero_pow (pow_pos (Fact.out : p.Prime).pos (t - i)).ne']

omit [Fact p.Prime] in
theorem term_dvd (i t : ℕ) (x : ℤ) : (p : ℤ) ^ i ∣ term p i t x :=
  dvd_mul_right _ _

theorem tail_dvd {j t : ℕ} (hj : j ≤ t + 1) (x : ℤ) :
    (p : ℤ) ^ j ∣ x - ∑ i ∈ Finset.range j, piece p i t x := by
  have h := (Finset.sum_range_add_sum_Ico (fun i => piece p i t x) hj).trans (ghost p t x)
  rw [← eq_sub_of_add_eq' h]
  exact Finset.dvd_sum fun i hi => (pow_dvd_pow _ (Finset.mem_Ico.mp hi).1).trans
    (term_dvd p i t _)

omit [Fact p.Prime] in
theorem term_diff {d : ℕ} {a b : ℤ} {i t : ℕ} (hit : i ≤ t)
    (hp : (p : ℤ) ∣ a - b) (hd : (d : ℤ) ∣ (p : ℤ) ^ i * (a - b)) :
    (p : ℤ) ^ (t + 1) ∣ term p i t a - term p i t b ∧
      (p : ℤ) ^ (t - i) * d ∣ term p i t a - term p i t b := by
  unfold term
  rw [← mul_sub]
  have h := mul_dvd_mul_left ((p : ℤ) ^ i) (int_pow_prime_power_difference p (t - i) a b hp)
  constructor
  · apply dvd_trans _ h
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hit, pow_succ]
    exact mul_dvd_mul_left _ hp
  · apply dvd_trans _ h
    rw [mul_left_comm]
    exact mul_dvd_mul_left _ hd

omit [Fact p.Prime] in
theorem term_degree {n b i t : ℕ} {a : Cube ℤ n} (hit : i ≤ t)
    (ha : DegreeLE (b * p ^ i) a) :
    DegreeLE (b * p ^ t) (fun e => term p i t (a e)) := by
  have h := (ha.pow (p ^ (t - i))).map (AddMonoidHom.mulLeft ((p : ℤ) ^ i))
  rwa [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hit] at h

theorem digit_lift {n b d : ℕ} (z : Cube ℤ n)
    (hz : DegreeLE b (fun e => (z e : ZMod d))) (i : ℕ)
    (hp : ∀ j ≤ i, DegreeLE (b * p ^ j) (fun e => (z e : ZMod (p ^ (j + 1))))) :
    ∃ a : Cube ℤ n, DegreeLE (b * p ^ i) a ∧ ∀ e,
      (p : ℤ) ∣ digit p i (z e) - a e ∧
      (d : ℤ) ∣ (p : ℤ) ^ i * (digit p i (z e) - a e) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hsum : ∃ w : Cube ℤ n, DegreeLE (b * p ^ i) w ∧ ∀ e,
        (p : ℤ) ^ (i + 1) ∣ (∑ j ∈ Finset.range i, piece p j i (z e)) - w e ∧
        (d : ℤ) ∣ (∑ j ∈ Finset.range i, piece p j i (z e)) - w e := by
      have hh (j : ℕ) (hj : j < i) := ih j hj (fun k hk => hp k (hk.trans hj.le))
      choose! a ha he using hh
      refine ⟨∑ j ∈ Finset.range i, fun e => term p j i (a j e), ?_, ?_⟩
      · exact Filtered.sum _ _ fun j hj =>
          term_degree p (Finset.mem_range.mp hj).le (ha j (Finset.mem_range.mp hj))
      · intro e
        rw [Finset.sum_apply, ← Finset.sum_sub_distrib]
        have hl (j : ℕ) (hj : j ∈ Finset.range i) := term_diff p (Finset.mem_range.mp hj).le
          (he j (Finset.mem_range.mp hj) e).1 (he j (Finset.mem_range.mp hj) e).2
        exact ⟨Finset.dvd_sum fun j hj => (hl j hj).1,
          Finset.dvd_sum fun j hj => (dvd_mul_left _ _).trans (hl j hj).2⟩
    obtain ⟨w, hw, hwe⟩ := hsum
    let ψ (m : ℕ) := (Int.castAddHom (ZMod m)).comp (AddMonoidHom.mulLeft ((p : ℤ) ^ i))
    have aux (m : ℕ) (hm : DegreeLE (b * p ^ i) (fun e => (z e : ZMod m)))
        (he : ∀ e, (m : ℤ) ∣ (∑ j ∈ Finset.range i, piece p j i (z e)) - w e) :
        DegreeLE (b * p ^ i) (fun e => ψ m (digit p i (z e))) := by
      unfold DegreeLE
      convert hm.sub (hw.map (Int.castAddHom (ZMod m))) using 1
      funext e
      change (((p : ℤ) ^ i * digit p i (z e) : ℤ) : ZMod m) = (z e : ZMod m) - (w e : ZMod m)
      rw [digit_eq, Int.cast_sub, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr (he e) |>.symm]
    have h₁ := aux (p ^ (i + 1)) (hp i le_rfl) (fun e => by rw [Nat.cast_pow]; exact (hwe e).1)
    have h₂ := aux d (hz.mono (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)))
      (fun e => (hwe e).2)
    obtain ⟨a, ha, he⟩ := exists_pair_lift (ψ (p ^ (i + 1))) (ψ d) _ h₁ h₂
    refine ⟨a, ha, ?_⟩
    intro e
    have h₃ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (he e).1
    have h₄ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (he e).2
    rw [← map_sub] at h₃ h₄
    change ((p ^ (i + 1) : ℕ) : ℤ) ∣ (p : ℤ) ^ i * (digit p i (z e) - a e) at h₃
    rw [Nat.cast_pow, pow_succ] at h₃
    have hp0 := (Fact.out : p.Prime).pos
    exact ⟨(mul_dvd_mul_iff_left (by positivity : (p : ℤ) ^ i ≠ 0)).mp h₃, h₄⟩

theorem piece_lift {n b d : ℕ} (z : Cube ℤ n)
    (hz : DegreeLE b (fun e => (z e : ZMod d))) {i t : ℕ} (hit : i ≤ t)
    (hp : ∀ j ≤ i, DegreeLE (b * p ^ j) (fun e => (z e : ZMod (p ^ (j + 1))))) :
    ∃ a : Cube ℤ n, DegreeLE (b * p ^ t) a ∧ ∀ e,
      (p : ℤ) ^ (t + 1) ∣ piece p i t (z e) - a e ∧
      (p : ℤ) ^ (t - i) * d ∣ piece p i t (z e) - a e := by
  obtain ⟨a, ha, he⟩ := digit_lift p z hz i hp
  exact ⟨_, term_degree p hit ha, fun e => term_diff p hit (he e).1 (he e).2⟩

theorem digit_sub {d : ℕ} {x y : ℤ} (hd : (d : ℤ) ∣ x - y)
    (i : ℕ) (hp : (p : ℤ) ^ (i + 1) ∣ x - y) :
    (p : ℤ) ∣ digit p i x - digit p i y ∧
      (d : ℤ) ∣ (p : ℤ) ^ i * (digit p i x - digit p i y) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h (j : ℕ) (hj : j ∈ Finset.range i) :
        (p : ℤ) ^ (i + 1) ∣ piece p j i x - piece p j i y ∧
        (d : ℤ) ∣ piece p j i x - piece p j i y := by
      have hj' := Finset.mem_range.mp hj
      obtain ⟨h₁, h₂⟩ := ih j hj' ((pow_dvd_pow _ (Nat.succ_le_succ hj'.le)).trans hp)
      have he := term_diff p hj'.le h₁ h₂
      exact ⟨he.1, (dvd_mul_left _ _).trans he.2⟩
    have e : (p : ℤ) ^ i * (digit p i x - digit p i y) =
        x - y - ∑ j ∈ Finset.range i, (piece p j i x - piece p j i y) := by
      rw [mul_sub, digit_eq, digit_eq, Finset.sum_sub_distrib]
      abel
    have h₁ := dvd_sub hp (Finset.dvd_sum fun j hj => (h j hj).1)
    rw [← e, pow_succ] at h₁
    have hp0 := (Fact.out : p.Prime).pos
    rw [e]
    exact ⟨(mul_dvd_mul_iff_left (by positivity : (p : ℤ) ^ i ≠ 0)).mp h₁,
      dvd_sub hd (Finset.dvd_sum fun j hj => (h j hj).2)⟩

theorem piece_sub {d : ℕ} {x y : ℤ} (hd : (d : ℤ) ∣ x - y)
    {i t : ℕ} (hit : i ≤ t) (hp : (p : ℤ) ^ (i + 1) ∣ x - y) :
    (p : ℤ) ^ (t + 1) ∣ piece p i t x - piece p i t y ∧
      (p : ℤ) ^ (t - i) * d ∣ piece p i t x - piece p i t y :=
  term_diff p hit (digit_sub p hd i hp).1 (digit_sub p hd i hp).2

end

end Plotkin.Sharp
