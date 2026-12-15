import Plotkin.BooleanDegree
import Mathlib.RingTheory.Binomial
import Mathlib.Data.ZMod.Basic

/-! # Integral polynomial lifts and binomial degree estimates -/

namespace Plotkin.BooleanCube

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem exists_integer_degree_lift (p : ℕ) {n d : ℕ} (f : Cube (ZMod p) n)
    (hf : DegreeLE d f) :
    ∃ g : Cube ℤ n, DegreeLE d g ∧ ∀ e, (g e : ZMod p) = f e :=
  exists_degree_lift (Int.castAddHom (ZMod p)) ZMod.intCast_surjective hf

theorem DegreeLE.descPochhammer {n d : ℕ} {f : Cube ℤ n} (hf : DegreeLE d f) (k : ℕ) :
    DegreeLE (d * k) (fun e => (_root_.descPochhammer ℤ k).eval (f e)) := by
  induction k with
  | zero =>
    simpa only [Nat.mul_zero, descPochhammer_zero, Polynomial.eval_one] using degree_const 0 n (1 : ℤ)
  | succ k ih =>
    have hfactor : DegreeLE d (fun e => f e - (k : ℤ)) := hf.sub (degree_const d n (k : ℤ))
    have h := ih.mul hfactor
    simpa only [Nat.mul_succ, descPochhammer_succ_eval, Pi.mul_apply] using h

theorem DegreeLE.choose {n d : ℕ} {f : Cube ℤ n} (hf : DegreeLE d f) (k : ℕ) :
    DegreeLE (d * k) (fun e => Ring.choose (f e) k) := by
  let ψ : ℤ →+ ℤ :=
    { toFun := fun z => k.factorial • z
      map_zero' := nsmul_zero _
      map_add' := fun x y => nsmul_add x y _ }
  apply DegreeLE.of_map ψ (fun _ _ h => (nsmul_right_inj (Nat.factorial_ne_zero k)).mp h)
  convert hf.descPochhammer k using 1
  ext e
  change k.factorial • Ring.choose (f e) k = (_root_.descPochhammer ℤ k).eval (f e)
  rw [Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose]

theorem DegreeLE.zsmul_filtered {A : Type*} [AddCommGroup A]
    {F : ℕ → AddSubgroup A} (hF : Antitone F) {n d : ℕ} {f : Cube ℤ n}
    (hf : DegreeLE d f) {a : A} (ha : a ∈ F d) :
    Filtered F 0 (fun e => f e • a) := by
  apply Filtered.map (zmultiplesHom A a) _ hf
  intro j z hz
  by_cases hj : j ≤ d
  · exact hF hj ((F d).zsmul_mem ha z)
  · simp only [degreeFiltration, if_neg hj, AddSubgroup.mem_bot] at hz
    subst z
    rw [map_zero]
    exact (F j).zero_mem

end

end Plotkin.BooleanCube
