import Plotkin.LowerCentralJacobi
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Basic

/-! # The Lie ring associated to the lower central filtration -/

namespace Plotkin.LowerCentralGraded

noncomputable section

open scoped DirectSum

variable (G : Type*) [Group G]

abbrev Graded := ⨁ n : ℕ, Layer G n

def sumBracket : Graded G →+ Graded G →+ Graded G :=
  DirectSum.toAddMonoid fun i =>
    { toFun := fun x => DirectSum.toAddMonoid fun j =>
        (DirectSum.of (Layer G) (i + j)).comp (additiveBracket G i j x)
      map_zero' := by
        apply DirectSum.addHom_ext
        intro j y
        simp
      map_add' := by
        intro x x'
        apply DirectSum.addHom_ext
        intro j y
        simp }

@[simp]
theorem sumBracket_of (i j : ℕ) (x : Layer G i) (y : Layer G j) :
    sumBracket G (DirectSum.of (Layer G) i x) (DirectSum.of (Layer G) j y) =
      DirectSum.of (Layer G) (i + j) (additiveBracket G i j x y) := by
  simp [sumBracket]

@[simp]
theorem sumBracket_zero_left (x : Graded G) : sumBracket G 0 x = 0 := by
  exact DFunLike.congr_fun (sumBracket G).map_zero x

@[simp]
theorem sumBracket_zero_right (x : Graded G) : sumBracket G x 0 = 0 := (sumBracket G x).map_zero

theorem sumBracket_add_left (x y z : Graded G) :
    sumBracket G (x + y) z = sumBracket G x z + sumBracket G y z :=
  DFunLike.congr_fun ((sumBracket G).map_add x y) z

theorem sumBracket_add_right (x y z : Graded G) :
    sumBracket G x (y + z) = sumBracket G x y + sumBracket G x z :=
  (sumBracket G x).map_add y z

private theorem of_transport {i j : ℕ} (h : i = j) (x : LayerGroup G i) :
    DirectSum.of (Layer G) j (Additive.ofMul (transport G h x)) =
      DirectSum.of (Layer G) i (Additive.ofMul x) := by
  subst j
  rfl

private theorem sumBracket_of_skew (i j : ℕ) (x : Layer G i) (y : Layer G j) :
    sumBracket G (DirectSum.of (Layer G) i x) (DirectSum.of (Layer G) j y) =
      -sumBracket G (DirectSum.of (Layer G) j y) (DirectSum.of (Layer G) i x) := by
  have h := congrArg (fun a : LayerGroup G (j + i) =>
    DirectSum.of (Layer G) (j + i) (Additive.ofMul a))
      (bracket_skew G i j x.toMul y.toMul)
  dsimp only at h
  rw [of_transport] at h
  simpa only [sumBracket_of, additiveBracket, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    ofMul_inv, map_neg] using h

theorem sumBracket_skew (x y : Graded G) : sumBracket G x y = -sumBracket G y x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | of j y => exact sumBracket_of_skew G i j x y
    | add y z hy hz =>
      simp only [sumBracket_add_left, sumBracket_add_right, hy, hz, neg_add]
  | add x z hx hz =>
    simp only [sumBracket_add_left, sumBracket_add_right, hx, hz, neg_add]

theorem sumBracket_self (x : Graded G) : sumBracket G x x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    simp [sumBracket_of, additiveBracket, bracket_self]
  | add x y hx hy =>
    rw [sumBracket_add_left, sumBracket_add_right, sumBracket_add_right, hx, hy,
      sumBracket_skew G y x]
    abel

private theorem sumBracket_of_leibniz (i j k : ℕ) (x : Layer G i) (y : Layer G j)
    (z : Layer G k) :
    sumBracket G (DirectSum.of (Layer G) i x)
        (sumBracket G (DirectSum.of (Layer G) j y) (DirectSum.of (Layer G) k z)) =
      sumBracket G (sumBracket G (DirectSum.of (Layer G) i x) (DirectSum.of (Layer G) j y))
        (DirectSum.of (Layer G) k z) +
      sumBracket G (DirectSum.of (Layer G) j y)
        (sumBracket G (DirectSum.of (Layer G) i x) (DirectSum.of (Layer G) k z)) := by
  have h := congrArg (fun a : LayerGroup G (i + j + k) =>
    DirectSum.of (Layer G) (i + j + k) (Additive.ofMul a))
      (bracket_leibniz i j k x.toMul y.toMul z.toMul)
  dsimp only at h
  simp only [ofMul_mul, map_add, of_transport] at h
  simpa only [sumBracket_of, additiveBracket, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using h

theorem sumBracket_leibniz (x y z : Graded G) :
    sumBracket G x (sumBracket G y z) =
      sumBracket G (sumBracket G x y) z + sumBracket G y (sumBracket G x z) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | of j y =>
      induction z using DirectSum.induction_on with
      | zero => simp
      | of k z => exact sumBracket_of_leibniz G i j k x y z
      | add z w hz hw =>
        simp only [sumBracket_add_right, hz, hw]
        abel
    | add y w hy hw =>
      simp only [sumBracket_add_left, sumBracket_add_right, hy, hw]
      abel
  | add x w hx hw =>
    simp only [sumBracket_add_left, sumBracket_add_right, hx, hw]
    abel

instance gradedLieRing : LieRing (Graded G) where
  bracket := fun x y => sumBracket G x y
  add_lie := sumBracket_add_left G
  lie_add := sumBracket_add_right G
  lie_self := sumBracket_self G
  leibniz_lie := sumBracket_leibniz G

end

end Plotkin.LowerCentralGraded
