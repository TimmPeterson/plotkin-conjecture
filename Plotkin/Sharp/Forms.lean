import Plotkin.GradedGeneration
import Plotkin.LieRings.PBW.HigginsEmbedding
import Plotkin.Sharp.Adjoint
import Mathlib.Algebra.Lie.Quotient

/-! # The ideal of initial forms of the relations

Higgins' embedding theorem from the original formalization also applies to
Lie rings with torsion. Applying it to the quotient by `p R` detects exactly
when a Lie expression is a multiple of `p` *inside* the ideal of relations.
-/

namespace Plotkin.Sharp

noncomputable section

open LowerCentralGraded
open scoped DirectSum commutatorElement

set_option backward.isDefEq.respectTransparency false

section Forms

variable {G : Type*} [Group G]

def first (g : G) : Graded G := (degreeOne G g).toAdd

@[simp]
theorem first_one : first (1 : G) = 0 := by rw [first, map_one]; rfl

theorem first_mul (a b : G) : first (a * b) = first a + first b := by
  rw [first, map_mul]
  rfl

theorem first_sub (a b : G) : first (a * b⁻¹) = first a - first b := by
  rw [first, map_mul, map_inv, sub_eq_add_neg]
  rfl

variable (N : Subgroup G)

def symbols : Set (Graded G) :=
  {z | ∃ (i : ℕ) (g : LowerCentralGraded.term G i), (g : G) ∈ N ∧
    z = symbol G i (Additive.ofMul g)}

variable [N.Normal]

theorem bracket_mem_symbol_span (x : Graded G) {z : Graded G} (hz : z ∈ symbols N) :
    ⁅x, z⁆ ∈ Submodule.span ℤ (symbols N) := by
  obtain ⟨j, r, hr, rfl⟩ := hz
  induction x using DirectSum.induction_on with
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | of i x =>
    obtain ⟨g, hg⟩ := layerMap_surjective G i x.toMul
    have hc : ⁅(g : G), (r : G)⁆ ∈ N :=
      N.mul_mem ((inferInstance : N.Normal).conj_mem _ hr _) (N.inv_mem hr)
    have h : ⁅symbol G i (Additive.ofMul g), symbol G j (Additive.ofMul r)⁆ ∈
        Submodule.span ℤ (symbols N) := by
      rw [← symbol_bracket]
      exact Submodule.subset_span ⟨i + j, _, hc, rfl⟩
    simpa only [symbol_apply, hg] using h
  | add x y hx hy =>
    rw [add_lie]
    exact Submodule.add_mem _ hx hy

def forms : LieIdeal ℤ (Graded G) where
  toSubmodule := Submodule.span ℤ (symbols N)
  lie_mem := by
    intro x z hz
    change z ∈ Submodule.span ℤ (symbols N) at hz
    change ⁅x, z⁆ ∈ Submodule.span ℤ (symbols N)
    induction hz using Submodule.span_induction with
    | mem z hz => exact bracket_mem_symbol_span N x hz
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add z w _ _ hz hw => rw [lie_add]; exact Submodule.add_mem _ hz hw
    | smul a z _ hz => rw [lie_zsmul]; exact Submodule.smul_mem _ a hz

theorem first_mem_forms {a b : G} (hab : a * b⁻¹ ∈ N) : first a - first b ∈ forms N := by
  rw [← first_sub]
  exact Submodule.subset_span (R := ℤ) (s := symbols N)
    ⟨1, ⟨a * b⁻¹, by simp⟩, hab, rfl⟩

end Forms

section LieIdeal

variable {L : Type*} [LieRing L]

theorem iterAd_mem (R : LieIdeal ℤ L) (x : L) {y : L} (hy : y ∈ R) (n : ℕ) :
    iterAd x n y ∈ R := by
  induction n with
  | zero => exact hy
  | succ n ih => exact R.lie_mem ih

theorem map_iterAd {L' : Type*} [LieRing L'] (φ : L →ₗ⁅ℤ⁆ L') (x y : L) (n : ℕ) :
    φ (iterAd x n y) = iterAd (φ x) n (φ y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterAd_succ, LieHom.map_lie, ih, iterAd_succ]

variable (p : ℕ) (R : LieIdeal ℤ L)

def scaled : LieIdeal ℤ L where
  toSubmodule := R.toSubmodule.map (p • LinearMap.id)
  lie_mem := by
    rintro x z ⟨y, hy, rfl⟩
    exact ⟨⁅x, y⁆, R.lie_mem hy, (lie_nsmul x y p).symm⟩

theorem mem_scaled {x : L} : x ∈ scaled p R ↔ ∃ z ∈ R, p • z = x := Iff.rfl

def quotientHom (I : LieIdeal ℤ L) : L →ₗ⁅ℤ⁆ L ⧸ I where
  toLinearMap := I.toSubmodule.mkQ
  map_lie' := rfl

def testMap : L →ₗ⁅ℤ⁆ UniversalEnvelopingAlgebra ℤ (L ⧸ scaled p R) :=
  (UniversalEnvelopingAlgebra.ι ℤ).comp (quotientHom (scaled p R))

theorem testMap_eq_zero {x : L} : testMap p R x = 0 ↔ ∃ z ∈ R, p • z = x := by
  rw [← mem_scaled, ← LieSubmodule.Quotient.mk_eq_zero']
  change UniversalEnvelopingAlgebra.ι ℤ (LieSubmodule.Quotient.mk x : L ⧸ scaled p R) = 0 ↔ _
  rw [← map_zero (UniversalEnvelopingAlgebra.ι ℤ : (L ⧸ scaled p R) →ₗ⁅ℤ⁆ _),
    (LieRings.PBW.canonicalMap_injective_int _).eq_iff]

theorem testMap_annihilate {x : L} (hx : x ∈ R) : p • testMap p R x = 0 := by
  rw [← map_nsmul, testMap_eq_zero]
  exact ⟨x, hx, rfl⟩

theorem testMap_power_difference {s c : ℕ} (hp : p.Prime) (hc : c = p ^ (s + 1))
    (x y : L) (hr : x - y ∈ R) (hd : ∃ w, x - y = p • w) :
    testMap p R x ^ c - testMap p R y ^ c = testMap p R (iterAd y (c - 1) (x - y)) := by
  have hn := Nat.sub_add_cancel (show 1 ≤ c from hc.symm ▸ pow_pos hp.pos _)
  have he := pow_add_sub_pow hp (hn.trans hc) (testMap p R y) (testMap p R (x - y))
    (testMap_annihilate p R hr) (by
      obtain ⟨w, hw⟩ := hd
      exact ⟨testMap p R w, by rw [hw, map_nsmul]⟩)
  rw [map_iterAd]
  rwa [hn, show testMap p R y + testMap p R (x - y) = testMap p R x by
    rw [map_sub, add_sub_cancel]] at he

end LieIdeal

end

end Plotkin.Sharp
