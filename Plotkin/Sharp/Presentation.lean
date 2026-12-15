import Plotkin.Sharp.Forms
import Plotkin.ElementaryImageCoordinates

/-! # Adjusting a free presentation at a prime

Project the first layer modulo `p` onto the image of the relations. Correct
each free generator by a relation lifting its projection. The resulting
endomorphism acts as the identity on the quotient and makes all first
forms of relations divisible by `p`. This replaces the choice of a minimal
presentation of a finite `p`-group.
-/

namespace Plotkin.Sharp

noncomputable section

open LowerCentralGraded

set_option backward.isDefEq.respectTransparency false

variable {X : Type*} (p : ℕ) [Fact p.Prime] (N : Subgroup (FreeGroup X)) [N.Normal]

theorem adjust_generators {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (φ : FreeGroup X →* Multiplicative V) :
    ∃ σ : FreeGroup X →* FreeGroup X, (QuotientGroup.mk' N).comp σ = QuotientGroup.mk' N ∧
      ∀ r ∈ N, φ (σ r) = 1 := by
  let ψ := φ.comp N.subtype
  let W := ElementaryImageCoordinates.image p ψ
  let P := ElementaryImageCoordinates.projection p ψ
  have lift (x : X) : ∃ r : N, φ r = Multiplicative.ofAdd (P (φ (FreeGroup.of x)).toAdd).val := by
    obtain ⟨r, hr⟩ := (P (φ (FreeGroup.of x)).toAdd).property
    exact ⟨r.toMul, congrArg Multiplicative.ofAdd hr⟩
  choose r hr using lift
  let σ : FreeGroup X →* FreeGroup X :=
    FreeGroup.lift fun x => FreeGroup.of x * (r x : FreeGroup X)⁻¹
  let π := QuotientGroup.mk' N
  refine ⟨σ, ?_, ?_⟩
  · apply FreeGroup.ext_hom
    intro x
    have hk : π (r x) = 1 := (QuotientGroup.eq_one_iff _).mpr (r x).property
    change π (σ (FreeGroup.of x)) = π (FreeGroup.of x)
    rw [show σ (FreeGroup.of x) = _ from FreeGroup.lift_apply_of, map_mul, map_inv, hk,
      inv_one, mul_one]
  let Q : V →ₗ[ZMod p] V := LinearMap.id - W.subtype.comp P
  have he : φ.comp σ = Q.toAddMonoidHom.toMultiplicative.comp φ := by
    apply FreeGroup.ext_hom
    intro x
    change φ (σ (FreeGroup.of x)) = _
    rw [show σ (FreeGroup.of x) = _ from FreeGroup.lift_apply_of, map_mul, map_inv, hr]
    change _ = Multiplicative.ofAdd
      ((φ (FreeGroup.of x)).toAdd - (P (φ (FreeGroup.of x)).toAdd).val)
    rw [sub_eq_add_neg]
    rfl
  intro g hg
  have hg' : (φ g).toAdd ∈ W := ⟨Additive.ofMul (⟨g, hg⟩ : N), rfl⟩
  have hP : P (φ g).toAdd = ⟨(φ g).toAdd, hg'⟩ :=
    LinearMap.leftInverse_apply_of_inj W.ker_subtype ⟨_, hg'⟩
  change (φ.comp σ) g = _
  rw [he]
  change Multiplicative.ofAdd ((φ g).toAdd - (P (φ g).toAdd).val) = 1
  rw [hP, sub_self]
  rfl

theorem adjust_relations :
    ∃ σ : FreeGroup X →* FreeGroup X, (QuotientGroup.mk' N).comp σ = QuotientGroup.mk' N ∧
      ∀ a b : FreeGroup X, a * b⁻¹ ∈ N → σ a * (σ b)⁻¹ ∈ N ∧
        ∃ w, first (σ a) - first (σ b) = p • w := by
  let J := (scaled p (⊤ : LieIdeal ℤ (Graded (FreeGroup X)))).toSubmodule
  letI : Module (ZMod p) (Graded (FreeGroup X) ⧸ J) := AddCommGroup.zmodModule (by
    intro x
    obtain ⟨y, rfl⟩ := J.mkQ_surjective x
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero J).mpr ⟨y, by trivial, rfl⟩)
  let φ := J.mkQ.toAddMonoidHom.toMultiplicative.comp (degreeOne (FreeGroup X))
  obtain ⟨σ, hσ, hφ⟩ := adjust_generators p N φ
  refine ⟨σ, hσ, ?_⟩
  intro a b hab
  rw [← map_inv, ← map_mul, ← first_sub, ← map_inv, ← map_mul]
  constructor
  · apply (QuotientGroup.eq_one_iff _).mp
    exact (DFunLike.congr_fun hσ (a * b⁻¹)).trans ((QuotientGroup.eq_one_iff _).mpr hab)
  · have h : J.mkQ (first (σ (a * b⁻¹))) = 0 := congrArg Multiplicative.toAdd (hφ _ hab)
    obtain ⟨w, _, hw⟩ := (Submodule.Quotient.mk_eq_zero J).mp h
    exact ⟨w, hw.symm⟩

end

end Plotkin.Sharp
