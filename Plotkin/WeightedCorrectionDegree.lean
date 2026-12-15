import Plotkin.WeightedCorrectionChain
import Plotkin.MultipleIdeal

/-! # A rank-independent degree bound for the accumulated correction -/

namespace Plotkin.WeightedSubgroupCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra BooleanCube

variable {G X A : Type*} [Group G] [Ring A]
variable (c p s : ℕ) [Fact p.Prime]
variable (ρ : G →* (Algebra (ZMod (p ^ s)) X c)ˣ) (N : Subgroup G)
variable (φ : A →+* Algebra (ZMod (p ^ s)) X c)
variable (hφ : Function.Surjective φ)
variable (hker : ∀ a, φ a = 0 → ∃ b, (p ^ s) • b = a)
variable (τ : G →* Aˣ) (hτ : ∀ g, φ (τ g : A) = (ρ g : Algebra (ZMod (p ^ s)) X c))
variable (I : Ideal A) [I.IsTwoSided]
variable (hI : ∀ u ∈ N, (τ u : A) - 1 ∈ I)
variable (hnil : ∀ u ∈ N, ((τ u : A) - 1) ^ (c + 1) = 0)

include hφ hker hτ hI hnil

theorem CorrectionChain.degree_mod_multipleIdeal (hs : 0 < s) {n w : ℕ}
    (hw : c * p ^ (s - 1) ≤ w) {r : Cube G n} (hr : CorrectionChain c p s ρ N w r) :
    DegreeLE (w + w * c) (fun t => Ideal.Quotient.mk (multipleIdeal (p ^ s) I)
      ((τ (r t) : A) - 1)) := by
  let q := Ideal.Quotient.mk (multipleIdeal (p ^ s) I)
  induction hr with
  | one =>
    simpa only [map_one, Units.val_one, sub_self, map_zero] using
      degree_const (w + w * c) n (0 : A ⧸ multipleIdeal (p ^ s) I)
  | @mul r hr u hu j hj hjw huw e he ih =>
    have hprefix : DegreeLE w (fun t => φ (τ (r t) : A)) := by
      simpa only [hτ] using
        (weighted_filtered_degree c p s hs _ (hr.filtered c p s ρ N)).mono hw
    have hpower : DegreeLE (j * c) (fun t => ((τ u ^ e t : Aˣ) : A) - 1) :=
      (he.unit_zpow (τ u) c (hnil u hu)).sub (degree_const (j * c) n 1)
    have hinc := (degree_mul_mod_multipleIdeal (p ^ s) I φ hφ hker
      (fun t => (τ (r t) : A)) (fun t => ((τ u ^ e t : Aˣ) : A) - 1) hprefix hpower
      (fun t => unit_zpow_sub_one_mem_ideal I (τ u) (hI u hu) (e t))).mono
        (Nat.add_le_add_left (Nat.mul_le_mul_right c hjw) w)
    have hsum : DegreeLE (w + w * c) (fun t =>
        q ((τ (r t) : A) - 1) + q ((τ (r t) : A) * (((τ u ^ e t : Aˣ) : A) - 1))) := ih.add hinc
    convert hsum using 1
    ext t
    change q ((τ (r t * u ^ e t) : A) - 1) =
      q ((τ (r t) : A) - 1) + q ((τ (r t) : A) * (((τ u ^ e t : Aˣ) : A) - 1))
    simp only [map_mul, map_zpow, Units.val_mul, map_sub, map_one]
    noncomm_ring

end

end Plotkin.WeightedSubgroupCoordinates
