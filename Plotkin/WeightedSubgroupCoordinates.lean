import Plotkin.WeightedDigits
import Plotkin.ElementaryImageCoordinates

/-! # Weighted digit coordinates adapted to a subgroup -/

namespace Plotkin.WeightedSubgroupCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedWordAlgebra BooleanCube
open scoped Classical

attribute [local instance] WeightedDigits.layerModule

variable {G X : Type*} [Group G] [Finite X]
variable (c p s j : ℕ) [Fact p.Prime] [Fact (0 < j)]
variable (ρ : G →* (Algebra (ZMod (p ^ s)) X c)ˣ) (N : Subgroup G)

def atLayer : Subgroup G :=
  N ⊓ (weightedGroup (ZMod (p ^ s)) X c p (Fact.out : p.Prime).pos j).comap ρ

def toWeightedGroup : atLayer c p s j ρ N →*
    weightedGroup (ZMod (p ^ s)) X c p (Fact.out : p.Prime).pos j where
  toFun g := ⟨ρ g.val, g.property.2⟩
  map_one' := Subtype.ext (map_one ρ)
  map_mul' g h := Subtype.ext (map_mul ρ g.val h.val)

def leading : atLayer c p s j ρ N →* Multiplicative (WeightedDigits.Layer X c p s j) :=
  (weightedLeading (ZMod (p ^ s)) X c p (Fact.out : p.Prime).pos j (Fact.out : 0 < j)).comp
    (toWeightedGroup c p s j ρ N)

abbrev Index := ElementaryImageCoordinates.Index p (leading c p s j ρ N)

def coordinate (i : Index c p s j ρ N) (a : Algebra (ZMod (p ^ s)) X c) : ZMod p :=
  ElementaryImageCoordinates.coordinate p (leading c p s j ρ N) i
    (WeightedDigits.read X c p s j a)

def generator (i : Index c p s j ρ N) : G :=
  (ElementaryImageCoordinates.generator p (leading c p s j ρ N) i).val

theorem generator_mem (i : Index c p s j ρ N) : generator c p s j ρ N i ∈ N :=
  (ElementaryImageCoordinates.generator p (leading c p s j ρ N) i).property.1

theorem generator_weighted (i : Index c p s j ρ N) :
    (ρ (generator c p s j ρ N i) : Algebra (ZMod (p ^ s)) X c) - 1 ∈
      weightedHigh (ZMod (p ^ s)) X c p j :=
  (mem_weightedGroup_iff _ _ _ _ _ _ _).mp
    (ElementaryImageCoordinates.generator p (leading c p s j ρ N) i).property.2

def correction (e : Index c p s j ρ N → ℤ) : G :=
  (ElementaryImageCoordinates.correction p (leading c p s j ρ N) e).val

theorem correction_eq_list (e : Index c p s j ρ N → ℤ) :
    correction c p s j ρ N e = (List.ofFn fun i => generator c p s j ρ N i ^ e i).prod := by
  change (atLayer c p s j ρ N).subtype
    ((List.ofFn fun i => ElementaryImageCoordinates.generator p (leading c p s j ρ N) i ^ e i).prod) = _
  simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_zpow]
  rfl

theorem correction_mem (e : Index c p s j ρ N → ℤ) : correction c p s j ρ N e ∈ N :=
  (ElementaryImageCoordinates.correction p (leading c p s j ρ N) e).property.1

theorem correction_weighted (e : Index c p s j ρ N → ℤ) :
    (ρ (correction c p s j ρ N e) : Algebra (ZMod (p ^ s)) X c) - 1 ∈
      weightedHigh (ZMod (p ^ s)) X c p j :=
  (mem_weightedGroup_iff _ _ _ _ _ _ _).mp
    (ElementaryImageCoordinates.correction p (leading c p s j ρ N) e).property.2

theorem coordinate_degree {n : ℕ} (a : Cube (Algebra (ZMod (p ^ s)) X c) n)
    (ha : Filtered (fun k => (weightedHigh (ZMod (p ^ s)) X c p k).toAddSubgroup) 0 a)
    (i : Index c p s j ρ N) : DegreeLE j (fun e => coordinate c p s j ρ N i (a e)) :=
  (WeightedDigits.read_degree X c p s j a ha).map
    (ElementaryImageCoordinates.coordinate p (leading c p s j ρ N) i).toAddMonoidHom

theorem coordinate_mul (g : G) (h : atLayer c p s j ρ N)
    (hg : (ρ g : Algebra (ZMod (p ^ s)) X c) - 1 ∈ weightedHigh (ZMod (p ^ s)) X c p 1)
    (i : Index c p s j ρ N) :
    coordinate c p s j ρ N i ((ρ (g * h.val) : Algebra (ZMod (p ^ s)) X c) - 1) =
      coordinate c p s j ρ N i ((ρ g : Algebra (ZMod (p ^ s)) X c) - 1) +
        ElementaryImageCoordinates.coordinate p (leading c p s j ρ N) i
          (leading c p s j ρ N h).toAdd := by
  unfold coordinate
  rw [map_mul, Units.val_mul, WeightedDigits.read_mul X c p s j _ _ hg
    ((mem_weightedGroup_iff _ _ _ _ _ _ _).mp h.property.2), map_add]
  rfl

theorem coordinate_mul_correction (g : G) (e : Index c p s j ρ N → ℤ)
    (hg : (ρ g : Algebra (ZMod (p ^ s)) X c) - 1 ∈ weightedHigh (ZMod (p ^ s)) X c p 1)
    (he : ∀ i, (e i : ZMod p) =
      -coordinate c p s j ρ N i ((ρ g : Algebra (ZMod (p ^ s)) X c) - 1)) :
    ∀ i, coordinate c p s j ρ N i
      ((ρ (g * correction c p s j ρ N e) : Algebra (ZMod (p ^ s)) X c) - 1) = 0 := by
  intro i
  rw [correction, coordinate_mul c p s j ρ N g
    (ElementaryImageCoordinates.correction p (leading c p s j ρ N) e) hg i,
    ElementaryImageCoordinates.coordinate_correction, he i, add_neg_cancel]

theorem coordinate_of_high (h : atLayer c p s j ρ N) (i : Index c p s j ρ N) :
    coordinate c p s j ρ N i ((ρ h.val : Algebra (ZMod (p ^ s)) X c) - 1) =
      ElementaryImageCoordinates.coordinate p (leading c p s j ρ N) i
        (leading c p s j ρ N h).toAdd := by
  unfold coordinate
  rw [WeightedDigits.read_of_mem X c p s j _
    ((mem_weightedGroup_iff _ _ _ _ _ _ _).mp h.property.2)]
  rfl

theorem coordinate_mul_of_high (g : G) (h : atLayer c p s j ρ N)
    (hg : (ρ g : Algebra (ZMod (p ^ s)) X c) - 1 ∈ weightedHigh (ZMod (p ^ s)) X c p 1)
    (i : Index c p s j ρ N) :
    coordinate c p s j ρ N i ((ρ (g * h.val) : Algebra (ZMod (p ^ s)) X c) - 1) =
      coordinate c p s j ρ N i ((ρ g : Algebra (ZMod (p ^ s)) X c) - 1) +
        coordinate c p s j ρ N i ((ρ h.val : Algebra (ZMod (p ^ s)) X c) - 1) := by
  rw [coordinate_mul c p s j ρ N g h hg, coordinate_of_high]

theorem mem_next_of_coordinate_zero (h : atLayer c p s j ρ N)
    (hh : ∀ i, coordinate c p s j ρ N i ((ρ h.val : Algebra (ZMod (p ^ s)) X c) - 1) = 0) :
    (ρ h.val : Algebra (ZMod (p ^ s)) X c) - 1 ∈
      weightedHigh (ZMod (p ^ s)) X c p (j + 1) := by
  have hz : (leading c p s j ρ N h).toAdd = 0 := by
    apply ElementaryImageCoordinates.coordinate_eq_zero_of_mem p (leading c p s j ρ N)
      (x := (leading c p s j ρ N h).toAdd)
    · exact ⟨Additive.ofMul h, rfl⟩
    · intro i
      rw [← coordinate_of_high]
      exact hh i
  exact (weightedLeading_eq_one_iff (ZMod (p ^ s)) X c p (Fact.out : p.Prime).pos
    j (Fact.out : 0 < j) (toWeightedGroup c p s j ρ N h)).mp hz

theorem coordinate_mul_deeper (g h : G)
    (hg : (ρ g : Algebra (ZMod (p ^ s)) X c) - 1 ∈ weightedHigh (ZMod (p ^ s)) X c p 1)
    (hh : (ρ h : Algebra (ZMod (p ^ s)) X c) - 1 ∈ weightedHigh (ZMod (p ^ s)) X c p (j + 1))
    (i : Index c p s j ρ N) :
    coordinate c p s j ρ N i ((ρ (g * h) : Algebra (ZMod (p ^ s)) X c) - 1) =
      coordinate c p s j ρ N i ((ρ g : Algebra (ZMod (p ^ s)) X c) - 1) := by
  unfold coordinate
  rw [map_mul, Units.val_mul, WeightedDigits.read_mul_deeper X c p s j _ _ hg hh]

end

end Plotkin.WeightedSubgroupCoordinates
