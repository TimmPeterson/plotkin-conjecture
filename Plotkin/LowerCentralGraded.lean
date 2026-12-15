import Plotkin.LowerCentral
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Group

/-! # The abelian layers of the lower central filtration -/

namespace Plotkin.LowerCentralGraded

noncomputable section

open scoped commutatorElement

variable (G : Type*) [Group G]

/-- Positive degrees use the conventional indexing; degree zero has a trivial layer. -/
def term (n : ℕ) : Subgroup G := lowerCentralSeries G (n - 1)

@[simp]
theorem term_zero : term G 0 = ⊤ := rfl

@[simp]
theorem term_succ (n : ℕ) : term G (n + 1) = lowerCentralSeries G n := by
  simp [term]

instance term_normal (n : ℕ) : (term G n).Normal :=
  inferInstanceAs (lowerCentralSeries G (n - 1)).Normal

theorem term_antitone : Antitone (term G) :=
  fun _ _ h => lowerCentralSeries_antitone (Nat.sub_le_sub_right h 1)

theorem commutator_term_top_le (n : ℕ) : ⁅term G n, ⊤⁆ ≤ term G (n + 1) := by
  cases n with
  | zero => simp [term]
  | succ n => simp only [term_succ]; rfl

theorem commutator_term_le (i j : ℕ) : ⁅term G i, term G j⁆ ≤ term G (i + j) := by
  cases i with
  | zero => simpa only [term_zero, Nat.zero_add] using
      (Subgroup.commutator_le_right (H₁ := (⊤ : Subgroup G)) (H₂ := term G j))
  | succ i =>
    cases j with
    | zero => simpa only [term_zero, Nat.add_zero] using
        (Subgroup.commutator_le_left (H₁ := term G (i + 1)) (H₂ := (⊤ : Subgroup G)))
    | succ j =>
      rw [show (i + 1) + (j + 1) = (i + j + 1) + 1 by omega]
      simpa only [term_succ] using commutator_lowerCentralSeries_le (G := G) i j

theorem commutator_mem_term {i j : ℕ} {x y : G} (hx : x ∈ term G i) (hy : y ∈ term G j) :
    ⁅x, y⁆ ∈ term G (i + j) :=
  commutator_term_le G i j (Subgroup.commutator_mem_commutator hx hy)

private theorem commutator_le_layerKernel (n : ℕ) :
    commutator (term G n) ≤ (term G (n + 1)).subgroupOf (term G n) := by
  apply Subgroup.map_le_iff_le_comap.mp
  rw [Subgroup.map_subtype_commutator]
  exact (Subgroup.commutator_mono le_rfl le_top).trans (commutator_term_top_le G n)

def LayerGroup (n : ℕ) := (term G n) ⧸ (term G (n + 1)).subgroupOf (term G n)

instance layerCommGroup (n : ℕ) : CommGroup (LayerGroup G n) := by
  have hc := (Subgroup.Normal.quotient_commutative_iff_commutator_le
    (N := (term G (n + 1)).subgroupOf (term G n))).mpr (commutator_le_layerKernel G n)
  exact { QuotientGroup.Quotient.group _ with mul_comm := hc.comm }

abbrev Layer (n : ℕ) := Additive (LayerGroup G n)

def layerMap (n : ℕ) : term G n →* LayerGroup G n :=
  QuotientGroup.mk' _

theorem layerMap_surjective (n : ℕ) : Function.Surjective (layerMap G n) :=
  QuotientGroup.mk'_surjective _

@[simp]
theorem layerMap_eq_one_iff (n : ℕ) (g : term G n) :
    layerMap G n g = 1 ↔ (g : G) ∈ term G (n + 1) :=
  QuotientGroup.eq_one_iff _

theorem layer_zero (x : Layer G 0) : x = 0 := by
  obtain ⟨g, hg⟩ := layerMap_surjective G 0 x.toMul
  have hm : layerMap G 0 g = 1 := (layerMap_eq_one_iff G 0 g).mpr (by simp)
  exact congrArg Additive.ofMul (hg.symm.trans hm)

def layerInclusion (n : ℕ) : LayerGroup G n →* G ⧸ term G (n + 1) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (term G n).subtype)
    (fun g hg => (QuotientGroup.eq_one_iff (g : G)).mpr hg)

@[simp]
theorem layerInclusion_layerMap (n : ℕ) (g : term G n) :
    layerInclusion G n (layerMap G n g) = QuotientGroup.mk' (term G (n + 1)) (g : G) := rfl

theorem layerInclusion_injective (n : ℕ) : Function.Injective (layerInclusion G n) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨g, rfl⟩ := layerMap_surjective G n x
  change layerMap G n g = 1
  rw [layerMap_eq_one_iff]
  exact (QuotientGroup.eq_one_iff (g : G)).mp hx

theorem quotient_commutes_of_mem_term (n : ℕ) {x : G} (hx : x ∈ term G n) (y : G) :
    Commute (QuotientGroup.mk' (term G (n + 1)) x)
      (QuotientGroup.mk' (term G (n + 1)) y) := by
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr
    (commutator_term_top_le G n (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)))

private theorem commutator_mul_left (x y z : G) (h : Commute x ⁅y, z⁆) :
    ⁅x * y, z⁆ = ⁅y, z⁆ * ⁅x, z⁆ := by
  calc
    ⁅x * y, z⁆ = x * ⁅y, z⁆ * x⁻¹ * ⁅x, z⁆ := by
      simp only [commutatorElement_def]
      group
    _ = ⁅y, z⁆ * ⁅x, z⁆ := by rw [h.eq, mul_inv_cancel_right]

private theorem commutator_mul_right (x y z : G) (h : Commute y ⁅x, z⁆) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  calc
    ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by
      simp only [commutatorElement_def]
      group
    _ = ⁅x, y⁆ * ⁅x, z⁆ := by rw [h.eq, mul_inv_cancel_right]

def bracketRep (i j : ℕ) (x : term G i) (y : term G j) : LayerGroup G (i + j) :=
  layerMap G (i + j) ⟨⁅(x : G), (y : G)⁆, commutator_mem_term G x.property y.property⟩

@[simp]
theorem layerInclusion_bracketRep (i j : ℕ) (x : term G i) (y : term G j) :
    layerInclusion G (i + j) (bracketRep G i j x y) =
      ⁅QuotientGroup.mk' (term G (i + j + 1)) (x : G),
        QuotientGroup.mk' (term G (i + j + 1)) (y : G)⁆ := by
  rw [bracketRep, layerInclusion_layerMap, map_commutatorElement]

theorem bracketRep_mul_left (i j : ℕ) (x x' : term G i) (y : term G j) :
    bracketRep G i j (x * x') y = bracketRep G i j x y * bracketRep G i j x' y := by
  rw [mul_comm (bracketRep G i j x y)]
  apply layerInclusion_injective G (i + j)
  simp only [map_mul, layerInclusion_bracketRep, Subgroup.coe_mul]
  apply commutator_mul_left
  have h := (quotient_commutes_of_mem_term G (i + j)
    (commutator_mem_term G x'.property y.property) (x : G)).symm
  simpa only [map_commutatorElement] using h

theorem bracketRep_mul_right (i j : ℕ) (x : term G i) (y y' : term G j) :
    bracketRep G i j x (y * y') = bracketRep G i j x y * bracketRep G i j x y' := by
  apply layerInclusion_injective G (i + j)
  simp only [map_mul, layerInclusion_bracketRep, Subgroup.coe_mul]
  apply commutator_mul_right
  have h := (quotient_commutes_of_mem_term G (i + j)
    (commutator_mem_term G x.property y'.property) (y : G)).symm
  simpa only [map_commutatorElement] using h

theorem bracketRep_eq_one_left (i j : ℕ) (x : term G i) (y : term G j)
    (hx : (x : G) ∈ term G (i + 1)) : bracketRep G i j x y = 1 := by
  apply (layerMap_eq_one_iff G (i + j) _).mpr
  simpa only [Nat.add_assoc, Nat.add_comm 1 j] using commutator_mem_term G hx y.property

theorem bracketRep_eq_one_right (i j : ℕ) (x : term G i) (y : term G j)
    (hy : (y : G) ∈ term G (j + 1)) : bracketRep G i j x y = 1 := by
  apply (layerMap_eq_one_iff G (i + j) _).mpr
  simpa only [Nat.add_assoc] using commutator_mem_term G x.property hy

def bracketLeftHom (i j : ℕ) (y : term G j) : term G i →* LayerGroup G (i + j) where
  toFun x := bracketRep G i j x y
  map_one' := bracketRep_eq_one_left G i j 1 y (Subgroup.one_mem _)
  map_mul' x x' := bracketRep_mul_left G i j x x' y

def bracketOnLeft (i j : ℕ) (y : term G j) : LayerGroup G i →* LayerGroup G (i + j) :=
  QuotientGroup.lift _ (bracketLeftHom G i j y)
    (fun x hx => bracketRep_eq_one_left G i j x y hx)

@[simp]
theorem bracketOnLeft_layerMap (i j : ℕ) (x : term G i) (y : term G j) :
    bracketOnLeft G i j y (layerMap G i x) = bracketRep G i j x y := rfl

def bracketRightHom (i j : ℕ) : term G j →* (LayerGroup G i →* LayerGroup G (i + j)) where
  toFun y := bracketOnLeft G i j y
  map_one' := by
    ext x
    obtain ⟨a, rfl⟩ := layerMap_surjective G i x
    exact bracketRep_eq_one_right G i j a 1 (Subgroup.one_mem _)
  map_mul' y y' := by
    ext x
    obtain ⟨a, rfl⟩ := layerMap_surjective G i x
    exact bracketRep_mul_right G i j a y y'

def layerBracketHom (i j : ℕ) : LayerGroup G j →* (LayerGroup G i →* LayerGroup G (i + j)) :=
  QuotientGroup.lift _ (bracketRightHom G i j) (by
    intro y hy
    ext x
    obtain ⟨a, rfl⟩ := layerMap_surjective G i x
    exact bracketRep_eq_one_right G i j a y hy)

def bracket (i j : ℕ) (x : LayerGroup G i) (y : LayerGroup G j) : LayerGroup G (i + j) :=
  layerBracketHom G i j y x

@[simp]
theorem bracket_layerMap (i j : ℕ) (x : term G i) (y : term G j) :
    bracket G i j (layerMap G i x) (layerMap G j y) = bracketRep G i j x y := rfl

theorem bracket_mul_left (i j : ℕ) (x x' : LayerGroup G i) (y : LayerGroup G j) :
    bracket G i j (x * x') y = bracket G i j x y * bracket G i j x' y :=
  (layerBracketHom G i j y).map_mul _ _

theorem bracket_mul_right (i j : ℕ) (x : LayerGroup G i) (y y' : LayerGroup G j) :
    bracket G i j x (y * y') = bracket G i j x y * bracket G i j x y' :=
  DFunLike.congr_fun ((layerBracketHom G i j).map_mul y y') x

@[simp]
theorem bracket_one_left (i j : ℕ) (y : LayerGroup G j) : bracket G i j 1 y = 1 :=
  (layerBracketHom G i j y).map_one

@[simp]
theorem bracket_one_right (i j : ℕ) (x : LayerGroup G i) : bracket G i j x 1 = 1 :=
  DFunLike.congr_fun (layerBracketHom G i j).map_one x

@[simp]
theorem bracket_inv_left (i j : ℕ) (x : LayerGroup G i) (y : LayerGroup G j) :
    bracket G i j x⁻¹ y = (bracket G i j x y)⁻¹ :=
  (layerBracketHom G i j y).map_inv x

@[simp]
theorem bracket_inv_right (i j : ℕ) (x : LayerGroup G i) (y : LayerGroup G j) :
    bracket G i j x y⁻¹ = (bracket G i j x y)⁻¹ :=
  DFunLike.congr_fun ((layerBracketHom G i j).map_inv y) x

@[simp]
theorem bracketRep_inv_left (i j : ℕ) (x : term G i) (y : term G j) :
    bracketRep G i j x⁻¹ y = (bracketRep G i j x y)⁻¹ :=
  (bracketLeftHom G i j y).map_inv x

@[simp]
theorem bracketRep_inv_right (i j : ℕ) (x : term G i) (y : term G j) :
    bracketRep G i j x y⁻¹ = (bracketRep G i j x y)⁻¹ := by
  rw [← bracket_layerMap, map_inv, bracket_inv_right, bracket_layerMap]

theorem bracketRep_inv_inv (i j : ℕ) (x : term G i) (y : term G j) :
    bracketRep G i j x⁻¹ y⁻¹ = bracketRep G i j x y := by
  rw [bracketRep_inv_left, bracketRep_inv_right, inv_inv]

def transport {i j : ℕ} (h : i = j) : LayerGroup G i →* LayerGroup G j := by
  subst j
  exact MonoidHom.id _

@[simp]
theorem transport_layerMap {i j : ℕ} (h : i = j) (x : term G i) :
    transport G h (layerMap G i x) = layerMap G j ⟨x, h ▸ x.property⟩ := by
  subst j
  rfl

theorem bracket_skew (i j : ℕ) (x : LayerGroup G i) (y : LayerGroup G j) :
    transport G (Nat.add_comm i j) (bracket G i j x y) = (bracket G j i y x)⁻¹ := by
  obtain ⟨a, rfl⟩ := layerMap_surjective G i x
  obtain ⟨b, rfl⟩ := layerMap_surjective G j y
  rw [bracket_layerMap, bracket_layerMap, bracketRep, bracketRep, transport_layerMap]
  apply layerInclusion_injective G (j + i)
  simp only [map_inv, layerInclusion_layerMap]
  rw [← map_inv]
  change QuotientGroup.mk' (term G (j + i + 1)) ⁅(a : G), (b : G)⁆ =
    QuotientGroup.mk' (term G (j + i + 1)) (⁅(b : G), (a : G)⁆⁻¹)
  rw [commutatorElement_inv]

@[simp]
theorem bracket_self (i : ℕ) (x : LayerGroup G i) : bracket G i i x x = 1 := by
  obtain ⟨a, rfl⟩ := layerMap_surjective G i x
  apply layerInclusion_injective G (i + i)
  simp only [bracket_layerMap, layerInclusion_bracketRep, commutatorElement_self, map_one]

def additiveBracket (i j : ℕ) : Layer G i →+ Layer G j →+ Layer G (i + j) where
  toFun x :=
    { toFun := fun y => Additive.ofMul (bracket G i j x.toMul y.toMul)
      map_zero' := bracket_one_right G i j x.toMul
      map_add' y y' := bracket_mul_right G i j x.toMul y.toMul y'.toMul }
  map_zero' := by
    ext y
    exact bracket_one_left G i j (Additive.toMul y)
  map_add' x x' := by
    ext y
    exact bracket_mul_left G i j x.toMul x'.toMul (Additive.toMul y)

theorem quotient_commutator_congr_right (i j : ℕ) (x : term G i) (y y' : term G j)
    (hy : layerMap G j y = layerMap G j y') :
    QuotientGroup.mk' (term G (i + j + 1)) ⁅(x : G), (y : G)⁆ =
      QuotientGroup.mk' (term G (i + j + 1)) ⁅(x : G), (y' : G)⁆ := by
  have h := congrArg (fun v => layerInclusion G (i + j) (bracket G i j (layerMap G i x) v)) hy
  simpa only [bracket_layerMap, bracketRep, layerInclusion_layerMap] using h

theorem quotient_commutator_congr_left (i j : ℕ) (x x' : term G i) (y : term G j)
    (hx : layerMap G i x = layerMap G i x') :
    QuotientGroup.mk' (term G (i + j + 1)) ⁅(x : G), (y : G)⁆ =
      QuotientGroup.mk' (term G (i + j + 1)) ⁅(x' : G), (y : G)⁆ := by
  have h := congrArg (fun v => layerInclusion G (i + j) (bracket G i j v (layerMap G j y))) hx
  simpa only [bracket_layerMap, bracketRep, layerInclusion_layerMap] using h

theorem quotient_commutator_inv_right (i j : ℕ) (x : term G i) (y : term G j) :
    QuotientGroup.mk' (term G (i + j + 1)) ⁅(x : G), (y : G)⁻¹⁆ =
      (QuotientGroup.mk' (term G (i + j + 1)) ⁅(x : G), (y : G)⁆)⁻¹ := by
  have h := congrArg (layerInclusion G (i + j)) (bracketRep_inv_right G i j x y)
  simpa only [bracketRep, layerInclusion_layerMap, map_inv] using h

theorem quotient_commutator_inv_inv (i j : ℕ) (x : term G i) (y : term G j) :
    QuotientGroup.mk' (term G (i + j + 1)) ⁅(x : G)⁻¹, (y : G)⁻¹⁆ =
      QuotientGroup.mk' (term G (i + j + 1)) ⁅(x : G), (y : G)⁆ := by
  have h := congrArg (layerInclusion G (i + j)) (bracketRep_inv_inv G i j x y)
  simpa only [bracketRep, layerInclusion_layerMap] using h

end

end Plotkin.LowerCentralGraded
