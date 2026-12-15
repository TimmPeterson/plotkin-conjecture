import Plotkin.UnipotentExponent
import Plotkin.MultipleIdeal
import Plotkin.Naturality

/-! # Killing a unipotent unit from an annihilator of its difference from one -/

namespace Plotkin

variable {A : Type*} [Ring A]

def nsmulAnnihilator (q : ℕ) : Ideal A where
  carrier := {a | q • a = 0}
  zero_mem' := nsmul_zero q
  add_mem' := by
    intro a b ha hb
    change q • a = 0 at ha
    change q • b = 0 at hb
    change q • (a + b) = 0
    rw [nsmul_add, ha, hb, add_zero]
  smul_mem' := by
    intro a b hb
    change q • b = 0 at hb
    change q • (a * b) = 0
    calc
      q • (a * b) = a * (q • b) := (map_nsmul (AddMonoidHom.mulLeft a) q b).symm
      _ = 0 := by rw [hb, mul_zero]

instance nsmulAnnihilator_isTwoSided (q : ℕ) : (nsmulAnnihilator (A := A) q).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    change q • a = 0 at ha
    change q • (a * b) = 0
    calc
      q • (a * b) = (q • a) * b := (map_nsmul (AddMonoidHom.mulRight b) q a).symm
      _ = 0 := by rw [ha, zero_mul]

theorem unit_pow_pow_eq_one_of_nsmul (I : Ideal A) [I.IsTwoSided] (q c : ℕ)
    (hIc : I ^ (c + 1) = ⊥) (u : Aˣ) (hu : (u : A) - 1 ∈ I)
    (hq : q • ((u : A) - 1) = 0) : u ^ (q ^ c) = 1 := by
  let J := I ⊓ nsmulAnnihilator q
  letI : J.IsTwoSided := ⟨fun b ha =>
    ⟨Ideal.mul_mem_right b I ha.1, Ideal.mul_mem_right b (nsmulAnnihilator q) ha.2⟩⟩
  have hJ : J ^ (c + 1) = ⊥ := by
    apply bot_unique
    calc
      J ^ (c + 1) ≤ I ^ (c + 1) := Ideal.pow_right_mono inf_le_left _
      _ = ⊥ := hIc
  exact unit_pow_pow_eq_one J q c (fun _ h => h.2) hJ u ⟨hu, hq⟩

theorem unit_power_sub_one_mem_multiple (I J : Ideal A) [I.IsTwoSided] [J.IsTwoSided]
    (k q c : ℕ) (hJ : J ^ (c + 1) = ⊥) (u : Aˣ) (hu : (u : A) - 1 ∈ J)
    (hq : q • ((u : A) - 1) ∈ multipleIdeal k I) :
    ((u ^ (q ^ c) : Aˣ) : A) - 1 ∈ multipleIdeal k I := by
  let π := Ideal.Quotient.mk (multipleIdeal k I)
  let v : (A ⧸ multipleIdeal k I)ˣ := Units.map π.toMonoidHom u
  have hnil : J.map π ^ (c + 1) = ⊥ := by
    rw [← ideal_map_pow_of_surjective π Ideal.Quotient.mk_surjective J, hJ, Ideal.map_bot]
  have hv : (v : A ⧸ multipleIdeal k I) - 1 ∈ J.map π := by
    change π (u : A) - 1 ∈ J.map π
    rw [← map_one π, ← map_sub]
    exact Ideal.mem_map_of_mem π hu
  have hqv : q • ((v : A ⧸ multipleIdeal k I) - 1) = 0 := by
    change q • (π (u : A) - 1) = 0
    rw [← map_one π, ← map_sub, ← map_nsmul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  have he := unit_pow_pow_eq_one_of_nsmul (J.map π) q c hnil v hv hqv
  apply (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp
  exact congrArg Units.val he

end Plotkin
