import Plotkin.LowerCentralGraded

/-! # The Jacobi identity induced by the Hall-Witt identity -/

namespace Plotkin.LowerCentralGraded

noncomputable section

open scoped commutatorElement

variable {G : Type*} [Group G]

private theorem hallWitt (x y z : G) :
    ⁅z, ⁅x, y⁆⁆ = x * z * ⁅y, ⁅z⁻¹, x⁻¹⁆⁆⁻¹ * z⁻¹ *
      y * ⁅x⁻¹, ⁅y⁻¹, z⁆⁆⁻¹ * y⁻¹ * x⁻¹ := by
  simp only [commutatorElement_def]
  group

private theorem hallWitt_rhs (x y z u v : G)
    (hux : Commute u x) (huz : Commute u z) (hvx : Commute v x) (hvy : Commute v y) :
    x * z * u⁻¹ * z⁻¹ * y * v⁻¹ * y⁻¹ * x⁻¹ = u⁻¹ * v⁻¹ := by
  have hu : z * u⁻¹ * z⁻¹ = u⁻¹ := by rw [huz.inv_left.symm.eq, mul_inv_cancel_right]
  have hv : y * v⁻¹ * y⁻¹ = v⁻¹ := by rw [hvy.inv_left.symm.eq, mul_inv_cancel_right]
  have hx : Commute x (u⁻¹ * v⁻¹) := hux.symm.inv_right.mul_right hvx.symm.inv_right
  calc
    x * z * u⁻¹ * z⁻¹ * y * v⁻¹ * y⁻¹ * x⁻¹ =
        x * (z * u⁻¹ * z⁻¹) * (y * v⁻¹ * y⁻¹) * x⁻¹ := by group
    _ = x * (u⁻¹ * v⁻¹) * x⁻¹ := by rw [hu, hv, mul_assoc x]
    _ = u⁻¹ * v⁻¹ := by rw [hx.eq, mul_inv_cancel_right]

theorem quotient_jacobi (i j k : ℕ) (x : term G i) (y : term G j) (z : term G k) :
    let q := QuotientGroup.mk' (term G (i + j + k + 1))
    q ⁅(x : G), ⁅(y : G), (z : G)⁆⁆ =
      q ⁅⁅(x : G), (y : G)⁆, (z : G)⁆ * q ⁅(y : G), ⁅(x : G), (z : G)⁆⁆ := by
  let q := QuotientGroup.mk' (term G (i + j + k + 1))
  let u := ⁅(y : G), ⁅(z : G)⁻¹, (x : G)⁻¹⁆⁆
  let v := ⁅(x : G)⁻¹, ⁅(y : G)⁻¹, (z : G)⁆⁆
  have hu : u ∈ term G (i + j + k) := by
    simpa only [u, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      commutator_mem_term G y.property
        (commutator_mem_term G ((term G k).inv_mem z.property) ((term G i).inv_mem x.property))
  have hv : v ∈ term G (i + j + k) := by
    simpa only [v, Nat.add_assoc] using
      commutator_mem_term G ((term G i).inv_mem x.property)
        (commutator_mem_term G ((term G j).inv_mem y.property) z.property)
  have hU : q u = (q ⁅(y : G), ⁅(x : G), (z : G)⁆⁆)⁻¹ := by
    let a : term G (k + i) :=
      ⟨⁅(z : G)⁻¹, (x : G)⁻¹⁆,
        commutator_mem_term G ((term G k).inv_mem z.property) ((term G i).inv_mem x.property)⟩
    let b : term G (k + i) := ⟨⁅(z : G), (x : G)⁆, commutator_mem_term G z.property x.property⟩
    have hab : layerMap G (k + i) a = layerMap G (k + i) b := bracketRep_inv_inv G k i z x
    have h := quotient_commutator_congr_right G j (k + i) y a b hab
    rw [show j + (k + i) + 1 = i + j + k + 1 by omega] at h
    have h' := quotient_commutator_inv_right G j (i + k) y
      ⟨⁅(x : G), (z : G)⁆, commutator_mem_term G x.property z.property⟩
    rw [show j + (i + k) + 1 = i + j + k + 1 by omega] at h'
    change q u = q ⁅(y : G), ⁅(z : G), (x : G)⁆⁆ at h
    rw [← commutatorElement_inv (x : G) (z : G)] at h
    exact h.trans h'
  have hV : q v = q ⁅(x : G), ⁅(y : G), (z : G)⁆⁆ := by
    let a : term G (j + k) :=
      ⟨⁅(y : G)⁻¹, (z : G)⁆, commutator_mem_term G ((term G j).inv_mem y.property) z.property⟩
    let b : term G (j + k) := ⟨⁅(y : G), (z : G)⁆, commutator_mem_term G y.property z.property⟩
    have hab : layerMap G (j + k) a = layerMap G (j + k) b⁻¹ := by
      rw [map_inv]
      exact bracketRep_inv_left G j k y z
    have h := quotient_commutator_congr_right G i (j + k) x⁻¹ a b⁻¹ hab
    have h' := quotient_commutator_inv_inv G i (j + k) x b
    rw [show i + (j + k) + 1 = i + j + k + 1 by omega] at h h'
    exact h.trans h'
  have hw := congrArg q (hallWitt (x : G) (y : G) (z : G))
  simp only [map_mul, map_inv] at hw
  have hs := hallWitt_rhs (q x) (q y) (q z) (q u) (q v)
    (quotient_commutes_of_mem_term G _ hu x)
    (quotient_commutes_of_mem_term G _ hu z)
    (quotient_commutes_of_mem_term G _ hv x)
    (quotient_commutes_of_mem_term G _ hv y)
  have h : q ⁅(z : G), ⁅(x : G), (y : G)⁆⁆ =
      q ⁅(y : G), ⁅(x : G), (z : G)⁆⁆ * (q ⁅(x : G), ⁅(y : G), (z : G)⁆⁆)⁻¹ := by
    have hh := hw.trans hs
    rwa [hU, hV, inv_inv] at hh
  have h' := congrArg Inv.inv h
  rw [← map_inv, commutatorElement_inv, mul_inv_rev, inv_inv] at h'
  have h'' := congrArg (fun a => a * q ⁅(y : G), ⁅(x : G), (z : G)⁆⁆) h'
  simpa only [inv_mul_cancel_right] using h''.symm

theorem bracket_leibniz (i j k : ℕ) (x : LayerGroup G i) (y : LayerGroup G j)
    (z : LayerGroup G k) :
    transport G (Nat.add_assoc i j k).symm (bracket G i (j + k) x (bracket G j k y z)) =
      bracket G (i + j) k (bracket G i j x y) z *
        transport G (show j + (i + k) = i + j + k by omega)
          (bracket G j (i + k) y (bracket G i k x z)) := by
  obtain ⟨a, rfl⟩ := layerMap_surjective G i x
  obtain ⟨b, rfl⟩ := layerMap_surjective G j y
  obtain ⟨c, rfl⟩ := layerMap_surjective G k z
  simp only [bracket_layerMap, bracketRep, transport_layerMap]
  apply layerInclusion_injective G (i + j + k)
  simp only [map_mul, layerInclusion_layerMap]
  exact quotient_jacobi i j k a b c

end

end Plotkin.LowerCentralGraded
