import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Detecting integral membership one prime at a time

This elementary denominator criterion allows a local construction to prove
membership in an integral submodule. No finite-generation assumption is needed.
-/

namespace Plotkin

noncomputable section

variable {A : Type*} [AddCommGroup A]

/-- If, for every prime `p`, an integer not divisible by `p` takes `x` into
`S`, then `x` itself belongs to `S`. -/
theorem mem_of_smul_mem_away_every_prime (S : Submodule ℤ A) (x : A)
    (h : ∀ p : ℕ, p.Prime → ∃ k : ℤ, ¬(p : ℤ) ∣ k ∧ k • x ∈ S) : x ∈ S := by
  by_contra hx
  let I : Ideal ℤ := S.comap (LinearMap.toSpanSingleton ℤ A x)
  have hI : I ≠ ⊤ := by
    intro he
    have h1 : (1 : ℤ) ∈ I := he ▸ Submodule.mem_top
    exact hx (by simpa [I] using h1)
  let d := Submodule.IsPrincipal.generator I
  have hd : d ∈ I := Submodule.IsPrincipal.generator_mem I
  have hd1 : d.natAbs ≠ 1 := by
    intro he
    exact hI (I.eq_top_of_isUnit_mem hd (Int.isUnit_iff_natAbs_eq.mpr he))
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
  obtain ⟨k, hpk, hk⟩ := h p hp
  have hkI : k ∈ I := hk
  have hdk : d ∣ k := by
    rw [← I.span_singleton_generator, Ideal.mem_span_singleton] at hkI
    exact hkI
  exact hpk ((Int.natCast_dvd.mpr hpd).trans hdk)

end

end Plotkin
