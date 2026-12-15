import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

/-! # Separating an element using powers prime to each prime divisor -/

namespace Plotkin

variable {G : Type*} [Group G]

theorem eq_one_of_prime_to_powers (g : G) (k c : ℕ) (hk : g ^ (k ^ c) = 1)
    (hpowers : ∀ p : ℕ, p.Prime → p ∣ k → ∃ q : ℕ, q.Coprime p ∧ g ^ q = 1) : g = 1 := by
  by_contra hg
  have ho : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.mp h)
  obtain ⟨p, hp, hpo⟩ := Nat.exists_prime_and_dvd ho
  have hpk : p ∣ k := hp.dvd_of_dvd_pow (hpo.trans (orderOf_dvd_of_pow_eq_one hk))
  obtain ⟨q, hq, hgq⟩ := hpowers p hp hpk
  exact (hp.coprime_iff_not_dvd.mp hq.symm) (hpo.trans (orderOf_dvd_of_pow_eq_one hgq))

end Plotkin
