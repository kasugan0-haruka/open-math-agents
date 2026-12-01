import OMAReductions.R_oeis_a391055_R1

/-!
For an odd prime p, any step which does not decrease has
2 * (f p + 1) = 3 * (p + 1). Such a step consumes one factor of two
from p + 1. Every orbit from an admissible start therefore reaches 2
or a prime followed by a strict drop. It suffices to compare successive
drop sites, and only sites reachable from the original starts are needed.
-/

namespace OMA.R_oeis_a391055_R1_H1_R2

open OMA.S_oeis_a391055
open OMA.R_oeis_a391055_R1 (gpf_spec)

private theorem prime_step (p : ℕ) (hp : 1 ≤ p) : (f p).Prime := (gpf_spec _ (by omega : 2 ≤ 3*p+1)).1

private theorem nondecreasing_step {p : ℕ} (hp : p.Prime) (htwo : p ≠ 2) (hle : p ≤ f p) :
    2 * (f p + 1) = 3 * (p + 1) := by
  have hodd := hp.odd_of_ne_two htwo
  have hp2 := hp.two_le
  have hq := prime_step p (by omega)
  have hqodd := hq.odd_of_ne_two (by omega)
  obtain ⟨d, hd⟩ := (gpf_spec (3*p+1) (by omega)).2
  change 3*p+1 = f p * d at hd
  have heven : Even (3*p+1) := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨3*r+2, by omega⟩
  rw [hd, Nat.even_mul] at heven
  have hneven : ¬ Even (f p) := by
    rintro ⟨i, hi⟩
    obtain ⟨k, hk⟩ := hqodd
    omega
  obtain ⟨r, hr⟩ := heven.resolve_left hneven
  have hlt : d < 4 := by
    by_contra! h
    have hprod : p * 4 ≤ f p * d := Nat.mul_le_mul hle h
    omega
  have hd2 : d = 2 := by
    by_cases hz : d = 0
    · simp [hz] at hd
    · omega
  rw [hd2] at hd
  omega

private theorem reach_drop_aux (t p : ℕ) (hp : p.Prime) (hv : ¬ 2^t ∣ p+1) :
    ∃ k q : ℕ, f^[k] p = q ∧ q.Prime ∧ (q = 2 ∨ f q < q) := by
  induction t generalizing p with
  | zero => simp at hv
  | succ t ih =>
    by_cases htwo : p = 2
    · exact ⟨0, p, rfl, hp, Or.inl htwo⟩
    by_cases hdrop : f p < p
    · exact ⟨0, p, rfl, hp, Or.inr hdrop⟩
    have heq := nondecreasing_step hp htwo (by omega)
    have hv' : ¬ 2^t ∣ f p + 1 := by
      intro h
      apply hv
      have hd : 2^(t+1) ∣ 3*(p+1) := by
        rw [← heq, pow_succ']
        exact Nat.mul_dvd_mul_left 2 h
      exact ((by decide : Nat.Coprime 2 3).pow_left _).dvd_of_dvd_mul_left hd
    obtain ⟨k, q, he, hq, hstop⟩ := ih (f p) (prime_step p (by have := hp.two_le; omega)) hv'
    exact ⟨k+1, q, by simpa only [Function.iterate_succ_apply] using he, hq, hstop⟩

private theorem reach_drop {p : ℕ} (hp : p.Prime) :
    ∃ k q : ℕ, f^[k] p = q ∧ q.Prime ∧ (q = 2 ∨ f q < q) := by
  apply reach_drop_aux (p+1) p hp
  exact Nat.not_dvd_of_pos_of_lt (by omega) (Nat.lt_two_pow_self)

/-- From a reachable drop at a prime congruent to one modulo four, reach 2 or a smaller drop. -/
def H1 : Prop :=
  ∀ x : ℕ, 1 ≤ x → (3*x+1).Prime → ∀ r p : ℕ, f^[r] x = p → p.Prime →
    f p < p → p % 4 = 1 →
    ∃ k q : ℕ, f^[k] p = q ∧ (q = 2 ∨ (q.Prime ∧ f q < q ∧ q < p))

/-- The same first-return bound for reachable drops at primes congruent to three modulo four. -/
def H2 : Prop :=
  ∀ x : ℕ, 1 ≤ x → (3*x+1).Prime → ∀ r p : ℕ, f^[r] x = p → p.Prime →
    f p < p → p % 4 = 3 →
    ∃ k q : ℕ, f^[k] p = q ∧ (q = 2 ∨ (q.Prime ∧ f q < q ∧ q < p))

theorem main : H1 → H2 → OMA.R_oeis_a391055_R1.H1 := by
  intro h1 h3 x hx hprime
  have join {p q : ℕ} {r k : ℕ} (hr : f^[r] x = p) (hk : f^[k] p = q) :
      f^[k+r] x = q := by simpa only [Function.iterate_add_apply, hr] using hk
  have finish (p : ℕ) : ∀ r : ℕ, f^[r] x = p → p.Prime → f p < p → ∃ k : ℕ, f^[k] x = 2 := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro r hr hp hdrop
      by_cases ht : p = 2
      · exact ⟨r, hr.trans ht⟩
      have ho := hp.odd_of_ne_two ht
      have cases4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨b, hb⟩ := ho; omega
      obtain ⟨k, q, hk, hs⟩ := cases4.elim (h1 x hx hprime r p hr hp hdrop) (h3 x hx hprime r p hr hp hdrop)
      have hq := join hr hk
      rcases hs with ht | ⟨hqp, hqd, hql⟩
      · exact ⟨k+r, hq.trans ht⟩
      · exact ih q hql (k+r) hq hqp hqd
  obtain ⟨k, q, hk, hq, ht⟩ := reach_drop (prime_step x hx)
  have hr : f^[k+1] x = q := by simpa only [Function.iterate_succ_apply] using hk
  rcases ht with ht | hd
  · exact ⟨k+1, hr.trans ht⟩
  · exact finish q (k+1) hr hq hd

end OMA.R_oeis_a391055_R1_H1_R2
