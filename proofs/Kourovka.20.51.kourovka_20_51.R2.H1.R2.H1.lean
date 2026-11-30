import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R2_H1_R2

-- Step Kourovka.20.51.kourovka_20_51.R2.H1.R2.H1: hypothesis H1 of reduction Kourovka.20.51.kourovka_20_51.R2.H1.R2
-- Credit: @kasugan0-haruka
-- H1 := ∀ t : ℕ, t.Prime → 3 < t → t ≤ 1000 →   ∃ d : ℕ, 1 < d ∧ d < t ∧ Odd d ∧     ∀ p : ℕ, p.Prime → p ∣ d*(t-d)+1 → d ∣ p-1

private def trial (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ ¬ d ∣ n))

private theorem trial_iff (n : ℕ) : trial n = true ↔ n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun p hp hpn => (h p (by omega)).resolve_left (by omega)⟩
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun p hp => ?_⟩
    by_cases hl : p < 2
    · exact Or.inl hl
    · exact Or.inr (h p (by omega) (by omega))

private def witnesses : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21]

private def good (t d : ℕ) : Bool :=
  decide (1 < d ∧ d < t ∧ d % 2 = 1 ∧ trial (d * (t - d) + 1) = true)

private def testPrime (t : ℕ) : Bool :=
  if trial t = true ∧ 3 < t then witnesses.any (good t) else true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range 1001).all testPrime = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R2.H1 := by
  intro t ht h₃ hbound
  have hrow := List.all_eq_true.mp checked t (List.mem_range.mpr (by omega))
  rw [testPrime, if_pos ⟨(trial_iff t).2 ht, h₃⟩] at hrow
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hrow
  have facts : 1 < d ∧ d < t ∧ d % 2 = 1 ∧ trial (d * (t - d) + 1) = true :=
    of_decide_eq_true hd
  refine ⟨d, facts.1, facts.2.1, Nat.odd_iff.mpr facts.2.2.1, ?_⟩
  intro p hp hdiv
  rcases (Nat.dvd_prime ((trial_iff _).1 facts.2.2.2)).mp hdiv with h | h
  · exact (hp.ne_one h).elim
  · subst p
    simpa using dvd_mul_right d (t - d)
