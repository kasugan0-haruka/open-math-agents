import OMAReductions.R_mse_4887134_R1_H2_R2

/-!
If a product of two odd primes passes the base-two Fermat test, each prime
divides two raised to the other prime minus one, minus one. For a Proth
number of the form considered here, this bounds the exponent in terms of
the smaller factor. A finite kernel calculation then excludes smaller
factors at most seven in the semiprime case.
-/

-- Credit: @kasugan0-haruka
namespace OMA.R_mse_4887134_R1_H2_R2_H2_R1

/-- The two-prime case, with both local Fermat tests and a bound on the exponent. -/
def H1 : Prop :=
  ∀ k p q : ℕ, 1 ≤ k → (k % 10 ≠ 7 ∧ k % 18 ≠ 14 ∧ k % 28 ≠ 9 ∧ k % 36 ≠ 28 ∧ k % 52 ≠ 9 ∧
     k % 58 ≠ 37 ∧ k % 60 ≠ 24 ∧ k % 66 ≠ 60 ∧ k % 39 ≠ 29 ∧ k % 82 ≠ 51 ∧
     k % 100 ≠ 81 ∧ k % 51 ≠ 42 ∧ k % 106 ≠ 89) →
    p.Prime → q.Prime → 7 < p → p ≤ q → k < 2 * p →
    2 ^ (p - 1) ≡ 1 [MOD q] → 2 ^ (q - 1) ≡ 1 [MOD p] → 3 * 2 ^ k + 1 ≠ p * q

/-- Among numbers without a two-prime factorization, rule out false positives. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (k % 10 ≠ 7 ∧ k % 18 ≠ 14 ∧ k % 28 ≠ 9 ∧ k % 36 ≠ 28 ∧ k % 52 ≠ 9 ∧
     k % 58 ≠ 37 ∧ k % 60 ≠ 24 ∧ k % 66 ≠ 60 ∧ k % 39 ≠ 29 ∧ k % 82 ≠ 51 ∧
     k % 100 ≠ 81 ∧ k % 51 ≠ 42 ∧ k % 106 ≠ 89) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ 3 * 2 ^ k + 1 = p * q) →
    2 ^ (3 * 2 ^ k) ≡ 1 [MOD 3 * 2 ^ k + 1] → (3 * 2 ^ k + 1).Prime

/-- Reduce the exponent of the Fermat test modulo the prime cofactor. -/
theorem cofactor_test {k p q : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hprod : 3 * 2 ^ k + 1 = p * q)
    (h : 2 ^ (3 * 2 ^ k) ≡ 1 [MOD 3 * 2 ^ k + 1]) :
    2 ^ (p - 1) ≡ 1 [MOD q] := by
  have hqd : q ∣ 3 * 2 ^ k + 1 := hprod ▸ dvd_mul_left q p
  have htwo : 2 ∣ 3 * 2 ^ k :=
    (dvd_pow_self 2 (by omega : k ≠ 0)).trans (dvd_mul_left _ _)
  have hnq : ¬ 2 ∣ q := by
    intro hq2
    have := hq2.trans hqd
    omega
  have hcop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr hnq
  have hfield : 2 ^ (q - 1) ≡ 1 [MOD q] := by
    simpa [Nat.totient_prime hq] using Nat.ModEq.pow_totient hcop
  have hqs : q - 1 + 1 = q := Nat.sub_add_cancel hq.pos
  have hps : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have e : 3 * 2 ^ k = (q - 1) * p + (p - 1) := by
    nlinarith only [hprod, hps, congrArg (fun v : ℕ => v * p) hqs]
  have hlocal := h.of_dvd hqd
  rw [e, pow_add, pow_mul] at hlocal
  simpa using ((hfield.pow p).mul_right (2 ^ (p - 1))).symm.trans hlocal

/-- The semiprime test forces the smaller factor to grow with the exponent. -/
theorem exponent_bound {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hprod : 3 * 2 ^ k + 1 = p * q) (ht : 2 ^ (p - 1) ≡ 1 [MOD q]) :
    k < 2 * p := by
  have hp2 := hp.two_le
  have hone : 1 < 2 ^ (p - 1) := one_lt_pow₀ (by decide) (by omega)
  have hd := (Nat.modEq_iff_dvd' hone.le).mp ht.symm
  have hqle := Nat.le_of_dvd (by omega : 0 < 2 ^ (p - 1) - 1) hd
  have hmon := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le p 1)
  have qle : q ≤ 2 ^ p := by omega
  have ple : p < 2 ^ p := Nat.lt_two_pow_self
  have hpow : 2 ^ k < 2 ^ (p + p) := by
    rw [pow_add]
    calc
      2 ^ k ≤ p * q := by omega
      _ < 2 ^ p * q := Nat.mul_lt_mul_of_pos_right ple hq.pos
      _ ≤ 2 ^ p * 2 ^ p := Nat.mul_le_mul_left _ qle
  by_contra! hle
  have hle' := Nat.pow_le_pow_right (by decide : 0 < 2) (show p + p ≤ k by omega)
  omega

theorem residue_by_squaring (m k : ℕ) :
    2 ^ (3 * 2 ^ k) % m = Nat.rec (8 % m) (fun _ r => r * r % m) k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc, pow_mul, pow_two, Nat.mul_mod, ih]

theorem small_test (k : ℕ) (hk : k < 14) :
    2 ^ (3 * 2 ^ k) ≡ 1 [MOD 3 * 2 ^ k + 1] → (3 * 2 ^ k + 1).Prime := by
  intro h
  change 2 ^ (3 * 2 ^ k) % (3 * 2 ^ k + 1) = 1 % (3 * 2 ^ k + 1) at h
  rw [residue_by_squaring] at h
  interval_cases k <;> first | (exfalso; exact (by decide +kernel : ¬ _) h) | norm_num

theorem main : H1 → H2 → OMA.R_mse_4887134_R1_H2_R2.H2 := by
  intro h1 h2 k hk sieve h
  by_cases hs : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ 3 * 2 ^ k + 1 = p * q
  · obtain ⟨p, q, hp, hq, hpq, he⟩ := hs
    have tq := cofactor_test hk hp hq he h
    have tp := cofactor_test hk hq hp (he.trans (Nat.mul_comm p q)) h
    have bound := exponent_bound hp hq he tq
    by_cases small : k < 14
    · exact small_test k small h
    · exact (h1 k p q hk sieve hp hq (by omega) hpq bound tq tp he).elim
  · exact h2 k hk sieve hs h

end OMA.R_mse_4887134_R1_H2_R2_H2_R1
