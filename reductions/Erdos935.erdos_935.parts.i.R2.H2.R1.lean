import OMAReductions.R_Erdos935_erdos_935_parts_i_R2
import Mathlib.Data.Nat.Squarefree

/-!
Every powerful part is a square times a cube with squarefree base. The two
remaining estimates concern square divisors and mixed divisors with a large
squarefree cube base. For a small base, the square estimate at twice the
exponent absorbs the extra factor. Intervals of two integers are handled
unconditionally.
-/

namespace OMA.R_Erdos935_erdos_935_parts_i_R2_H2_R1

open Filter

private theorem squarefree_prime_product (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime := hs p (Finset.mem_insert_self p s)
    have hrest : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Nat.squarefree_mul_iff]
    refine ⟨hprime.coprime_iff_not_dvd.mpr ?_, hprime.prime.squarefree, ih hrest⟩
    intro hd
    obtain ⟨q, hq, hpq⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
    have he := ((hrest q hq).dvd_iff_eq hprime.ne_one).mp hpq
    exact hp (by simpa [he] using hq)

private theorem powerful_dvd (m : ℕ) (hm : m ≠ 0) : Erdos367.B 2 m ∣ m := by
  have h := Finset.prod_dvd_prod_of_subset
    (m.primeFactors.filter (fun p => 2 ≤ m.factorization p)) m.primeFactors
    (fun p => p ^ m.factorization p) (Finset.filter_subset _ _)
  calc
    Erdos367.B 2 m ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p := h
    _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm

private theorem split_exponent (k : ℕ) (hk : 2 ≤ k) :
    k = (k - 3 * (k % 2)) / 2 * 2 + k % 2 * 3 := by omega

/-- Split every retained exponent as twice an integer plus three times its parity. -/
private theorem powerful_decomposition (m : ℕ) :
    ∃ a b : ℕ, Squarefree b ∧ Erdos367.B 2 m = a ^ 2 * b ^ 3 := by
  classical
  let s := m.primeFactors.filter (fun p => 2 ≤ m.factorization p)
  let e := m.factorization
  let u (p : ℕ) := (e p - 3 * (e p % 2)) / 2
  let t := s.filter (fun p => e p % 2 = 1)
  let b := ∏ p ∈ t, p
  have hsf : Squarefree b := by
    apply squarefree_prime_product
    intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hb : b = ∏ p ∈ s, p ^ (e p % 2) := by
    change (∏ p ∈ s.filter (fun p => e p % 2 = 1), p) = _
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases h : e p % 2 = 1
    · simp [h]
    · have hzero : e p % 2 = 0 := by omega
      simp [hzero]
  refine ⟨∏ p ∈ s, p ^ u p, b, hsf, ?_⟩
  change (∏ p ∈ s, p ^ e p) = _
  calc
    (∏ p ∈ s, p ^ e p) =
        ∏ p ∈ s, (p ^ u p) ^ 2 * (p ^ (e p % 2)) ^ 3 := by
      apply Finset.prod_congr rfl
      intro p hp
      have hge : 2 ≤ e p := (Finset.mem_filter.mp hp).2
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact congrArg (fun k : ℕ => p ^ k) (split_exponent _ hge)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, hb]

private theorem short_interval (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, (Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 1), m)) ^ j < n ^ (2 * j + 1) := by
  filter_upwards [eventually_gt_atTop (2 ^ j : ℕ)] with n hn
  have hnpos : 0 < n := lt_trans (by positivity) hn
  have hset : Finset.Icc n (n + 1) = {n, n + 1} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hprod : (∏ m ∈ Finset.Icc n (n + 1), m) = n * (n + 1) := by simp [hset]
  have hpos : 0 < (∏ m ∈ Finset.Icc n (n + 1), m) := by rw [hprod]; positivity
  have hle := Nat.le_of_dvd hpos (powerful_dvd _ hpos.ne')
  calc
    (Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 1), m)) ^ j ≤ (2 * n ^ 2) ^ j := by
      apply Nat.pow_le_pow_left
      apply hle.trans
      rw [hprod]
      calc
        n * (n + 1) ≤ n * (2 * n) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * n ^ 2 := by ring
    _ = 2 ^ j * n ^ (2 * j) := by rw [mul_pow, ← pow_mul]
    _ < n * n ^ (2 * j) := Nat.mul_lt_mul_of_pos_right hn (pow_pos hnpos _)
    _ = n ^ (2 * j + 1) := by rw [pow_succ, mul_comm]

/-- Eventual bound on square divisors of products of at least three consecutive integers. -/
def H1 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    ∀ s : ℕ, s ^ 2 ∣ (∏ m ∈ Finset.Icc n (n + ℓ), m) → (s ^ 2) ^ j < n ^ (2 * j + 1)

/-- Mixed divisors only require a separate estimate when the squarefree cube base is large. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    ∀ a b : ℕ, Squarefree b → n < b ^ (2 * j) → a ^ 2 * b ^ 3 ∣ (∏ m ∈ Finset.Icc n (n + ℓ), m) →
      (a ^ 2 * b ^ 3) ^ j < n ^ (2 * j + 1)

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_i_R2.H2 := by
  intro hs hmixed j hj ℓ hℓ
  by_cases hlen : 2 ≤ ℓ
  · filter_upwards [hs (2*j) (by omega) ℓ hlen, hmixed j hj ℓ hlen,
      eventually_gt_atTop (0 : ℕ)] with n hsq hmix hn
    let N := (∏ m ∈ Finset.Icc n (n + ℓ), m)
    have hN : N ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro m hm
      have hmn := (Finset.mem_Icc.mp hm).1
      omega
    obtain ⟨a, b, hsf, he⟩ := powerful_decomposition N
    have hd : a ^ 2 * b ^ 3 ∣ N := he ▸ powerful_dvd N hN
    change (Erdos367.B 2 N) ^ j < _
    rw [he]
    by_cases hbig : n < b ^ (2*j)
    · exact hmix a b hsf hbig hd
    · have hfactor : a ^ 2 * b ^ 3 = (a*b) ^ 2 * b := by ring
      have hdiv : (a*b)^2 ∣ N := (dvd_mul_right ((a*b)^2) b).trans (hfactor ▸ hd)
      have hsmall := hsq (a*b) hdiv
      have hlt : ((a ^ 2 * b ^ 3) ^ j) ^ 2 < (n ^ (2*j+1)) ^ 2 := by
        calc
          ((a ^ 2 * b ^ 3) ^ j) ^ 2 = ((a*b)^2) ^ (2*j) * b ^ (2*j) := by
            rw [← pow_mul, Nat.mul_comm j 2, hfactor, mul_pow]
          _ ≤ ((a*b)^2) ^ (2*j) * n := Nat.mul_le_mul_left _ (by omega)
          _ < n ^ (2*(2*j)+1) * n := Nat.mul_lt_mul_of_pos_right hsmall hn
          _ = (n ^ (2*j+1)) ^ 2 := by
            rw [← pow_succ, ← pow_mul]
            congr 1
            omega
      exact lt_of_not_ge fun h => hlt.not_ge (Nat.pow_le_pow_left h 2)
  · have h : ℓ = 1 := by omega
    subst ℓ
    exact short_interval j

end OMA.R_Erdos935_erdos_935_parts_i_R2_H2_R1
