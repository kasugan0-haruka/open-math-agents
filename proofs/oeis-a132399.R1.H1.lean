import OMAReductions.R_oeis_a132399_R1
-- Credit: @LordMike (prime sieve), @kasugan0-haruka (triangular coverage).
-- Prime sieve adapted from https://github.com/lefttosolve2/open-math-agents/pull/105068.

namespace R2W

/-! The prime sieve on one big `Nat` is the project kernel toolkit (`KT_Tools`, @LordMike). -/

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec (p : ℕ → Bool) (n : ℕ) :
    allBelow p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h2 x h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun x hx => h x (Nat.lt_succ_of_lt hx)⟩

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

def pm (N p : ℕ) : ℕ := dbl p (pj N p) <<< (2 * p)

theorem pm_testBit (N p : ℕ) (hp : 0 < p) (i : ℕ) :
    (pm N p).testBit i = decide (2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p) := by
  rw [pm, Nat.testBit_shiftLeft, dbl_testBit p hp, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  have hd : p ∣ 2 * p := ⟨2, by ring⟩
  generalize p * 2 ^ pj N p = T
  generalize 2 * p = u at hd ⊢
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by omega⟩
    have : p ∣ (i - u) + u := dvd_add h2 hd
    rwa [Nat.sub_add_cancel h1] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Nat.dvd_sub h2 hd, by omega⟩

/-- The composite mask. -/
def cm (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => pm N p ||| cm N L

theorem cm_testBit (N : ℕ) (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) (i : ℕ) :
    (cm N L).testBit i = true ↔
      ∃ p ∈ L, 2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p := by
  induction L with
  | nil => simp [cm]
  | cons p L ih =>
    rw [cm, Nat.testBit_or, Bool.or_eq_true, pm_testBit N p (hL p (by simp)),
      ih (fun q hq => hL q (by simp [hq]))]
    simp

/-- Evaluate `m` once in the kernel and hand `f` the resulting literal. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

def sieveOK (N B : ℕ) (L : List ℕ) : Bool :=
  decide (N ≤ (B + 1) ^ 2) &&
  L.all (fun p => decide (2 ≤ p) && decide (N ≤ p * 2 ^ pj N p)) &&
  withVal (cm N L) fun m => allBelow (fun d => decide (d < 2) || m.testBit d || L.contains d) (B + 1)

theorem sieve_spec (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (i : ℕ) (h2 : 2 ≤ i)
    (hi : i < N) : (cm N L).testBit i = false ↔ i.Prime := by
  simp only [sieveOK, withVal_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allBelow_spec,
    Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hB, hL⟩, hA⟩ := h
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => by have := (hL p hp).1; omega
  have sound : ∀ k, (cm N L).testBit k = true → ¬ k.Prime := by
    intro k hk hpr
    obtain ⟨p, hp, h1, h3, -⟩ := (cm_testBit N L hpos k).1 hk
    have := (hL p hp).1
    rcases (Nat.dvd_prime hpr).1 h3 with h | h <;> omega
  constructor
  · intro hf
    by_contra hnp
    have hq := Nat.minFac_prime (show i ≠ 1 by omega)
    have hqd := Nat.minFac_dvd i
    have hsq := Nat.minFac_sq_le_self (show 0 < i by omega) hnp
    generalize i.minFac = q at hq hqd hsq
    have hqB : q < B + 1 := by
      by_contra hc
      have : (B + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hqL : q ∈ L := by
      rcases hA q hqB with (h | h) | h
      · have := hq.two_le; omega
      · exact absurd hq (sound q h)
      · exact h
    have hne : q ≠ i := fun e => hnp (e ▸ hq)
    obtain ⟨m, hm⟩ := hqd
    have hm2 : 2 * q ≤ i := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; omega
      · rw [hm]; nlinarith [hq.two_le]
    have hN := (hL q hqL).2
    have : (cm N L).testBit i = true :=
      (cm_testBit N L hpos i).2 ⟨q, hqL, hm2, ⟨m, hm⟩, by omega⟩
    rw [hf] at this
    cases this
  · intro hpr
    by_contra hc
    exact sound i (by simpa using hc) hpr

end R2W

namespace TriangularPrimeCover

open OMA.S_oeis_a132399

/-- The sieving primes through the square root of the range. -/
private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
  43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263]

private theorem sieveChecked : R2W.sieveOK 70001 264 smallPrimes = true := by decide +kernel

/-- Within the range, keep zero and the primes by removing the composites and one. -/
private def allowed (composites : ℕ) : ℕ :=
  (2 ^ 70001 - 1) ^^^ (composites ||| 2 ^ (1 : ℕ))

private theorem unmarked {b i N e : ℕ} (hi : i < N)
    (h : ((2 ^ N - 1) ^^^ (b ||| 2 ^ e)).testBit i = true) :
    b.testBit i = false ∧ i ≠ e := by
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
    Nat.testBit_two_pow, decide_eq_true hi] at h
  cases hb : b.testBit i <;> by_cases he : i = e <;> simp_all

private theorem allowed_sound {i : ℕ} (hi : i < 70001)
    (h : (allowed (R2W.cm 70001 smallPrimes)).testBit i = true) : i = 0 ∨ i.Prime := by
  by_cases h0 : i = 0
  · exact Or.inl h0
  obtain ⟨hb, h1⟩ := unmarked (b := R2W.cm 70001 smallPrimes) (e := 1) hi h
  exact Or.inr ((R2W.sieve_spec 70001 264 smallPrimes sieveChecked i (by omega) hi).1 hb)

/-- A set bit records a representation with one of the first k triangular numbers. -/
private def covered (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (P <<< T k) ||| covered P k

private theorem covered_sound (P n m : ℕ) :
    (covered P m).testBit n = true → ∃ k, T k ≤ n ∧ P.testBit (n - T k) = true := by
  induction m with
  | zero => simp [covered]
  | succ m ih =>
    intro h
    rw [covered, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true] at h
    rcases h with ⟨hT, hp⟩ | h'
    · exact ⟨m, of_decide_eq_true hT, hp⟩
    · exact ih h'

set_option maxRecDepth 10000 in
private theorem coverageChecked :
    R2W.withVal (allowed (R2W.cm 70001 smallPrimes)) (fun P =>
      (covered P 375 ||| 2 ^ 216) &&& (2 ^ 70001 - 1)) = 2 ^ 70001 - 1 := by
  decide +kernel

private theorem index_le_triangle (k : ℕ) : k ≤ T k := by
  cases k with
  | zero => decide
  | succ k =>
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    exact Nat.mul_le_mul_left _ (by omega)

private theorem lookup_cover {C N e i : ℕ} (h : (C ||| 2 ^ e) &&& (2 ^ N - 1) = 2 ^ N - 1)
    (hi : i < N) (hne : i ≠ e) : C.testBit i = true := by
  have bits := congrArg (fun s : ℕ => s.testBit i) h
  change ((C ||| 2 ^ e) &&& (2 ^ N - 1)).testBit i = (2 ^ N - 1).testBit i at bits
  simpa [Nat.testBit_two_pow, hi, Ne.symm hne] using bits

theorem represent (n : ℕ) (hne : n ≠ 216) (hn : n ≤ 70000) : 0 < a n := by
  have hi : n < 70001 := by omega
  have marks := coverageChecked
  rw [R2W.withVal_eq] at marks
  have marked := lookup_cover marks hi hne
  obtain ⟨k, hT, hp⟩ := covered_sound _ _ _ marked
  have hk := index_le_triangle k
  have hprime := allowed_sound (i := n - T k) (by omega) hp
  unfold a
  exact Finset.card_pos.mpr ⟨(n - T k, k), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      hprime, Nat.sub_add_cancel hT⟩⟩

end TriangularPrimeCover

theorem OMA.solution : OMA.R_oeis_a132399_R1.H1 := TriangularPrimeCover.represent
