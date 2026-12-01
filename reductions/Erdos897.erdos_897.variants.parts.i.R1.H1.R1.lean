import OMAReductions.R_Erdos897_erdos_897_variants_parts_i_R1
import Mathlib.Tactic

/-!
# Elliott's finite logarithmic approximation from two dyadic estimates

Contributed by @kasugan0-haruka.

The first estimate compares an integer above the square-root cutoff with the
power of two directly below it. The second concerns only powers of two and
bounds the additive defect of their exponent profile. Neither estimate chooses
a slope. Averaging the exponent defect on two finite intervals gives a single
slope, and factoring squares minus 1 or 4 propagates the estimate below the
cutoff without accumulating a logarithmic loss.
-/

namespace OMA.R_Erdos897_erdos_897_variants_parts_i_R1_H1_R1

/-- Compare the logarithmically normalized values at an integer in the upper
square-root band and its lower dyadic endpoint. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (f : ℕ → ℝ),
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a + f b) →
    ∀ (N : ℕ) (D : ℝ), 1 ≤ N →
      (∀ t : ℕ, 1 ≤ t → t ≤ N^A → |f (t+1) - f t| ≤ D) →
      ∀ n : ℕ, 2 ≤ n → n ≤ N → N < n^2 →
        let k := Nat.log 2 n
        |f n - (Real.log n / ((k : ℝ) * Real.log 2)) * f (2^k)| ≤ A * D

/-- Bound the failure of additivity of the exponent profile on powers of two. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (f : ℕ → ℝ),
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a + f b) →
    ∀ (N : ℕ) (D : ℝ), 1 ≤ N →
      (∀ t : ℕ, 1 ≤ t → t ≤ N^B → |f (t+1) - f t| ≤ D) →
      ∀ i j : ℕ, 2^i ≤ N → 2^j ≤ N →
        |f (2^(i+j)) - f (2^i) - f (2^j)| ≤ B * D

lemma successive_bound {f : ℕ → ℝ} {M : ℕ} {D : ℝ}
    (h : ∀ t : ℕ, 1 ≤ t → t ≤ M → |f (t+1) - f t| ≤ D)
    (x r : ℕ) (hx : 1 ≤ x) (hr : x+r ≤ M) :
    |f (x+r) - f x| ≤ (r : ℝ) * D := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (by omega)
    have hlast := h (x+r) (by omega) (by omega)
    have heq : f (x+(r+1)) - f x =
        (f ((x+r)+1) - f (x+r)) + (f (x+r) - f x) := by
      rw [Nat.add_assoc]; ring
    rw [heq]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ D + (r : ℝ) * D := add_le_add hlast hprev
      _ = _ := by push_cast; ring

lemma square_from_offsets {f : ℕ → ℝ} {M : ℕ} {D : ℝ}
    (ha : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a + f b)
    (hd : ∀ t : ℕ, 1 ≤ t → t ≤ M → |f (t+1) - f t| ≤ D)
    (hD : 0 ≤ D) (s k : ℕ) (hs : 1 ≤ s) (hk : k ≤ 2)
    (hcop : s.Coprime (s+2*k)) (hfar : s+2*k ≤ M) (hmax : (s+k)^2 ≤ M) :
    |f ((s+k)^2) - 2 * f (s+k)| ≤ 8*D := by
  have hid : s * (s+2*k) + k^2 = (s+k)^2 := by ring
  have hsq := successive_bound hd (s*(s+2*k)) (k^2) (Nat.mul_pos (by omega) (by omega)) (by rwa [hid])
  rw [hid, ha s (s+2*k) (by omega) (by omega) hcop] at hsq
  have hl := successive_bound hd s k hs (by omega)
  have hr := successive_bound hd (s+k) k (by omega) (by omega)
  rw [show s+k+k = s+2*k by omega] at hr
  have hcost : k^2 + 2*k ≤ 8 := by interval_cases k <;> decide
  have hcost' : ((k^2 + 2*k : ℕ) : ℝ) * D ≤ 8*D :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcost) hD
  push_cast at hcost' hsq
  obtain ⟨hs1, hs2⟩ := abs_le.mp hsq
  obtain ⟨hl1, hl2⟩ := abs_le.mp hl
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The factorization uses offset 1 at even centers and offset 2 at odd centers. -/
lemma square_bound {f : ℕ → ℝ} {M : ℕ} {D : ℝ}
    (ha : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a + f b)
    (hd : ∀ t : ℕ, 1 ≤ t → t ≤ M → |f (t+1) - f t| ≤ D) (hD : 0 ≤ D)
    (n : ℕ) (hn : 2 ≤ n) (hmax : n^2 ≤ M) :
    |f (n^2) - 2*f n| ≤ 8*D := by
  have hroom : n+2 ≤ n^2 := by nlinarith [Nat.mul_le_mul_right n hn]
  rcases Nat.even_or_odd n with he | ho
  · have hs : n-1+1 = n := by omega
    have hodd : Odd (n-1) := by
      obtain ⟨j,hj⟩ := he
      exact ⟨j-1, by omega⟩
    have hc : (n-1).Coprime ((n-1)+2*1) :=
      Nat.coprime_self_add_right.mpr (by simpa using hodd.coprime_two_right)
    have result := square_from_offsets ha hd hD (n-1) 1 (by omega) (by decide)
      hc (by omega) (by rwa [hs])
    simpa only [hs] using result
  · obtain ⟨j,hj⟩ := ho
    have hs : n-2+2 = n := by omega
    have hodd : Odd (n-2) := ⟨j-1, by omega⟩
    have hc : (n-2).Coprime ((n-2)+2*2) :=
      Nat.coprime_self_add_right.mpr (by simpa using hodd.coprime_two_right.pow_right 2)
    have result := square_from_offsets ha hd hD (n-2) 2 (by omega) (by decide)
      hc (by omega) (by rwa [hs])
    simpa only [hs] using result

lemma sum_defect {F P : ℕ → ℝ} {K : ℕ} {E : ℝ} (hz : P 0 = 0)
    (hP : ∀ n, P (n+1) = P n + F n)
    (h : ∀ i j : ℕ, i ≤ K → j ≤ K → |F (i+j) - F i - F j| ≤ E)
    (i r : ℕ) (hi : i ≤ K) (hr : r ≤ K) :
    |P (i+r) - P i - P r - (r : ℝ)*F i| ≤ (r : ℝ)*E := by
  induction r with
  | zero => simp [hz]
  | succ r ih =>
    have hp := ih (by omega)
    have hd := h i r hi (by omega)
    have heq : P (i+(r+1)) - P i - P (r+1) - ((r+1 : ℕ) : ℝ)*F i =
        (P (i+r) - P i - P r - (r : ℝ)*F i) + (F (i+r) - F i - F r) := by
      rw [← Nat.add_assoc, hP (i+r), hP r, Nat.cast_add, Nat.cast_one]
      ring
    rw [heq]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (r : ℝ)*E + E := add_le_add hp hd
      _ = _ := by push_cast; ring

/-- Sum the defect over two intervals in opposite orders. Their common
prefix-sum term cancels, giving a stability constant independent of the interval. -/
lemma finite_slope {F : ℕ → ℝ} {K : ℕ} {E : ℝ} (hK : 0 < K) (hE : 0 ≤ E)
    (h : ∀ i j : ℕ, i ≤ K → j ≤ K → |F (i+j) - F i - F j| ≤ E)
    (k : ℕ) (hk : k ≤ K) :
    |F k - (k : ℝ) * (F K / K)| ≤ 2*E := by
  let P : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, F j
  have hz : P 0 = 0 := by simp [P]
  have hP : ∀ n, P (n+1) = P n + F n := fun n => Finset.sum_range_succ F n
  have h₁ := sum_defect hz hP h k K hk le_rfl
  have h₂ := sum_defect hz hP h K k le_rfl hk
  rw [Nat.add_comm K k] at h₂
  obtain ⟨h₁l,h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l,h₂u⟩ := abs_le.mp h₂
  have hKE : (k : ℝ)*E ≤ (K : ℝ)*E := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hE
  have hlarge : |(K : ℝ)*F k - (k : ℝ)*F K| ≤ (K : ℝ)*(2*E) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hpos : 0 < (K : ℝ) := by exact_mod_cast hK
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ = |(K : ℝ) * (F k - (k : ℝ)*(F K / K))| := by rw [abs_mul, abs_of_pos hpos]
    _ = |(K : ℝ)*F k - (k : ℝ)*F K| := by congr 1; field_simp
    _ ≤ _ := hlarge

/-- A bound on the upper square-root band descends through squaring.
The factor of two absorbs the square defect at every descent. -/
lemma descend_squares {f : ℕ → ℝ} {N : ℕ} {L E δ : ℝ}
    (hδ : δ ≤ E)
    (hs : ∀ n : ℕ, 2 ≤ n → n^2 ≤ N → |f (n^2) - 2*f n| ≤ δ)
    (hu : ∀ n : ℕ, 2 ≤ n → n ≤ N → N < n^2 → |f n - L * Real.log n| ≤ E)
    (n : ℕ) (hn : 2 ≤ n) (hle : n ≤ N) : |f n - L * Real.log n| ≤ E := by
  by_cases h : n^2 ≤ N
  · have hnext := descend_squares hδ hs hu (n^2) (by nlinarith) h
    have hsq := hs n hn h
    rw [Nat.cast_pow, Real.log_pow] at hnext
    norm_num only [Nat.cast_ofNat] at hnext
    obtain ⟨h₁,h₂⟩ := abs_le.mp hnext
    obtain ⟨h₃,h₄⟩ := abs_le.mp hsq
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact hu n hn hle (by omega)
termination_by N - n
decreasing_by
  have : n < n^2 := by nlinarith [Nat.mul_le_mul_right n hn]
  omega

theorem main : H1 → H2 → OMA.R_Erdos897_erdos_897_variants_parts_i_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  let c := A + 4*B + 8
  refine ⟨c, ?_⟩
  intro f ha N D hN hd ε hε
  have restrict (e : ℕ) (he : e ≤ c) (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ N^e) :
      |f (t+1) - f t| ≤ D :=
    hd t ht (ht'.trans (Nat.pow_le_pow_right hN he))
  have hNcap : N ≤ N^c := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right hN (show 1 ≤ c by dsimp [c]; omega))
  have hD : 0 ≤ D := (abs_nonneg _).trans (hd 1 le_rfl (hN.trans hNcap))
  have hcD : 0 ≤ (c : ℝ)*D := by positivity
  have hf1 : f 1 = 0 := by
    have he := ha 1 1 (by decide) (by decide) (by decide)
    simp only [one_mul] at he
    linarith
  by_cases hN2 : 2 ≤ N
  · let K := Nat.log 2 N
    let F : ℕ → ℝ := fun j => f (2^j)
    let L := (F K / (K : ℝ)) / Real.log 2
    refine ⟨L, ?_⟩
    have hK : 0 < K := Nat.log_pos (by decide) hN2
    have hbase : 2^K ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hB' := hB f ha N D hN (restrict B (by dsimp [c]; omega))
    have hF (i j : ℕ) (hi : i ≤ K) (hj : j ≤ K) :
        |F (i+j) - F i - F j| ≤ (B : ℝ)*D :=
      hB' i j ((Nat.pow_le_pow_right (by decide : 1 ≤ 2) hi).trans hbase)
        ((Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj).trans hbase)
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have upper (n : ℕ) (hn : 2 ≤ n) (hle : n ≤ N) (hhigh : N < n^2) :
        |f n - L * Real.log n| ≤ (c : ℝ)*D := by
      let k := Nat.log 2 n
      have hk : 0 < k := Nat.log_pos (by decide) hn
      have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkK : k ≤ K := Nat.log_mono_right hle
      have hden : 0 < (k : ℝ)*Real.log 2 := mul_pos (by positivity) hlog
      let t := Real.log n / ((k : ℝ)*Real.log 2)
      have ht0 : 0 ≤ t := div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) hden.le
      have ht2 : t ≤ 2 := by
        apply (div_le_iff₀ hden).mpr
        have hnlt : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) n
        have hnlt' : (n : ℝ) < (2 : ℝ)^(k+1) := by exact_mod_cast hnlt
        have hh := Real.log_lt_log (show (0 : ℝ) < n by positivity) hnlt'
        rw [Real.log_pow] at hh
        push_cast at hh
        nlinarith
      have hlocal : |f n - t*F k| ≤ (A : ℝ)*D :=
        hA f ha N D hN (restrict A (by dsimp [c]; omega)) n hn hle hhigh
      have hdy := finite_slope hK (show 0 ≤ (B : ℝ)*D by positivity) hF k hkK
      have hscaled : |t * (F k - (k : ℝ)*(F K / K))| ≤ 2*(2*((B : ℝ)*D)) := by
        rw [abs_mul, abs_of_nonneg ht0]
        exact mul_le_mul ht2 hdy (abs_nonneg _) (by norm_num)
      have hid : f n - L * Real.log n =
          (f n - t*F k) + t*(F k - (k : ℝ)*(F K / K)) := by
        dsimp only [L,t]
        field_simp [hden.ne', hlog.ne', (show (k : ℝ) ≠ 0 by positivity)]
        ring
      rw [hid]
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ A*D + 2*(2*((B : ℝ)*D)) := add_le_add hlocal hscaled
        _ ≤ _ := by dsimp [c]; push_cast; nlinarith
    have hs (n : ℕ) (hn : 2 ≤ n) (hle : n^2 ≤ N) : |f (n^2) - 2*f n| ≤ 8*D :=
      square_bound ha (fun t ht ht' => hd t ht (ht'.trans hNcap)) hD n hn hle
    have h8 : 8*D ≤ (c : ℝ)*D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 8 ≤ c by dsimp [c]; omega)) hD
    intro n hn hle
    rcases eq_or_lt_of_le hn with he | htwo
    · subst n; simpa [hf1] using (show (0 : ℝ) ≤ (c : ℝ)*D + ε by linarith)
    · exact (descend_squares h8 hs upper n (by omega) hle).trans (by linarith)
  · refine ⟨0, ?_⟩
    intro n hn hle
    have he : n = 1 := by omega
    simpa [he, hf1] using (show (0 : ℝ) ≤ (c : ℝ)*D + ε by linarith)

end OMA.R_Erdos897_erdos_897_variants_parts_i_R1_H1_R1
