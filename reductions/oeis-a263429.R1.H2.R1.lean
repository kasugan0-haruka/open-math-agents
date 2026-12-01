import OMAReductions.R_oeis_a263429_R1

/-!
Pairing the factors indexed by k and p-k turns a shift by p into a
uniform shift by 2p². In the resulting polynomial only the first two
nonconstant coefficients can contribute modulo p⁵.
Credit: @kasugan0-haruka
-/

namespace OMA.R_oeis_a263429_R1_H2_R1

open Finset Polynomial

/-- The quadratic coefficient vanishes modulo p. Modulo p the roots
are the nonzero squares, each occurring once. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p % 4 = 3 →
    let P := ∏ i ∈ range ((p - 1) / 2), (C ((i + 1) * (p - (i + 1))) + X : ℕ[X])
    p ∣ P.coeff 2

/-- The first coefficient, an integer numerator of the sum of the
reciprocals of the paired factors, does not vanish modulo p³. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p % 4 = 3 →
    let P := ∏ i ∈ range ((p - 1) / 2), (C ((i + 1) * (p - (i + 1))) + X : ℕ[X])
    ¬ p ^ 3 ∣ P.coeff 1

theorem pair_range (p q : ℕ) (h : p = q + q + 1) (f : ℕ → ℕ) :
    (∏ i ∈ range (p - 1), f (i + 1)) =
      ∏ i ∈ range q, (f (i + 1) * f (p - (i + 1))) := by
  rw [show p - 1 = q + q by omega, prod_range_add, prod_mul_distrib]
  congr 1
  rw [← prod_range_reflect (fun i => f (q + i + 1)) q]
  apply prod_congr rfl
  intro i hi
  have := mem_range.mp hi
  exact congrArg f (by omega)

/-- Shifting all the unpaired factors by c shifts every pair by c(p+c). -/
private theorem eval_pairs (p c : ℕ) (hp : p = (p - 1) / 2 + (p - 1) / 2 + 1) :
    (∏ i ∈ range ((p - 1) / 2), (C ((i + 1) * (p - (i + 1))) + X : ℕ[X])).eval (c * (p + c)) = (c + 1).ascFactorial (p - 1) := by
  rw [eval_prod, Nat.ascFactorial_eq_prod_range]
  simp only [eval_add, eval_C, eval_X]
  have shift : (fun i : ℕ => c + 1 + i) = fun i => c + (i + 1) := by
    funext i
    omega
  rw [shift, pair_range p _ hp (fun k => c + k)]
  apply prod_congr rfl
  intro i hi
  have := mem_range.mp hi
  have split : i + 1 + (p - (i + 1)) = p := by omega
  have scaled := congrArg (fun j : ℕ => c * j) split
  nlinarith only [scaled]

private theorem binomial_eval (p : ℕ) (hp : p % 4 = 3) :
    let P := ∏ i ∈ range ((p - 1) / 2), (C ((i + 1) * (p - (i + 1))) + X : ℕ[X])
    P.eval (2 * p ^ 2) = P.coeff 0 * (2 * p - 1).choose (p - 1) := by
  dsimp only
  have oddForm : p = (p - 1) / 2 + (p - 1) / 2 + 1 := by omega
  have denom := eval_pairs p 0 oddForm
  simp only [zero_mul, zero_add, Nat.one_ascFactorial, ← coeff_zero_eq_eval_zero] at denom
  have numer := eval_pairs p p oddForm
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at numer
  rw [denom, ← show p * (p + p) = 2 * p ^ 2 by ring,
    ← show p + (p - 1) = 2 * p - 1 by omega]
  exact numer

private theorem eval_head (P : ℕ[X]) (x : ℕ) :
    P.eval x = P.coeff 0 + x * P.divX.eval x := by
  have h := congrArg (fun Q : ℕ[X] => Q.eval x) (X_mul_divX_add P)
  simpa only [eval_add, eval_mul, eval_X, eval_C, add_comm] using h.symm

private theorem eval_three (P : ℕ[X]) (x : ℕ) :
    P.eval x = P.coeff 0 + x * P.coeff 1 + x ^ 2 * P.coeff 2 +
      x ^ 3 * P.divX.divX.divX.eval x := by
  conv_lhs => rw [eval_head P x, eval_head P.divX x, eval_head P.divX.divX x]
  simp only [coeff_divX]
  ring

theorem main : H1 → H2 → OMA.R_oeis_a263429_R1.H2 := by
  intro quadratic linear p hp hlarge hres hbin
  let P := ∏ i ∈ range ((p - 1) / 2), (C ((i + 1) * (p - (i + 1))) + X : ℕ[X])
  obtain ⟨k, hk⟩ := quadratic p hp hlarge hres
  change P.coeff 2 = p * k at hk
  have expansion : P.eval (2 * p ^ 2) = P.coeff 0 + p ^ 2 * (2 * P.coeff 1) +
      (4 * k + 8 * p * P.divX.divX.divX.eval (2 * p ^ 2)) * p ^ 5 := by
    rw [eval_three P, hk]
    ring
  have hval : P.eval (2 * p ^ 2) ≡ P.coeff 0 [MOD p ^ 5] := by
    have identity : P.eval (2 * p ^ 2) = P.coeff 0 * (2 * p - 1).choose (p - 1) :=
      binomial_eval p hres
    rw [identity]
    simpa only [mul_one] using hbin.mul_left (P.coeff 0)
  rw [expansion, Nat.add_mul_modulus_modEq_iff] at hval
  have hz : p ^ 2 * (2 * P.coeff 1) ≡ 0 [MOD p ^ 5] :=
    Nat.ModEq.add_left_cancel' (P.coeff 0) (by simpa only [add_zero] using hval)
  have hd := Nat.modEq_zero_iff_dvd.mp hz
  rw [show p ^ 5 = p ^ 2 * p ^ 3 by ring] at hd
  have hlin := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) hd
  have hc : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  exact linear p hp hlarge hres ((hc.pow_left 3).dvd_of_dvd_mul_left hlin)

end OMA.R_oeis_a263429_R1_H2_R1
