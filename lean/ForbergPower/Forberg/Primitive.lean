import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

open Finset Polynomial

namespace Forberg

/-- The increment of a monomial after moving the argument from one to one plus X. -/
noncomputable def powerIncrement (d : ℕ) : Polynomial ℚ := (1+X)^d-1

private noncomputable def linearPart (d : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range d, (1+X)^j

private theorem powerIncrement_factor (d : ℕ) :
    powerIncrement d = X * linearPart d := by
  simpa [powerIncrement, linearPart] using (mul_geom_sum (1+(X:Polynomial ℚ)) d).symm

private theorem linearPart_zero (d : ℕ) : (linearPart d).eval 0 = (d:ℚ) := by
  simp [linearPart, eval_finset_sum]

/-- Eliminate the first N Taylor coefficients over the rationals, in a triangular
family whose jth basis polynomial is X^j b_j with b_j(0) nonzero. -/
private theorem eliminate (B : ℕ → Polynomial ℚ) (Q : Polynomial ℚ) (N : ℕ)
    (hB : ∀ j < N, (B j).eval 0 ≠ 0) :
    ∃ (A : ℕ → ℚ) (R : Polynomial ℚ),
      (∑ j ∈ range N, C (A j) * X^j * B j) - Q = X^N * R := by
  induction N with
  | zero => exact ⟨fun _ => 0, -Q, by simp⟩
  | succ k ih =>
    obtain ⟨a,R,hR⟩ := ih (fun j hj => hB j (by omega))
    let c := -R.eval 0 / (B k).eval 0
    let a' := fun j : ℕ => if j = k then c else a j
    have hR0 : (R + C c * B k).eval 0 = 0 := by
      simp [c, hB k (by omega)]
    have hd : (X : Polynomial ℚ) ∣ (R + C c * B k) :=
      X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero]; exact hR0)
    obtain ⟨R',hR'⟩ := hd
    have hsame : (∑ j ∈ range k, C (a' j) * X^j * B j) =
        (∑ j ∈ range k, C (a j) * X^j * B j) := by
      apply sum_congr rfl
      intro j hj
      simp only [a', if_neg (Nat.ne_of_lt (mem_range.mp hj))]
    refine ⟨a',R',?_⟩
    rw [sum_range_succ, hsame]
    simp only [a', if_pos rfl]
    calc
      _ = ((∑ j ∈ range k, C (a j) * X^j * B j)-Q) + X^k * (C c * B k) := by ring
      _ = X^k * (R + C c * B k) := by rw [hR]; ring
      _ = X^(k+1) * R' := by rw [hR']; ring

/-- A polynomial cancellation identity for the forward difference of an approximate
primitive. It uses only polynomials over the rationals. -/
theorem primitive_identity (p q : ℕ) (hq : 0 < q) (hnot : ¬ q ∣ p) :
    ∃ (A : ℕ → ℚ) (R : Polynomial ℚ),
      (∑ j ∈ range (p/q+2), C (A j) * (powerIncrement q)^j *
          powerIncrement (p+q-j*q)) - powerIncrement q = X^(p/q+3)*R := by
  let B := fun j : ℕ => (linearPart q)^j * linearPart (p+q-j*q)
  have hB : ∀ j < p/q+2, (B j).eval 0 ≠ 0 := by
    intro j hj
    have hmod : 0 < p%q := Nat.pos_of_ne_zero (by
      intro hz
      exact hnot (Nat.dvd_of_mod_eq_zero hz))
    have hj' : j ≤ p/q+1 := by omega
    have hmul := Nat.mul_le_mul_right q hj'
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hdecomp := Nat.mod_add_div p q
    rw [Nat.mul_comm q (p/q)] at hdecomp
    have hdeg : 0 < p+q-j*q := by omega
    simp only [B, eval_mul, eval_pow, linearPart_zero]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hq.ne')) (by exact_mod_cast hdeg.ne')
  obtain ⟨A,R,hR⟩ := eliminate B (linearPart q) (p/q+2) hB
  refine ⟨A,R,?_⟩
  calc
    _ = X * ((∑ j ∈ range (p/q+2), C (A j)*X^j*B j) - linearPart q) := by
      rw [mul_sub, Finset.mul_sum, powerIncrement_factor q]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [powerIncrement_factor (p+q-j*q), mul_pow]
      dsimp [B]
      ring
    _ = X^(p/q+3)*R := by rw [hR]; ring

end Forberg
