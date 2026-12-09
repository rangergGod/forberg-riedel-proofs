import Forberg.Basic
import Forberg.Radical
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic

open Finset Polynomial
namespace Forberg

private noncomputable def faulhaber (d : ℕ) : Polynomial ℚ :=
  C (1/((d:ℚ)+1)) * (Polynomial.bernoulli (d+1) - C (_root_.bernoulli (d+1)))

private theorem faulhaber_eval (n d : ℕ) :
    (faulhaber d).eval (n:ℚ) = ∑ k ∈ range n, (k:ℚ)^d := by
  have H := Polynomial.sum_range_pow_eq_bernoulli_sub n d
  simp only [faulhaber, eval_mul, eval_C, eval_sub]
  rw [← H]
  field_simp

/-- For an integral exponent the open block is exactly a rational polynomial, at every index. -/
theorem integer_power_polynomial (p q : ℕ) (hq : 0 < q) (hdiv : q ∣ p) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, blockSum p q n = (↑(P.eval (n:ℚ)) : ℝ) := by
  obtain ⟨d,rfl⟩ := hdiv
  let P := (faulhaber d).comp ((X+1)^q) - (faulhaber d).comp (X^q) - (X^q)^d
  refine ⟨P,fun n => ?_⟩
  have hab : n^q < (n+1)^q := Nat.pow_lt_pow_left (Nat.lt_succ_self n) hq.ne'
  have ho := Finset.add_sum_Ioo_eq_sum_Ico (f := fun k : ℕ => (k:ℚ)^d) hab
  rw [Finset.sum_Ico_eq_sub _ hab.le, ← faulhaber_eval, ← faulhaber_eval] at ho
  have he : P.eval (n:ℚ) = ∑ k ∈ Finset.Ioo (n^q) ((n+1)^q), (k:ℚ)^d := by
    dsimp [P]
    simp only [eval_sub, eval_comp, eval_pow, eval_add, eval_X, eval_one]
    push_cast at ho
    linarith
  have hα : (((q*d:ℕ):ℝ)/(q:ℝ)) = (d:ℝ) := by
    push_cast
    field_simp
  unfold blockSum
  rw [he,hα]
  simp [Real.rpow_natCast]

private noncomputable def primitivePoly (p q : ℕ) (A : ℕ → ℚ) : Polynomial ℚ :=
  ∑ j ∈ range (p/q+2), C (A j) * X^(p+q-j*q)

private theorem primitivePoly_endpoint (p q n : ℕ) (hq : 0 < q) (A : ℕ → ℚ) :
    (((primitivePoly p q A).eval (n:ℚ) : ℚ):ℝ) = anti p q A (n^q) := by
  simp [primitivePoly, anti, eval_finset_sum, rad_endpoint q n hq]

/-- Telescoping the local residual on the Ico block yields a rational polynomial,
with the left endpoint subtracted for the original, open sum. -/
theorem endpoint_polynomial (p q : ℕ) (hq : 0 < q) (A : ℕ → ℚ) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, 0 < n →
      blockSum p q n - ((P.eval (n:ℚ):ℚ):ℝ) =
      ∑ k ∈ Ico (n^q) ((n+1)^q),
        (rad q k ^ p - (anti p q A (k+1)-anti p q A k)) := by
  let Q := primitivePoly p q A
  let P := Q.comp (X+1) - Q - X^p
  refine ⟨P,fun n _ => ?_⟩
  have h : n^q < (n+1)^q := Nat.pow_lt_pow_left (Nat.lt_succ_self n) hq.ne'
  have h₁ := primitivePoly_endpoint p q (n+1) hq A
  have h₀ := primitivePoly_endpoint p q n hq A
  push_cast at h₁
  have he : ((P.eval (n:ℚ):ℚ):ℝ) =
      anti p q A ((n+1)^q) - anti p q A (n^q) - (n:ℝ)^p := by
    simp only [P, Q, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_pow]
    push_cast
    rw [h₁,h₀]
  have hs : (∑ k ∈ Ico (n^q) ((n+1)^q), rad q k ^ p) =
      (n:ℝ)^p + blockSum p q n := by
    rw [← Finset.add_sum_Ioo_eq_sum_Ico (f := fun k => rad q k ^ p) h,
      rad_endpoint q n hq]
    simp [rad_weight, blockSum]
  rw [he, Finset.sum_sub_distrib, sum_differences _ h.le, hs]
  ring

end Forberg
