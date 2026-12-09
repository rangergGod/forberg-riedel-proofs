import Forberg.Basic
import Forberg.Summation
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

open Filter Finset Set
open scoped Topology

namespace Forberg
open Polynomial

/-- Rational polynomial from the integral and endpoint terms for proper powers. -/
noncomputable def properPoly (p q : ℕ) : Polynomial ℚ :=
  C ((q:ℚ)/(p+q)) * ((X+1)^(p+q)-X^(p+q)) -
     C (1/2) * ((X+1)^p+X^p)

theorem properPoly_eval (p q n : ℕ) :
    (((properPoly p q).eval (n:ℚ) : ℚ) : ℝ) =
      (q:ℝ)/((p:ℝ)+q) * (((n:ℝ)+1)^(p+q)-(n:ℝ)^(p+q)) -
      (((n:ℝ)+1)^p+(n:ℝ)^p)/2 := by
  simp [properPoly]
  ring

theorem pow_endpoint (x m q : ℕ) (hq : 0 < q) :
    (((x^q:ℕ):ℝ)) ^ ((m:ℝ)/q) = (x:ℝ)^m := by
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)]
  have he : (q:ℝ) * ((m:ℝ)/q) = m := by field_simp
  rw [he, Real.rpow_natCast]

theorem primitive_block (p q n : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∫ x in (↑(n^q):ℝ)..(↑((n+1)^q):ℝ), x ^ ((p:ℝ)/q)) =
      (q:ℝ)/((p:ℝ)+q) * (((n:ℝ)+1)^(p+q)-(n:ℝ)^(p+q)) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hrewrite : (p:ℝ)/(q:ℝ)+1 = ((p+q:ℕ):ℝ)/q := by push_cast; field_simp
  have ha : -1 < (p:ℝ)/q := by linarith [div_pos hp' hq']
  rw [integral_rpow (Or.inl ha), hrewrite,
    pow_endpoint (n+1) (p+q) q hq, pow_endpoint n (p+q) q hq]
  push_cast
  field_simp

private theorem proper_bound_of_trap (p q n : ℕ) (hp : 0 < p) (hpq : p < q) (hn : 0 < n)
    (htrap : let f := fun x : ℝ => x ^ ((p:ℝ)/q)
             let a := n^q
             let b := (n+1)^q
             let err := (∫ x in (a:ℝ)..(b:ℝ), f x) -
               ((∑ k ∈ Finset.Ioo a b, f (k:ℝ)) + (f a + f b)/2)
             0 < err ∧ err ≤ (f a - f 0)/(2*(a:ℝ))) :
    0 < (((properPoly p q).eval (n:ℚ) : ℚ):ℝ) - blockSum p q n ∧
    (((properPoly p q).eval (n:ℚ) : ℚ):ℝ) - blockSum p q n ≤ 1/(n:ℝ) := by
  have hq : 0 < q := lt_trans hp hpq
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have halpha : 0 < (p:ℝ)/q := by positivity
  dsimp only at htrap
  rw [primitive_block p q n hp hq, pow_endpoint n p q hq,
    pow_endpoint (n+1) p q hq, Real.zero_rpow halpha.ne'] at htrap
  push_cast at htrap
  simp only [sub_zero] at htrap
  rw [properPoly_eval]
  change 0 < _ - (∑ k ∈ Finset.Ioo (n^q) ((n+1)^q), (k:ℝ)^((p:ℝ)/q)) ∧ _
  unfold blockSum
  have hdom : (n:ℝ)^p/(2*(n:ℝ)^q) ≤ 1/(n:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hn').2
    have hpow := pow_le_pow_right₀ hn₁ (show p+1 ≤ q by omega)
    rw [pow_succ] at hpow
    nlinarith [show 0 ≤ (n:ℝ)^q by positivity]
  constructor <;> linarith [htrap.1, htrap.2]

/-- Every positive proper rational exponent has a strictly negative block error. -/
theorem proper_bounds (p q n : ℕ) (hp : 0 < p) (hpq : p < q) (hn : 0 < n) :
    0 < (((properPoly p q).eval (n:ℚ) : ℚ):ℝ) - blockSum p q n ∧
    (((properPoly p q).eval (n:ℚ) : ℚ):ℝ) - blockSum p q n ≤ 1/(n:ℝ) := by
  have hq : 0 < q := lt_trans hp hpq
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have halpha : 0 < (p:ℝ)/q := by positivity
  have ha₁ : (p:ℝ)/q < 1 := (div_lt_one hq').mpr (by exact_mod_cast hpq)
  apply proper_bound_of_trap p q n hp hpq hn
  apply trapezoid_strict (fun x : ℝ => x ^ ((p:ℝ)/q))
    (Real.continuous_rpow_const halpha.le).continuousOn (Real.strictConcaveOn_rpow halpha ha₁)
  · intro x hx y _ hxy
    exact Real.rpow_le_rpow hx hxy halpha.le
  · exact pow_pos hn q
  · exact Nat.pow_lt_pow_left (Nat.lt_succ_self n) hq.ne'

theorem proper_neg (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    ∀ᶠ n : ℕ in atTop, blockSum p q n - (((properPoly p q).eval (n:ℚ) : ℚ):ℝ) < 0 := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  linarith [(proper_bounds p q n hp hpq hn).1]

theorem proper_error_zero (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    Tendsto (fun n : ℕ => blockSum p q n - (((properPoly p q).eval (n:ℚ) : ℚ):ℝ))
      atTop (𝓝 0) := by
  have hlo : Tendsto (fun n : ℕ => -(1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    linarith [(proper_bounds p q n hp hpq hn).2]
  · exact (proper_neg p q hp hpq).mono fun _ h => h.le

end Forberg
