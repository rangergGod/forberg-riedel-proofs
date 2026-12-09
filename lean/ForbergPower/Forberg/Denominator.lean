import Forberg.Polynomial

open Filter Topology Polynomial

namespace Forberg

/-- Any common denominator of the coefficients is a period modulo integers. -/
theorem polynomial_period_of_common_denominator (P : Polynomial ℚ) (D : ℕ)
    (hd : ∀ j, (P.coeff j).den ∣ D) (r m : ℕ) :
    ∃ z : ℤ, P.eval ((D*m+r : ℕ) : ℚ) = P.eval (r : ℚ) + (z : ℚ) := by
  let x : ℤ := (D*m+r : ℕ)
  have hD : (D : ℤ) ∣ x-r := ⟨m, by simp [x]⟩
  have hterm (k : ℕ) : ∃ z : ℤ,
      P.coeff k * ((D*m+r : ℕ) : ℚ)^k = P.coeff k * (r : ℚ)^k + (z : ℚ) := by
    let a := P.coeff k
    have hd' : (a.den : ℤ) ∣ (D : ℤ) := by exact_mod_cast hd k
    obtain ⟨z,hz⟩ := (hd'.trans hD).trans (sub_dvd_pow_sub_pow x (r : ℤ) k)
    have hq : ((D*m+r : ℕ) : ℚ)^k - (r : ℚ)^k = (a.den : ℚ)*(z : ℚ) := by
      have h := congrArg (fun v : ℤ => (v : ℚ)) hz
      simpa [x] using h
    refine ⟨a.num*z, ?_⟩
    change a * _ = a * _ + _
    simp only [Int.cast_mul]
    linear_combination a * hq + (z : ℚ) * (Rat.mul_den_eq_num a)
  choose z hz using hterm
  refine ⟨∑ k ∈ P.support, z k, ?_⟩
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, Int.cast_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => hz k)

/-- The ordinary fractional-part limits exist on each progression of any prescribed
positive common denominator of the rational polynomial's coefficients. -/
theorem limits_of_common_denominator (P : Polynomial ℚ) (x : ℕ → ℝ)
    (ht : Tendsto (fun n => x n - ((P.eval (n : ℚ) : ℚ) : ℝ)) atTop (𝓝 0))
    (hs : (∀ᶠ n in atTop, x n - ((P.eval (n : ℚ) : ℚ) : ℝ) < 0) ∨
          (∀ᶠ n in atTop, 0 ≤ x n - ((P.eval (n : ℚ) : ℚ) : ℝ)))
    {D : ℕ} (hD : 0 < D) (hd : ∀ j, (P.coeff j).den ∣ D) :
    ∀ r : ℕ, ∃ L : ℚ, 0 ≤ L ∧ L ≤ 1 ∧
      Tendsto (fun m => Int.fract (x (D*m+r))) atTop (𝓝 (L : ℝ)) :=
  limits_of_period_and_signed_error P x ht hs hD (polynomial_period_of_common_denominator P D hd)

end Forberg
