import Forberg.Fraction
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

open Filter Topology Polynomial

namespace Forberg

/-- A rational polynomial changes by an integer along residue classes of a positive period. -/
theorem exists_polynomial_period (P : Polynomial ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ r m : ℕ, ∃ z : ℤ,
      P.eval ((D*m+r : ℕ) : ℚ) = P.eval (r : ℚ) + (z : ℚ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨D, hD, hd⟩ := hP
    obtain ⟨E, hE, he⟩ := hQ
    refine ⟨D*E, Nat.mul_pos hD hE, fun r m => ?_⟩
    obtain ⟨z, hz⟩ := hd r (E*m)
    obtain ⟨w, hw⟩ := he r (D*m)
    rw [← Nat.mul_assoc] at hz
    rw [← Nat.mul_assoc, Nat.mul_comm E D] at hw
    exact ⟨z+w, by simp only [Polynomial.eval_add, hz, hw, Int.cast_add]; ring⟩
  | monomial k a =>
    refine ⟨a.den, a.pos, fun r m => ?_⟩
    let x : ℤ := (a.den*m+r : ℕ)
    have hdiv : (a.den : ℤ) ∣ x - r := ⟨m, by simp [x]⟩
    obtain ⟨z, hz⟩ := hdiv.trans (sub_dvd_pow_sub_pow x (r : ℤ) k)
    have hq : ((a.den*m+r : ℕ) : ℚ)^k - (r : ℚ)^k = (a.den : ℚ) * (z : ℚ) := by
      have hm := congrArg (fun v : ℤ => (v : ℚ)) hz
      simpa [x] using hm
    refine ⟨a.num*z, ?_⟩
    simp only [Polynomial.eval_monomial, Int.cast_mul]
    linear_combination a * hq + (z : ℚ) * (Rat.mul_den_eq_num a)

/-- Positive arithmetic progressions go to infinity. -/
theorem progression_tendsto {D : ℕ} (hD : 0 < D) (r : ℕ) :
    Tendsto (fun m : ℕ => D*m+r) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨b, fun n hn => ?_⟩
  exact le_trans hn (le_trans (Nat.le_mul_of_pos_left n hD) (Nat.le_add_right ..))

/-- Ordinary limits exist on residue classes for a rational polynomial perturbed by a
vanishing real sequence of fixed eventual sign. -/
theorem limits_of_period_and_signed_error (P : Polynomial ℚ) (x : ℕ → ℝ)
    (ht : Tendsto (fun n => x n - ((P.eval (n : ℚ) : ℚ) : ℝ)) atTop (𝓝 0))
    (hs : (∀ᶠ n in atTop, x n - ((P.eval (n : ℚ) : ℚ) : ℝ) < 0) ∨
          (∀ᶠ n in atTop, 0 ≤ x n - ((P.eval (n : ℚ) : ℚ) : ℝ)))
    {D : ℕ} (hD : 0 < D) (hper : ∀ r m : ℕ, ∃ z : ℤ,
      P.eval ((D*m+r : ℕ) : ℚ) = P.eval (r : ℚ) + (z : ℚ)) :
    ∀ r : ℕ, ∃ L : ℚ, 0 ≤ L ∧ L ≤ 1 ∧
      Tendsto (fun m => Int.fract (x (D*m+r))) atTop (𝓝 (L : ℝ)) := by
  intro r
  choose z hz using hper r
  let u : ℚ := Int.fract (P.eval (r : ℚ))
  let w : ℕ → ℤ := fun m => z m + ⌊P.eval (r : ℚ)⌋
  let t : ℕ → ℝ := fun m => x (D*m+r) - ((P.eval ((D*m+r : ℕ) : ℚ) : ℚ) : ℝ)
  have he : Tendsto t atTop (𝓝 0) := ht.comp (progression_tendsto hD r)
  have hx (m : ℕ) : x (D*m+r) = (w m : ℝ) + (u : ℝ) + t m := by
    have hq : (w m : ℚ) + u = P.eval ((D*m+r : ℕ) : ℚ) := by
      simp only [w, Int.cast_add, u, add_assoc, Int.floor_add_fract, hz]
      ring
    have hr : (w m : ℝ) + (u : ℝ) = ((P.eval ((D*m+r : ℕ) : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hq
    rw [hr]; dsimp [t]; ring
  have hu : 0 ≤ u := Int.fract_nonneg _
  have hu' : u < 1 := Int.fract_lt_one _
  rcases eq_or_lt_of_le hu with hzero | hpos
  · have hx0 : ∀ᶠ m in atTop, x (D*m+r) = (w m : ℝ) + t m :=
      Eventually.of_forall fun m => by simpa [← hzero] using hx m
    rcases hs with hs | hs
    · refine ⟨1, by norm_num, by norm_num, ?_⟩
      simpa using fract_tendsto_one_of_neg he ((progression_tendsto hD r).eventually hs) hx0
    · refine ⟨0, by norm_num, by norm_num, ?_⟩
      simpa using fract_tendsto_zero_of_nonneg he ((progression_tendsto hD r).eventually hs) hx0
  · refine ⟨u, hu, hu'.le, fract_tendsto_of_interior (by exact_mod_cast hpos)
      (by exact_mod_cast hu') he (Eventually.of_forall hx)⟩

/-- Existence of at least one period for all the ordinary residue-class limits. -/
theorem periodic_limits_of_signed_error (P : Polynomial ℚ) (x : ℕ → ℝ)
    (ht : Tendsto (fun n => x n - ((P.eval (n : ℚ) : ℚ) : ℝ)) atTop (𝓝 0))
    (hs : (∀ᶠ n in atTop, x n - ((P.eval (n : ℚ) : ℚ) : ℝ) < 0) ∨
          (∀ᶠ n in atTop, 0 ≤ x n - ((P.eval (n : ℚ) : ℚ) : ℝ))) :
    ∃ D : ℕ, 0 < D ∧ ∀ r : ℕ, ∃ L : ℚ, 0 ≤ L ∧ L ≤ 1 ∧
      Tendsto (fun m => Int.fract (x (D*m+r))) atTop (𝓝 (L : ℝ)) := by
  obtain ⟨D,hD,hper⟩ := exists_polynomial_period P
  exact ⟨D,hD,limits_of_period_and_signed_error P x ht hs hD hper⟩

end Forberg
