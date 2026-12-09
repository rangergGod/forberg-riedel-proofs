import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

open Filter Topology

namespace Forberg

/-- Inside the unit interval the ordinary fractional part has the expected limit. -/
theorem fract_tendsto_of_interior {x t : ℕ → ℝ} {z : ℕ → ℤ} {u : ℝ}
    (hu : 0 < u) (hu' : u < 1) (ht : Tendsto t atTop (𝓝 0))
    (hx : ∀ᶠ n in atTop, x n = (z n : ℝ) + u + t n) :
    Tendsto (fun n => Int.fract (x n)) atTop (𝓝 u) := by
  have h : Tendsto (fun n => u + t n) atTop (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u) (f := atTop)).add ht
  apply h.congr'
  filter_upwards [hx, h.eventually_const_lt hu, h.eventually_lt_const hu'] with n hn hl hr
  rw [hn, add_assoc, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨hl.le, hr⟩]

/-- A vanishing nonnegative perturbation has ordinary fractional-part limit zero. -/
theorem fract_tendsto_zero_of_nonneg {x t : ℕ → ℝ} {z : ℕ → ℤ}
    (ht : Tendsto t atTop (𝓝 0)) (hs : ∀ᶠ n in atTop, 0 ≤ t n)
    (hx : ∀ᶠ n in atTop, x n = (z n : ℝ) + t n) :
    Tendsto (fun n => Int.fract (x n)) atTop (𝓝 0) := by
  apply ht.congr'
  filter_upwards [hx, hs, ht.eventually_lt_const zero_lt_one] with n hn hl hr
  rw [hn, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨hl, hr⟩]

/-- A strictly negative perturbation tending to zero has ordinary fractional-part limit one. -/
theorem fract_tendsto_one_of_neg {x t : ℕ → ℝ} {z : ℕ → ℤ}
    (ht : Tendsto t atTop (𝓝 0)) (hs : ∀ᶠ n in atTop, t n < 0)
    (hx : ∀ᶠ n in atTop, x n = (z n : ℝ) + t n) :
    Tendsto (fun n => Int.fract (x n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n => t n + 1) atTop (𝓝 1) := by
    simpa using ht.add (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  apply h.congr'
  filter_upwards [hx, hs, ht.eventually_const_lt (neg_one_lt_zero (R := ℝ))]
    with n hn hneg hlo
  rw [hn, Int.fract_intCast_add, ← Int.fract_add_one]
  exact (Int.fract_eq_self.2 ⟨by linarith, by linarith⟩).symm

end Forberg
