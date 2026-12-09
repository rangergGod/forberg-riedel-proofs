import Forberg.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! The fourth-order, one-cell Euler–Maclaurin remainder, obtained by the
Cauchy mean value theorem applied to an explicit quartic kernel. -/

open Set
namespace Forberg
noncomputable section

private def w0 (t:ℝ) := t^2*(1-t)^2/24
private def w1 (t:ℝ) := (4*t^3-6*t^2+2*t)/24
private def w2 (t:ℝ) := (12*t^2-12*t+2)/24
private def w3 (t:ℝ) := t-1/2

private theorem dw0 (t:ℝ) : HasDerivAt w0 (w1 t) t := by
  unfold w0 w1
  convert (((hasDerivAt_id t).pow 2).mul (((hasDerivAt_id t).const_sub 1).pow 2)).div_const 24 using 1
  dsimp; ring

private theorem dw1 (t:ℝ) : HasDerivAt w1 (w2 t) t := by
  unfold w1 w2
  convert (((((hasDerivAt_id t).pow 3).const_mul 4).sub
    (((hasDerivAt_id t).pow 2).const_mul 6)).add ((hasDerivAt_id t).const_mul 2)).div_const 24 using 1
  dsimp; ring

private theorem dw2 (t:ℝ) : HasDerivAt w2 (w3 t) t := by
  unfold w2 w3
  convert (((((hasDerivAt_id t).pow 2).const_mul 12).sub
    ((hasDerivAt_id t).const_mul 12)).add_const 2).div_const 24 using 1
  dsimp; ring

private theorem dw3 (t:ℝ) : HasDerivAt w3 1 t := (hasDerivAt_id t).sub_const _

/-- In each integer cell the error of the first corrected trapezoidal rule
is a strictly positive weight times the change in the third derivative.
The constant 1 here is deliberately loose. -/
theorem quartic_cell (k : ℝ) (F f g h i z : ℝ → ℝ)
    (dF : ∀ x ∈ Icc k (k+1), HasDerivAt F (f x) x)
    (df : ∀ x ∈ Icc k (k+1), HasDerivAt f (g x) x)
    (dg : ∀ x ∈ Icc k (k+1), HasDerivAt g (h x) x)
    (dh : ∀ x ∈ Icc k (k+1), HasDerivAt h (i x) x)
    (di : ∀ x ∈ Icc k (k+1), HasDerivAt i (z x) x)
    (hz : ∀ x ∈ Ioo k (k+1), z x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      (F (k+1)-F k) - (f k + f (k+1))/2 + (g (k+1)-g k)/12 =
        t * (i (k+1)-i k) := by
  let H (x:ℝ) := F x - w3 (x-k)*f x + w2 (x-k)*g x - w1 (x-k)*h x + w0 (x-k)*i x
  have dH (x:ℝ) (hx : x ∈ Icc k (k+1)) : HasDerivAt H (w0 (x-k)*z x) x := by
    have shift := (hasDerivAt_id x).sub_const k
    have a3 := ((dw3 (x-k)).comp x shift).mul (df x hx)
    have a2 := ((dw2 (x-k)).comp x shift).mul (dg x hx)
    have a1 := ((dw1 (x-k)).comp x shift).mul (dh x hx)
    have a0 := ((dw0 (x-k)).comp x shift).mul (di x hx)
    convert (((((dF x hx).sub a3).add a2).sub a1).add a0) using 1
    dsimp; ring
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope H _ (show k<k+1 by linarith)
    (fun x hx => (dH x hx).continuousAt.continuousWithinAt)
    (fun x hx => dH x ⟨hx.1.le,hx.2.le⟩) i z
    (fun x hx => (di x hx).continuousAt.continuousWithinAt)
    (fun x hx => di x ⟨hx.1.le,hx.2.le⟩)
  have hpos : 0 < c-k := by linarith [hc.1]
  have hlt : c-k < 1 := by linarith [hc.2]
  have hpos' : 0 < 1-(c-k) := by linarith
  refine ⟨w0 (c-k), by unfold w0; positivity, ?_, ?_⟩
  · unfold w0
    have h1 : (c-k)^2 ≤ 1 := by nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hlt.le)]
    have h2 : (1-(c-k))^2 ≤ 1 := by nlinarith [mul_nonneg hpos.le hpos'.le]
    nlinarith [mul_le_mul h1 h2 (sq_nonneg _) zero_le_one]
  · have he' : H (k+1)-H k = w0 (c-k)*(i (k+1)-i k) := by
      apply mul_right_cancel₀ (hz _ hc)
      linear_combination -he
    dsimp [H,w0,w1,w2,w3] at he' ⊢
    linear_combination he'

end
end Forberg
