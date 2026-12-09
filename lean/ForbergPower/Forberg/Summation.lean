import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! A signed trapezoidal estimate for strictly concave increasing functions.
The upper estimate telescopes consecutive secant slopes. -/

open Set MeasureTheory

namespace Forberg

private theorem integral_affine_cell (k c d : ℝ) :
    (∫ x in k..(k+1), c + (x-k)*d) = c+d/2 := by
  let F : ℝ → ℝ := fun x => c*x + ((x-k)^2)*(d/2)
  have hd (x : ℝ) : HasDerivAt F (c+(x-k)*d) x := by
    dsimp [F]
    convert ((hasDerivAt_id x).const_mul c).add
      ((((hasDerivAt_id x).sub_const k).pow 2).mul_const (d/2)) using 1
    dsimp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x : ℝ => c + (x-k)*d)).intervalIntegrable _ _)]
  dsimp [F]
  ring

private theorem trapezoid_cell (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0))
    (hc : StrictConcaveOn ℝ (Ici 0) f) (k : ℝ) (hk : 1 ≤ k) :
    let E := (∫ x in k..(k+1), f x) - (f k+f (k+1))/2
    0 < E ∧ E ≤ ((f k - f (k-1)) - (f (k+1)-f k))/2 := by
  dsimp only
  have hkk : k < k+1 := by linarith
  have hk0 : k ∈ Ici (0:ℝ) := by exact le_trans zero_le_one hk
  have hk1 : k+1 ∈ Ici (0:ℝ) := by exact le_trans hk0 hkk.le
  have hfc : ContinuousOn f (Icc k (k+1)) := hf.mono fun _ hx => hk0.trans hx.1
  let L : ℝ → ℝ := fun x => f k + (x-k)*(f (k+1)-f k)
  have hL (x : ℝ) (hx : x ∈ Ioo k (k+1)) : L x < f x := by
    have H := hc.2 hk0 hk1 (ne_of_lt hkk) (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)
      (by ring : (k+1-x)+(x-k)=1)
    simp only [smul_eq_mul] at H
    rw [show (k+1-x)*k+(x-k)*(k+1)=x by ring] at H
    dsimp [L]
    linarith only [H]
  have hlo : (∫ x in k..(k+1), L x) < ∫ x in k..(k+1), f x := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hkk
      (by dsimp [L]; fun_prop) hfc
    · intro x hx
      rcases hx.2.lt_or_eq with h | h
      · exact (hL x ⟨hx.1,h⟩).le
      · subst x; dsimp [L]; ring_nf; exact le_rfl
    · refine ⟨k+1/2, ⟨by linarith, by linarith⟩, hL _ ⟨by linarith, by linarith⟩⟩
  let U : ℝ → ℝ := fun x => f k + (x-k)*(f k-f (k-1))
  have hup : (∫ x in k..(k+1), f x) ≤ ∫ x in k..(k+1), U x := by
    apply intervalIntegral.integral_mono_on hkk.le (hfc.intervalIntegrable_of_Icc hkk.le)
      ((by dsimp [U]; fun_prop : Continuous U).intervalIntegrable _ _)
    intro x hx
    dsimp [U]
    rcases hx.1.lt_or_eq with h | h
    · have ha : k-1 ∈ Ici (0:ℝ) := by simpa using sub_nonneg.mpr hk
      have H := hc.concaveOn.slope_anti_adjacent ha (hk0.trans hx.1) (show k-1<k by linarith) h
      rw [show k-(k-1)=1 by ring, div_one] at H
      have := (div_le_iff₀ (sub_pos.mpr h)).mp H
      linarith only [this]
    · subst x; simp
  dsimp [L] at hlo
  dsimp [U] at hup
  rw [integral_affine_cell] at hlo hup
  constructor <;> linarith

/-- The integral over an interval with positive integer endpoints exceeds the
composite trapezoidal sum. The error is at most half the initial mean slope. -/
theorem trapezoid_strict (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0))
    (hc : StrictConcaveOn ℝ (Ici 0) f) (hm : MonotoneOn f (Ici 0)) {a b : ℕ}
    (ha : 0 < a) (hab : a < b) :
    0 < (∫ x in (a:ℝ)..(b:ℝ), f x) -
      ((∑ k ∈ Finset.Ioo a b, f (k:ℝ)) + (f a+f b)/2) ∧
    (∫ x in (a:ℝ)..(b:ℝ), f x) -
      ((∑ k ∈ Finset.Ioo a b, f (k:ℝ)) + (f a+f b)/2) ≤ (f a-f 0)/(2*(a:ℝ)) := by
  classical
  let E (c : ℕ) := (∫ x in (a:ℝ)..(c:ℝ), f x) -
    ((∑ k ∈ Finset.Ioo a c, f (k:ℝ)) + (f a+f c)/2)
  let d (c : ℕ) := f c - f ((c:ℝ)-1)
  have hall (c : ℕ) (hac : a+1 ≤ c) : 0 < E c ∧ E c ≤ (d a-d c)/2 := by
    induction c, hac using Nat.le_induction with
    | base =>
      have hset : Finset.Ioo a (a+1) = ∅ := by ext i; simp; omega
      have H := trapezoid_cell f hf hc (a:ℝ) (by exact_mod_cast ha)
      simpa [E,d,hset] using H
    | succ c hac ih =>
      have H := trapezoid_cell f hf hc (c:ℝ) (by exact_mod_cast (show 1 ≤ c by omega))
      have hset : Finset.Ioo a (c+1)=insert c (Finset.Ioo a c) := by
        ext i; simp; omega
      have hsum : (∑ k ∈ Finset.Ioo a (c+1), f (k:ℝ)) =
          f c + ∑ k ∈ Finset.Ioo a c, f (k:ℝ) := by
        rw [hset, Finset.sum_insert]; simp
      have hint {i j : ℕ} (hij : i ≤ j) : IntervalIntegrable f volume (i:ℝ) j :=
        (hf.mono (fun x (hx : x ∈ Icc (i:ℝ) j) => (Nat.cast_nonneg i).trans hx.1)
          ).intervalIntegrable_of_Icc (by exact_mod_cast hij)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint (show a ≤ c by omega)) (hint (Nat.le_succ c))
      dsimp [E,d] at ih ⊢
      rw [hsum, ←hsplit]
      simp only [Nat.cast_succ, add_sub_cancel_right] at *
      constructor <;> linarith [H.1, H.2, ih.1, ih.2]
  obtain ⟨hpos, hupper⟩ := hall b hab
  refine ⟨hpos, hupper.trans ?_⟩
  have hapos : 0 < (a:ℝ) := by exact_mod_cast ha
  have hone : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hda : d a * (a:ℝ) ≤ f a - f 0 := by
    dsimp [d]
    rcases hone.lt_or_eq with h | h
    · have hs := hc.concaveOn.slope_anti_adjacent (by simp : (0:ℝ) ∈ Ici 0)
        (show (a:ℝ) ∈ Ici 0 from hapos.le) (show 0 < (a:ℝ)-1 by linarith) (show (a:ℝ)-1<a by linarith)
      rw [show (a:ℝ)-((a:ℝ)-1)=1 by ring, div_one,sub_zero] at hs
      have := (le_div_iff₀ (show 0 < (a:ℝ)-1 by linarith)).mp hs
      linarith only [this]
    · rw [← h]; norm_num
  have hdb : 0 ≤ d b := by
    apply sub_nonneg.mpr
    apply hm (show 0 ≤ (b:ℝ)-1 by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ b by omega)))
      (show (b:ℝ) ∈ Ici 0 by change 0 ≤ (b:ℝ); positivity)
    linarith
  apply (le_div_iff₀ (by positivity : 0 < 2*(a:ℝ))).mpr
  nlinarith [mul_nonneg hdb hapos.le]

end Forberg
