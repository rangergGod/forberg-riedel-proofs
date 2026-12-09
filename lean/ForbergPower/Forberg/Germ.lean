import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial

/-! A real analytic germ either vanishes identically near zero, or has a
fixed strict sign on approach from the right. This handles ordinary
fractional parts at an integer boundary. -/

open Filter Set
open scoped Topology

namespace Forberg

theorem analytic_eventually_sign {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    (∀ᶠ x in 𝓝 (0:ℝ), f x = 0) ∨
    (∀ᶠ x in 𝓝[>] (0:ℝ), 0 < f x) ∨
    (∀ᶠ x in 𝓝[>] (0:ℝ), f x < 0) := by
  by_cases hzero : ∀ᶠ x in 𝓝 (0:ℝ), f x = 0
  · exact Or.inl hzero
  right
  obtain ⟨n,g,hg,hg0,he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hzero
  have hrep : ∀ᶠ x in 𝓝[>] (0:ℝ), f x = x^n * g x := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with x hx
    simpa using hx
  have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  rcases lt_or_gt_of_ne hg0 with h | h
  · right
    have hg' := (hg.continuousAt.eventually_lt continuousAt_const h).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [hrep,hpos,hg'] with x hx hxpos hxg
    rw [hx]
    exact mul_neg_of_pos_of_neg (pow_pos hxpos n) hxg
  · left
    have hg' := (continuousAt_const.eventually_lt hg.continuousAt h).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [hrep,hpos,hg'] with x hx hxpos hxg
    rw [hx]
    exact mul_pos (pow_pos hxpos n) hxg

theorem analytic_eventually_sign_along {ι : Type*} {l : Filter ι} {f : ℝ → ℝ}
    {v : ι → ℝ} (hf : AnalyticAt ℝ f 0) (hv : Tendsto v l (𝓝[>] (0 : ℝ))) :
    (∀ᶠ k in l, f (v k) = 0) ∨ (∀ᶠ k in l, 0 < f (v k)) ∨
      (∀ᶠ k in l, f (v k) < 0) := by
  rcases analytic_eventually_sign hf with h | h | h
  · exact Or.inl ((hv.mono_right nhdsWithin_le_nhds).eventually h)
  · exact Or.inr (Or.inl (hv.eventually h))
  · exact Or.inr (Or.inr (hv.eventually h))

theorem polynomial_strict_or_zero (R : Polynomial ℚ) (t : ℕ → ℝ)
    (ht0 : Tendsto t atTop (𝓝 0)) (htpos : ∀ᶠ k in atTop, 0 < t k) :
    (∀ᶠ k in atTop, R.eval₂ (Rat.castHom ℝ) (t k) = 0) ∨
    (∀ᶠ k in atTop, R.eval₂ (Rat.castHom ℝ) (t k) < 0) ∨
    (∀ᶠ k in atTop, 0 < R.eval₂ (Rat.castHom ℝ) (t k)) := by
  have ha : AnalyticAt ℝ (fun x : ℝ => Polynomial.aeval x R) 0 :=
    (analyticAt_id (𝕜 := ℝ)).aeval_polynomial R
  have hh := analytic_eventually_sign_along ha (tendsto_nhdsWithin_iff.mpr ⟨ht0,htpos⟩)
  rcases hh with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem polynomial_eventual_sign (R : Polynomial ℚ) (t : ℕ → ℝ)
    (ht0 : Tendsto t atTop (𝓝 0)) (htpos : ∀ᶠ k in atTop, 0 < t k) :
    (∀ᶠ k in atTop, R.eval₂ (Rat.castHom ℝ) (t k) < 0) ∨
    (∀ᶠ k in atTop, 0 ≤ R.eval₂ (Rat.castHom ℝ) (t k)) := by
  rcases polynomial_strict_or_zero R t ht0 htpos with h | h | h
  · exact Or.inr (h.mono fun _ he => le_of_eq he.symm)
  · exact Or.inl h
  · exact Or.inr (h.mono fun _ he => he.le)

end Forberg
