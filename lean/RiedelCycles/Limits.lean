import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter Real
open scoped Topology
namespace RiedelCycles

noncomputable def scale (n : ℕ) : ℝ := Real.sqrt (2*(n:ℝ))

theorem scale_atTop : Tendsto scale atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (2:ℝ)*(n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => Real.sqrt (2*(n:ℝ))) atTop atTop
  simpa [sqrt_eq_rpow, Function.comp_def] using
    (tendsto_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).comp hn

/-- A logarithmic upper bound and the averaged occupancy inequality force both limits. -/
theorem squeeze_cycle_means (k m : ℕ → ℝ)
    (h : ∀ᶠ n in atTop,
      let s := scale n
      s-1/2 ≤ k n ∧ m n ≤ s ∧
      (s-m n)^2 ≤ 2*s*(k n-s+1/2) ∧
      k n * (log s - 2*log (log s)) ≤ s*log s + 7*s) :
    Tendsto (fun n => k n / scale n) atTop (𝓝 1) ∧
    Tendsto (fun n => m n / scale n) atTop (𝓝 1) := by
  let L (n : ℕ) := log (scale n)
  have hl : Tendsto L atTop atTop := tendsto_log_atTop.comp scale_atTop
  have hlogid : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog : Tendsto (fun n => log (L n) / L n) atTop (𝓝 0) := hlogid.comp hl
  have hd : Tendsto (fun n => 1-2*(log (L n)/L n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hlog.const_mul 2)
  have hu : Tendsto (fun n => 1+7/L n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (7:ℝ))).div_atTop hl)
  have hlow : Tendsto (fun n => 1-(1/2:ℝ)/scale n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (1/2:ℝ))).div_atTop scale_atTop)
  have hi : Tendsto (fun n => (1+7/L n)/(1-2*(log (L n)/L n))) atTop (𝓝 1) := by
    simpa using hu.div hd one_ne_zero
  have hk : Tendsto (fun n => k n / scale n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hi
    · filter_upwards [h, scale_atTop.eventually_gt_atTop 0] with n hf hs
      have hkn := hf.1
      rw [le_div_iff₀ hs]
      field_simp [hs.ne'] at *
      linarith
    · filter_upwards [h, scale_atTop.eventually_gt_atTop 0, hl.eventually_gt_atTop 0,
        hd.eventually_const_lt (by norm_num : (0:ℝ)<1)] with n hf hs hL hD
      have hkn : k n * (L n - 2*log (L n)) ≤ scale n * L n + 7 * scale n := hf.2.2.2
      apply (le_div_iff₀ hD).2
      field_simp [hs.ne', hL.ne']
      nlinarith
  have hdelta : Tendsto (fun n => 2*(k n / scale n - 1 + (1/2:ℝ)/scale n)) atTop (𝓝 0) := by
    simpa using (((hk.sub (tendsto_const_nhds (x := (1:ℝ)))).add
      ((tendsto_const_nhds (x := (1/2:ℝ))).div_atTop scale_atTop)).const_mul 2)
  have hroot := hdelta.sqrt
  have hsmall : Tendsto (fun n => 1-m n / scale n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa only [Real.sqrt_zero] using hroot)
    · filter_upwards [h, scale_atTop.eventually_gt_atTop 0] with n hf hs
      exact sub_nonneg.mpr ((div_le_one hs).2 hf.2.1)
    · filter_upwards [h, scale_atTop.eventually_gt_atTop 0] with n hf hs
      have hsq : (1-m n/scale n)^2 ≤ 2*(k n/scale n-1+(1/2:ℝ)/scale n) := by
        have hraw := hf.2.2.1
        field_simp [hs.ne']
        nlinarith
      have he := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (sub_nonneg.mpr ((div_le_one hs).2 hf.2.1))] at he
  refine ⟨hk, ?_⟩
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hsmall

end RiedelCycles
