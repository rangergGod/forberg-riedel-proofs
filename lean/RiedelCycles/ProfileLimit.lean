import MeanShape
import LogBound
import ProfileWitness
import Limits

open Filter
open scoped Topology
namespace RiedelCycles.Profile

/-- Both limits in the cycle-index model, with its normalized counting weights. -/
theorem profile_limits :
    Tendsto (fun n => mean n (fun v => (cycles v : ℝ)) / scale n) atTop (𝓝 1) ∧
    Tendsto (fun n => mean n (fun v => (largest v : ℝ)) / scale n) atTop (𝓝 1) := by
  apply squeeze_cycle_means
  filter_upwards [eventually_ge_atTop 2, scale_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp scale_atTop).eventually_ge_atTop 1] with n hn hs hlog
  have hsq : (scale n)^2 = 2*(n:ℝ) := Real.sq_sqrt (by positivity)
  obtain ⟨hp, hb⟩ := mass_log_bound hn
  obtain ⟨h₁,h₂,h₃⟩ := mean_shape hp hs hsq
  exact ⟨h₁,h₂,h₃,finite_log_bound n (scale n) hs hsq hlog hp hb⟩

end RiedelCycles.Profile
