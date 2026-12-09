import Permutation
import ProfileLimit

open Filter
open scoped Topology
namespace RiedelCycles

/-- Uniform means over the admissible permutations of Fin n, obtained from their actual
    cycle decompositions. The two coordinates are total cycle count and longest length. -/
theorem permutation_limits :
    Tendsto (fun n => permMean n (fun σ => (totalCycles σ : ℝ)) /
      Real.sqrt (2*(n:ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun n => permMean n (fun σ => (maxCycle σ : ℝ)) /
      Real.sqrt (2*(n:ℝ))) atTop (𝓝 1) := by
  simpa only [permMean_cycles, permMean_largest, scale] using Profile.profile_limits

/-- On the conditioning event, the maximum is also the number of distinct cycle lengths. -/
theorem distinct_eq_max {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : σ ∈ goodPerms n) :
    σ.partition.parts.toFinset.card = maxCycle σ := by
  have ha := mem_goodPerms.mp h
  have he : σ.partition.parts.toFinset = Finset.Icc 1 (maxCycle σ) := by
    ext j
    simpa only [Finset.mem_Icc, Multiset.mem_toFinset, cycleLengths, Multiset.mem_toList]
      using ha j
  rw [he, Nat.card_Icc]
  omega

/-- The original distinct-length statistic has the same limit. -/
theorem distinct_length_limit :
    Tendsto (fun n => permMean n (fun σ => (σ.partition.parts.toFinset.card : ℝ)) /
      Real.sqrt (2*(n:ℝ))) atTop (𝓝 1) := by
  apply permutation_limits.2.congr'
  filter_upwards with n
  congr 1
  unfold permMean
  congr 1
  exact Finset.sum_congr rfl fun σ h => congrArg (fun j : ℕ => (j : ℝ)) (distinct_eq_max h).symm

end RiedelCycles
