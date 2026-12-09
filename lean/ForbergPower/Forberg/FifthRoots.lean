import Forberg.Proper
import Forberg.Polynomial

open Filter Topology

namespace Forberg

private noncomputable def fifthApprox (n : ℕ) : ℝ :=
  (((properPoly 1 5).eval (n:ℚ) : ℚ) : ℝ)

private def shiftThree (n : ℕ) : ℤ :=
  2802 + 3900*(n:ℤ) + 2175*(n:ℤ)^2 + 600*(n:ℤ)^3 + 75*(n:ℤ)^4

private theorem fifth_step (n : ℕ) :
    fifthApprox (n+3) = fifthApprox n + shiftThree n := by
  simp only [fifthApprox, properPoly_eval, shiftThree]
  push_cast
  norm_num
  ring

private theorem fifth_shift (r m : ℕ) : ∃ z : ℤ,
    fifthApprox (3*m+r) = (z : ℝ) + fifthApprox r := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨z+shiftThree (3*m+r), by rw [show 3*(m+1)+r=3*m+r+3 by omega,
      fifth_step, hz, Int.cast_add]; ring⟩

private noncomputable def fifthError (r m : ℕ) :=
  blockSum 1 5 (3*m+r) - fifthApprox (3*m+r)

private theorem fifthError_zero (r : ℕ) :
    Tendsto (fifthError r) atTop (𝓝 0) :=
  (proper_error_zero 1 5 (by decide) (by decide)).comp (progression_tendsto (by decide) r)

private theorem fifthError_neg (r : ℕ) : ∀ᶠ m in atTop, fifthError r m < 0 :=
  (progression_tendsto (by decide : 0 < 3) r).eventually (proper_neg 1 5 (by decide) (by decide))

private theorem fifth_repr (r : ℕ) (a : ℤ) (u : ℝ) (h : fifthApprox r = (a : ℝ)+u) :
    ∃ z : ℕ → ℤ, ∀ m, blockSum 1 5 (3*m+r) = (z m : ℝ) + u + fifthError r m := by
  choose z hz using fifth_shift r
  refine ⟨fun m => z m+a,fun m => ?_⟩
  dsimp [fifthError]
  rw [hz, h, Int.cast_add]; ring

/-- Within each of the three classes the ordinary fractional parts of the actual
fifth-root sums tend to their exact values. On class 1 the limit is the real number one. -/
theorem fifth_root_three_limits :
    Tendsto (fun m : ℕ => Int.fract (blockSum 1 5 (3*m))) atTop (𝓝 (1/3 : ℝ)) ∧
    Tendsto (fun m : ℕ => Int.fract (blockSum 1 5 (3*m+1))) atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun m : ℕ => Int.fract (blockSum 1 5 (3*m+2))) atTop (𝓝 (2/3 : ℝ)) := by
  obtain ⟨z,hz⟩ := fifth_repr 0 0 (1/3) (by rw [fifthApprox, properPoly_eval]; norm_num)
  obtain ⟨w,hw⟩ := fifth_repr 1 51 0 (by rw [fifthApprox, properPoly_eval]; norm_num)
  obtain ⟨v,hv⟩ := fifth_repr 2 551 (2/3) (by rw [fifthApprox, properPoly_eval]; norm_num)
  constructor
  · simpa using fract_tendsto_of_interior (by norm_num : 0 < (1/3 : ℝ)) (by norm_num)
      (fifthError_zero 0) (Eventually.of_forall hz)
  constructor
  · apply fract_tendsto_one_of_neg (z := w) (fifthError_zero 1) (fifthError_neg 1)
    exact Eventually.of_forall fun m => by simpa using hw m
  · exact fract_tendsto_of_interior (by norm_num) (by norm_num)
      (fifthError_zero 2) (Eventually.of_forall hv)

end Forberg
