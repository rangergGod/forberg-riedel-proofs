import Forberg.Basic
import Mathlib.Tactic

namespace Forberg
open Finset Filter
open scoped Topology

/-- The nonnegative real q-th root of the integer k. -/
noncomputable def rad (q k : ℕ) : ℝ := (k:ℝ)^((q:ℝ)⁻¹)

theorem rad_weight (p q k : ℕ) : (rad q k)^p = (k:ℝ)^((p:ℝ)/(q:ℝ)) := by
  rw [rad, ← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
  congr 1; ring

theorem rad_pow (q k : ℕ) (hq : 0 < q) : (rad q k)^q = (k:ℝ) := by
  rw [rad_weight, div_self (by exact_mod_cast hq.ne'), Real.rpow_one]

theorem rad_endpoint (q n : ℕ) (hq : 0 < q) : rad q (n^q) = (n:ℝ) := by
  unfold rad
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
    mul_inv_cancel₀ (by exact_mod_cast hq.ne'), Real.rpow_one]

/-- A trial discrete antiderivative, evaluated at genuine radicals. -/
noncomputable def anti (p q : ℕ) (A : ℕ → ℚ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (p/q+2), (A j:ℝ) * (rad q k)^(p+q-j*q)

/-- Relative increment of the q-th root in one unit cell. -/
noncomputable def stepRatio (q k : ℕ) : ℝ := rad q (k+1) / rad q k - 1

theorem rad_pos (q k : ℕ) (hk : 0 < k) : 0 < rad q k :=
  Real.rpow_pos_of_pos (by exact_mod_cast hk) _

theorem step_mul (q k : ℕ) (hk : 0 < k) :
    (1+stepRatio q k)*rad q k = rad q (k+1) := by
  unfold stepRatio
  field_simp [(rad_pos q k hk).ne']
  ring

theorem step_relation (q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    ((1+stepRatio q k)^q-1)*(k:ℝ) = 1 := by
  have h := congrArg (fun x : ℝ => x^q) (step_mul q k hk)
  simp only [mul_pow, rad_pow q _ hq, Nat.cast_add, Nat.cast_one] at h
  linarith

theorem step_bounds (q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    0 < stepRatio q k ∧ stepRatio q k ≤ 1/(k:ℝ) := by
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have ha := rad_pos q k hk
  have hlt : rad q k < rad q (k+1) :=
    Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.lt_succ_self k) (inv_pos.mpr hqr)
  have ht : 0 < stepRatio q k := sub_pos.mpr ((one_lt_div ha).mpr hlt)
  have hpow : 1 + stepRatio q k ≤ (1 + stepRatio q k)^q :=
    le_self_pow₀ (by linarith) hq.ne'
  refine ⟨ht, (le_div_iff₀ hkr).mpr ?_⟩
  have h := mul_le_mul_of_nonneg_right hpow hkr.le
  linarith [step_relation q k hq hk]

theorem step_zero (q : ℕ) (hq : 0 < q) :
    Tendsto (stepRatio q) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_ge_atTop 1] with k hk using (step_bounds q k hq hk).1.le
  · filter_upwards [eventually_ge_atTop 1] with k hk using (step_bounds q k hq hk).2

end Forberg
