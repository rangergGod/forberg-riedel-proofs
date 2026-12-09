import Forberg.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

open Filter Finset
open scoped Topology BigOperators

namespace Forberg

/-- The original open block for the exponent one half. -/
noncomputable def sqrtBlock (n : ℕ) : ℝ :=
  ∑ k ∈ Ioo (n^2) ((n+1)^2), Real.sqrt k

private noncomputable def root (k : ℕ) : ℝ := Real.sqrt k
private noncomputable def gap (k : ℕ) : ℝ := root (k+1) - root k
private noncomputable def primitive (k : ℕ) : ℝ := 2 / 3 * (root k)^3 - root k / 2

private theorem gap_pos (k : ℕ) : 0 < gap k := by
  apply sub_pos.mpr
  exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast Nat.lt_succ_self k)

private theorem gap_mul (k : ℕ) : gap k * (root (k+1) + root k) = 1 := by
  have hx := Real.sq_sqrt (show 0 ≤ (k : ℝ) by positivity)
  have hy := Real.sq_sqrt (show 0 ≤ ((k+1 : ℕ) : ℝ) by positivity)
  push_cast at hy
  dsimp [gap, root]
  push_cast
  nlinarith

/-- The defect of the trapezoidal rule on a unit interval for the square root. -/
private theorem step (k : ℕ) :
    primitive (k+1) - primitive k - root k = (gap k)^3 / 6 := by
  have h : (gap k * (root (k+1) + root k)) * (root (k+1) + root k) =
      1 * (root (k+1) + root k) := by rw [gap_mul]
  dsimp [gap] at h
  dsimp [primitive, gap]
  nlinarith only [h]

private theorem root_sq (n : ℕ) : root (n^2) = (n : ℝ) := by
  simp [root, Real.sqrt_sq, Nat.cast_nonneg]

private theorem gap_scaled (n k : ℕ) (hk : n^2 ≤ k) :
    (2 * (n:ℝ)) * gap k ≤ 1 := by
  have h₁ : (n:ℝ) ≤ root k := by
    rw [← root_sq n]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have h₂ := gap_pos k
  have h₃ : 2 * (n:ℝ) ≤ root (k+1) + root k := by
    dsimp [gap] at h₂
    linarith
  calc 2 * (n:ℝ) * gap k ≤ (root (k+1) + root k) * gap k :=
        mul_le_mul_of_nonneg_right h₃ h₂.le
       _ = 1 := by rw [mul_comm, gap_mul]

/-- Exact signed error formula obtained by telescoping the unit-interval identities. -/
private theorem sqrtBlock_defect (n : ℕ) :
    2*(n:ℝ)^2+n+1/6-sqrtBlock n =
      ∑ k ∈ Ico (n^2) ((n+1)^2), (gap k)^3/6 := by
  have h : n^2 < (n+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by decide)
  have hsum := Finset.add_sum_Ioo_eq_sum_Ico (f := root) h
  have htel := Finset.sum_Ico_sub primitive h.le
  have hs : ∑ k ∈ Ico (n^2) ((n+1)^2), (gap k)^3/6 =
      (primitive ((n+1)^2) - primitive (n^2)) - ∑ k ∈ Ico (n^2) ((n+1)^2), root k := by
    simp_rw [← step]
    rw [Finset.sum_sub_distrib, htel]
  rw [hs, ← hsum]
  simp only [primitive, root_sq, Nat.cast_add, Nat.cast_one]
  change _ - ∑ k ∈ Ioo (n^2) ((n+1)^2), root k = _
  ring

/-- A signed effective estimate on the actual irrational sum, for every positive block. -/
theorem sqrtBlock_bounds (n : ℕ) (hn : 0 < n) :
    0 < 2*(n:ℝ)^2+n+1/6-sqrtBlock n ∧
    2*(n:ℝ)^2+n+1/6-sqrtBlock n ≤ 1 / (24*(n:ℝ)^2) := by
  have h : n^2 < (n+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by decide)
  rw [sqrtBlock_defect]
  constructor
  · apply Finset.sum_pos
    · intro k _
      exact div_pos (pow_pos (gap_pos k) _) (by norm_num)
    · exact ⟨n^2, Finset.mem_Ico.mpr ⟨le_rfl, h⟩⟩
  · have htel : ∑ k ∈ Ico (n^2) ((n+1)^2), gap k = 1 := by
      dsimp only [gap]
      rw [Finset.sum_Ico_sub root h.le, root_sq, root_sq]
      push_cast
      ring
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 24*(n:ℝ)^2)).2
    rw [Finset.sum_mul, ← htel]
    apply Finset.sum_le_sum
    intro k hk
    have hg := gap_scaled n k (mem_Ico.mp hk).1
    have hpos := gap_pos k
    have hsq : (2*(n:ℝ)*gap k)^2 ≤ 1^2 := by
      apply pow_le_pow_left₀ (by positivity) hg
    nlinarith only [mul_le_mul_of_nonneg_right hsq hpos.le]

/-- Bélanger's exact floor for every positive square-root block. -/
theorem sqrtBlock_floor (n : ℕ) (hn : 0 < n) :
    ⌊sqrtBlock n⌋ = 2*(n:ℤ)^2+n := by
  have hs := sqrtBlock_bounds n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hden : (24:ℝ) ≤ 24*(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hsmall : 1/(24*(n:ℝ)^2) ≤ 1/24 := one_div_le_one_div_of_le (by norm_num) hden
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith [hs.1, hs.2]

/-- Convergence of the ordinary fractional parts of the actual square-root sums. -/
theorem sqrtBlock_fract_limit :
    Tendsto (fun n : ℕ => Int.fract (sqrtBlock n)) atTop (𝓝 (1/6:ℝ)) := by
  have hle : ∀ᶠ n : ℕ in atTop,
      1/6 - 1/(n:ℝ) ≤ Int.fract (sqrtBlock n) ∧ Int.fract (sqrtBlock n) ≤ 1/6 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := sqrtBlock_bounds n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0:ℝ) < n := by positivity
    have hrel : (n:ℝ) ≤ 24*(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
    have hs := one_div_le_one_div_of_le hnpos hrel
    rw [Int.fract, sqrtBlock_floor n hn]
    push_cast
    constructor <;> linarith [h.1, h.2]
  have hl : Tendsto (fun n : ℕ => 1/6 - 1/(n:ℝ)) atTop (𝓝 (1/6:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/6:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)

theorem blockSum_half (n : ℕ) : blockSum 1 2 n = sqrtBlock n := by
  simp only [blockSum, sqrtBlock, Nat.cast_one, Nat.cast_ofNat, Real.sqrt_eq_rpow]

/-- Sharp elementary bound and exact floor for the exponent \(1/2\). -/
theorem half_exact (n : ℕ) (hn : 0 < n) :
    0 < 2*(n:ℝ)^2+n+1/6-blockSum 1 2 n ∧
    2*(n:ℝ)^2+n+1/6-blockSum 1 2 n ≤ 1/(24*(n:ℝ)^2) ∧
    ⌊blockSum 1 2 n⌋ = 2*(n:ℤ)^2+n := by
  rw [blockSum_half]
  exact ⟨(sqrtBlock_bounds n hn).1, (sqrtBlock_bounds n hn).2, sqrtBlock_floor n hn⟩

theorem half_fractional_limit :
    Tendsto (fun n : ℕ => Int.fract (blockSum 1 2 n)) atTop (𝓝 (1/6:ℝ)) := by
  simpa only [blockSum_half] using sqrtBlock_fract_limit

end Forberg
