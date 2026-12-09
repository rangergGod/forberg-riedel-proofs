import Forberg.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Forberg
open Finset Filter
open scoped Topology

/-- The polynomial (2) of the paper at p=5 and q=2. -/
noncomputable def fivePoly (n : ℕ) : ℝ :=
  2/7 * (((n:ℝ)+1)^7 - (n:ℝ)^7) - (((n:ℝ)+1)^5 + (n:ℝ)^5)/2
    + 5/24 * (((n:ℝ)+1)^3 - (n:ℝ)^3)

private noncomputable def root (k : ℕ) : ℝ := Real.sqrt (k : ℝ)
private noncomputable def prim (k : ℕ) : ℝ := 2/7 * (root k)^7 + 5/24 * (root k)^3
private noncomputable def cell (k : ℕ) : ℝ :=
  ((root k)^5 + (root (k+1))^5)/2 - (prim (k+1) - prim k)

/-- A one-step algebraic replacement for Euler--Maclaurin at exponent 5/2. -/
private theorem cell_factor (a b : ℝ) (step : b^2-a^2=1) :
    (a^5+b^5)/2 - (2/7*(b^7-a^7) + 5/24*(b^3-a^3)) =
    (b-a)^5*(a^2+5*a*b+b^2)/168 := by
  calc
    _ = (a^5+b^5)*(b^2-a^2)/2 -
        (2/7*(b^7-a^7) + 5/24*(b^3-a^3)*(b^2-a^2)^2) := by rw [step]; ring
    _ = _ := by ring

private theorem cell_bounds {k : ℕ} (hk : 0 < k) :
    0 < cell k ∧ cell k ≤ (1 / root k - 1 / root (k+1))/192 := by
  let a := root k
  let b := root (k+1)
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hab : a < b := Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast Nat.lt_succ_self k)
  have hb := ha.trans hab
  have hba : 0 < b-a := sub_pos.mpr hab
  have hs : 0 < a+b := by positivity
  have hstep : b^2-a^2=1 := by
    dsimp [b,a,root]; rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    push_cast; ring
  have hone : (b-a)*(a+b)=1 := by nlinarith only [hstep]
  have he : cell k = (b-a)^5*(a^2+5*a*b+b^2)/168 := by
    change (a^5+b^5)/2 - ((2/7*b^7+5/24*b^3)-(2/7*a^7+5/24*a^3)) = _
    rw [← cell_factor a b hstep]; ring
  rw [he]
  refine ⟨by positivity, ?_⟩
  have hpol : 192*a*b*(a^2+5*a*b+b^2) ≤ 168*(a+b)^4 := by
    nlinarith only [show 0 ≤ 168*a^4+480*a^3*b+48*a^2*b^2+480*a*b^3+168*b^4 by positivity]
  have hpow : (b-a)^4*(a+b)^4=1 := by rw [← mul_pow, hone]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hpol (sq_nonneg ((b-a)^2))
  have hh : 192*a*b*((b-a)^4*(a^2+5*a*b+b^2)) ≤ 168 := by
    nlinarith only [hmul, hpow]
  change _ ≤ (1/a-1/b)/192
  field_simp [ha.ne',hb.ne']
  nlinarith only [hh]

private theorem root_sq (n : ℕ) : root (n^2) = (n:ℝ) := by
  simp [root, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n)]

private theorem block_as_sum (n : ℕ) :
    blockSum 5 2 n = ∑ k ∈ Ioo (n^2) ((n+1)^2), (root k)^5 := by
  unfold blockSum
  apply sum_congr rfl
  intro k _
  rw [root, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
  congr 1; norm_num

private theorem error_as_cells (n : ℕ) :
    blockSum 5 2 n - fivePoly n = ∑ k ∈ Ico (n^2) ((n+1)^2), cell k := by
  rw [block_as_sum, cell_sum_aux]
where
  cell_sum_aux :
      ∑ k ∈ Ico (n^2) ((n+1)^2), cell k =
        (∑ k ∈ Ioo (n^2) ((n+1)^2), (root k)^5) - fivePoly n := by
    have h : n^2 < (n+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) two_ne_zero
    simp only [cell, sum_sub_distrib, sum_differences prim h.le,
      open_sum_trapezoids (fun k => (root k)^5) h]
    simp only [prim, root_sq, fivePoly, Nat.cast_add, Nat.cast_one]
    ring

/-- Global positive approximation error, including the first nonempty blocks. -/
theorem five_bounds (n : ℕ) (hn : 0 < n) :
    0 < blockSum 5 2 n - fivePoly n ∧
    blockSum 5 2 n - fivePoly n ≤ 1/(192*(n:ℝ)*((n:ℝ)+1)) := by
  have hab : n^2 < (n+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) two_ne_zero
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [error_as_cells]
  have hk : ∀ k ∈ Ico (n^2) ((n+1)^2), 0 < k := by
    intro k h
    exact lt_of_lt_of_le (pow_pos hn 2) (mem_Ico.mp h).1
  refine ⟨sum_pos (fun k h => (cell_bounds (hk k h)).1) (nonempty_Ico.mpr hab), ?_⟩
  calc
    _ ≤ ∑ k ∈ Ico (n^2) ((n+1)^2), ((-(1/root (k+1))/192) - (-(1/root k)/192)) := by
      apply sum_le_sum
      intro k h
      linarith only [(cell_bounds (hk k h)).2]
    _ = _ := by
      rw [sum_differences (fun k => -(1/root k)/192) hab.le, root_sq, root_sq]
      push_cast
      field_simp [hnR.ne', (show (n:ℝ)+1 ≠ 0 by positivity)]
      ring

end Forberg
