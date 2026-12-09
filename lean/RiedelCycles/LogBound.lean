import ProfileMoment

namespace RiedelCycles.Profile

private theorem harmonic_bound (n : ℕ) :
    (∑ i : Fin n, (((i.val+1 : ℕ) : ℝ))⁻¹) ≤ 1 + Real.log n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (((j+1 : ℕ) : ℝ))⁻¹)]
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst k; simp
    have ha : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hb : 0 < (k : ℝ)+1 := by positivity
    have hd := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at hd
    have hr : 1 - (k : ℝ) / ((k : ℝ)+1) = ((k : ℝ)+1)⁻¹ := by
      field_simp; ring
    rw [hr] at hd
    rw [Finset.sum_range_succ, Nat.cast_add_one]
    push_cast at ih ⊢
    linarith

/-- Finite estimate used to squeeze the mean on the scale s = sqrt(2n).
The free parameter of the exponential inequality is s / (log s)^2. -/
theorem finite_log_bound (n : ℕ) (s : ℝ) (hs : 0 < s) (hsq : s^2 = 2*n)
    (hL : 1 ≤ Real.log s) (hp : 0 < mass n)
    (hm : -Real.log (mass n) ≤ (s+2)*Real.log s + 2*s) :
    mean n (fun v => (cycles v : ℝ)) * (Real.log s - 2*Real.log (Real.log s)) ≤
      s*Real.log s + 7*s := by
  have hlog : 0 < Real.log s := by linarith
  have hn : 0 < (n : ℝ) := by nlinarith [sq_pos_of_pos hs]
  have hnsq : (n : ℝ) ≤ s^2 := by linarith
  have hln := Real.log_le_log hn hnsq
  rw [Real.log_pow] at hln
  have hH : (∑ i : Fin n, (((i.val+1 : ℕ) : ℝ))⁻¹) ≤ 3*(Real.log s)^2 := by
    have hbase := harmonic_bound n
    refine hbase.trans ?_
    norm_num at hln
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) hlog.le]
  let t := s / (Real.log s)^2
  have ht : 0 < t := div_pos hs (pow_pos hlog _)
  have hHt : t * (∑ i : Fin n, (((i.val+1 : ℕ) : ℝ))⁻¹) ≤ 3*s := by
    refine (mul_le_mul_of_nonneg_left hH ht.le).trans_eq ?_
    dsimp [t]
    field_simp
  have htlog : Real.log t = Real.log s - 2*Real.log (Real.log s) := by
    dsimp [t]
    rw [Real.log_div hs.ne' (pow_ne_zero _ hlog.ne'), Real.log_pow]
    norm_num
  have h := mean_cycles_log_le n ht hp
  rw [htlog] at h
  nlinarith [Real.log_le_self hs.le]

end RiedelCycles.Profile
