import Profile
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace RiedelCycles.Profile

/-- The unconditioned exponential weight bound, summed even over profiles
whose total size is different from n. -/
theorem profile_moment (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ v : Vec n, weight v * t ^ cycles v) ≤
      Real.exp (t * ∑ i : Fin n, (((i.val+1 : ℕ) : ℝ))⁻¹) := by
  classical
  let x := fun i : Fin n => t * (((i.val+1 : ℕ) : ℝ))⁻¹
  let term := fun (i : Fin n) (k : Fin (n+1)) =>
    x i ^ k.val / (k.val.factorial : ℝ)
  have hx (i : Fin n) : 0 ≤ x i := mul_nonneg ht (inv_nonneg.mpr (Nat.cast_nonneg _))
  have oneDim (i : Fin n) : (∑ k : Fin (n+1), term i k) ≤ Real.exp (x i) := by
    dsimp [term]
    rw [Fin.sum_univ_eq_sum_range (fun k => x i ^ k / (k.factorial : ℝ))]
    exact Real.sum_le_exp_of_nonneg (hx i) _
  have factor (v : Vec n) : weight v * t ^ cycles v = ∏ i, term i (v i) := by
    rw [weight, cycles, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [term,x]
    simp only [mul_pow, inv_pow, mul_inv_rev, div_eq_mul_inv]
    ac_rfl
  calc
    _ = ∑ v : Vec n, ∏ i, term i (v i) := Finset.sum_congr rfl (fun v _ => factor v)
    _ = ∏ i : Fin n, ∑ k : Fin (n+1), term i k := (Fintype.prod_sum term).symm
    _ ≤ ∏ i : Fin n, Real.exp (x i) := by
      apply Finset.prod_le_prod
      · intro i _
        exact Finset.sum_nonneg fun k _ => div_nonneg (pow_nonneg (hx i) _) (Nat.cast_nonneg _)
      · exact fun i _ => oneDim i
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

/-- Jensen's inequality on the admissible profiles gives a finite bound for the
mean cycle count in terms of the mass and the harmonic sum. -/
theorem mean_cycles_log_le (n : ℕ) {t : ℝ} (ht : 0 < t) (hm : 0 < mass n) :
    mean n (fun v => (cycles v : ℝ)) * Real.log t ≤
      t * (∑ i : Fin n, (((i.val+1 : ℕ) : ℝ))⁻¹) - Real.log (mass n) := by
  classical
  have hw (v : Vec n) : 0 ≤ weight v := by
    unfold weight
    exact Finset.prod_nonneg (fun i _ => inv_nonneg.mpr
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
  have hnorm : (∑ v ∈ good n, weight v / mass n) = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hm.ne'
  have hj := convexOn_exp.map_sum_le
    (fun v (_ : v ∈ good n) => div_nonneg (hw v) hm.le) hnorm
    (fun v (_ : v ∈ good n) => Set.mem_univ ((cycles v : ℝ) * Real.log t))
  simp only [smul_eq_mul, Real.exp_nat_mul, Real.exp_log ht, ← mul_assoc,
    ← Finset.sum_mul] at hj
  have hrestrict : (∑ v ∈ good n, weight v * t ^ cycles v) ≤
      ∑ v : Vec n, weight v * t ^ cycles v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ =>
      mul_nonneg (hw v) (pow_nonneg ht.le _))
  rw [← Real.exp_le_exp, Real.exp_sub, Real.exp_log hm]
  calc
    _ ≤ ∑ v ∈ good n, (weight v / mass n) * t ^ cycles v := hj
    _ = (∑ v ∈ good n, weight v * t ^ cycles v) / mass n := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := div_le_div_of_nonneg_right (hrestrict.trans (profile_moment n ht.le)) hm.le

end RiedelCycles.Profile
