import Forberg.Radical
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Polynomial.Basic

open Finset Filter Topology

namespace Forberg

/-- The normalized number of strictly interior lattice points tends to the
derivative of the q-th power at one. -/
private theorem count_ratio (q : ℕ) (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ => ((Ioo (n^q) ((n+1)^q)).card : ℝ)/(n:ℝ)^(q-1))
      atTop (𝓝 (q:ℝ)) := by
  let t := fun n : ℕ => 1/(n:ℝ)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n => 1 + t n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add ht
  have hs : Tendsto (fun n => ∑ i ∈ range q, (1+t n)^i) atTop (𝓝 (q:ℝ)) := by
    simpa using (tendsto_finset_sum (range q) (fun i _ => h1.pow i))
  have hsmall : Tendsto (fun n => t n ^ (q-1)) atTop (𝓝 0) := by
    simpa [zero_pow (show q-1 ≠ 0 by omega)] using ht.pow (q-1)
  apply (show Tendsto (fun n => (∑ i ∈ range q, (1+t n)^i) - t n^(q-1))
      atTop (𝓝 (q:ℝ)) by simpa using hs.sub hsmall).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hlt : n^q < (n+1)^q := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega)
  have htq := geom_sum_mul (1+t n) q
  rw [add_sub_cancel_left] at htq
  have hpoint : 1 + t n = ((n:ℝ)+1)/n := by dsimp [t]; field_simp
  conv_rhs at htq => rw [hpoint, div_pow]
  change (∑ i ∈ range q, (1+t n)^i) * (1/(n:ℝ)) = _ at htq
  rw [Nat.card_Ioo,Nat.cast_sub (show 1 ≤ (n+1)^q-n^q by omega),
    Nat.cast_sub hlt.le]
  push_cast
  have hpow : (n:ℝ)^q = (n:ℝ)^(q-1)*n := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  rw [hpow] at htq
  dsimp only [t]
  rw [div_pow,one_pow,hpow]
  field_simp at htq ⊢
  rw [hpoint] at htq
  linarith

/-- For q at least two, the leading growth of the actual power sum is
q times n to the power p+q−1. -/
theorem blockSum_leading_ratio (p q : ℕ) (hq : 2 ≤ q) :
    Tendsto (fun n => blockSum p q n/(n:ℝ)^(p+(q-1))) atTop (𝓝 (q:ℝ)) := by
  let c := fun n : ℕ => ((Ioo (n^q) ((n+1)^q)).card : ℝ)/(n:ℝ)^(q-1)
  have hc : Tendsto c atTop (𝓝 (q:ℝ)) := count_ratio q hq
  have hR : Tendsto (fun n : ℕ => 1+1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  have hu : Tendsto (fun n => c n*(1+1/(n:ℝ))^p) atTop (𝓝 (q:ℝ)) := by
    simpa using hc.mul (hR.pow p)
  have hmono : Monotone (rad q) := by
    intro i j hij
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hij) (by positivity)
  have hb (n : ℕ) :
      ((Ioo (n^q) ((n+1)^q)).card : ℝ)*(n:ℝ)^p ≤ blockSum p q n ∧
      blockSum p q n ≤ ((Ioo (n^q) ((n+1)^q)).card : ℝ)*((n:ℝ)+1)^p := by
    simp only [blockSum, ← rad_weight, ← nsmul_eq_mul, ← sum_const]
    constructor <;> apply Finset.sum_le_sum <;> intro i hi
    · have H := hmono (mem_Ioo.mp hi).1.le
      rw [rad_endpoint _ _ (by omega)] at H
      gcongr
    · have H := hmono (mem_Ioo.mp hi).2.le
      rw [rad_endpoint _ _ (by omega)] at H
      push_cast at H
      exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) H _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hc hu
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    dsimp only [c]
    rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hb n).1 (pow_pos hp (q-1)).le]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    dsimp only [c]
    rw [show 1+1/(n:ℝ)=((n:ℝ)+1)/n by field_simp, div_pow, div_mul_div_comm,
      pow_add, mul_comm ((n:ℝ)^(q-1)), div_le_div_iff_of_pos_right (by positivity)]
    exact (hb n).2

/-- Every rational polynomial with vanishing absolute error has exactly the
degree and leading coefficient forced by the size of the original open block. -/
theorem approximation_degree (p q : ℕ) (hq : 2 ≤ q) (P : Polynomial ℚ)
    (ht : Tendsto (fun n => blockSum p q n - ((P.eval (n:ℚ):ℚ):ℝ)) atTop (𝓝 0)) :
    P.natDegree = p + q - 1 ∧ P.leadingCoeff = (q:ℚ) := by
  let d := p+(q-1)
  let V := P.map (Rat.castHom ℝ)
  let M : Polynomial ℝ := Polynomial.X^d
  have hd : d ≠ 0 := by dsimp [d]; omega
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have he : Tendsto (fun n : ℕ => (1/(n:ℝ))^d) atTop (𝓝 0) := by
    simpa [zero_pow hd] using tendsto_one_div_atTop_nhds_zero_nat.pow d
  have hl : Tendsto (fun n : ℕ => V.eval (n:ℝ) / M.eval (n:ℝ)) atTop (𝓝 (q:ℝ)) := by
    have H := (blockSum_leading_ratio p q hq).sub (ht.mul he)
    simp only [mul_zero, sub_zero] at H
    refine H.congr fun n => ?_
    simp only [V, M, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map,
      Polynomial.eval₂_at_natCast, Rat.coe_castHom, one_div, inv_pow, d]
    ring
  have hdeg : V.degree = M.degree := by
    rcases lt_trichotomy V.degree M.degree with h|h|h
    · have H := (V.div_tendsto_zero_of_degree_lt M h).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
      exact (hq' (tendsto_nhds_unique hl H)).elim
    · exact h
    · have H := (M.div_tendsto_zero_of_degree_lt V h).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
      have hi := hl.inv₀ hq'
      simp only [inv_div] at hi
      exact ((inv_ne_zero hq') (tendsto_nhds_unique hi H)).elim
  have heq := Polynomial.natDegree_eq_of_degree_eq hdeg
  simp only [V, M, Polynomial.natDegree_X_pow,
    Polynomial.natDegree_map_eq_of_injective (Rat.castHom ℝ).injective] at heq
  refine ⟨heq.trans (by dsimp [d]; omega), ?_⟩
  have H := (V.div_tendsto_leadingCoeff_div_of_degree_eq M hdeg).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hval := tendsto_nhds_unique H hl
  simp only [V, M, Polynomial.leadingCoeff_map' (Rat.castHom ℝ).injective,
    Polynomial.leadingCoeff_X_pow, Rat.coe_castHom, div_one] at hval
  exact_mod_cast hval

end Forberg
