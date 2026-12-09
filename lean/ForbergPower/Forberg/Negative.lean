import Forberg.Proper
import Forberg.Rounding
import Mathlib.Analysis.SumIntegralComparisons

open Filter Topology Finset Set Polynomial

namespace Forberg

/-- The open-block sum with exponent \(-s/q\). -/
noncomputable def negativeBlock (s q n : ℕ) : ℝ :=
  ∑ k ∈ Ioo (n^q) ((n+1)^q), (k : ℝ) ^ (-((s:ℝ)/q))

private theorem negativeBlock_nonneg (s q n : ℕ) : 0 ≤ negativeBlock s q n :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- For exponents at most -1, the entire block has limit zero. -/
theorem negative_large_tendsto {s q : ℕ} (hq : 0 < q) (hs : q ≤ s) :
    Tendsto (negativeBlock s q) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (1+1/(n:ℝ))^q - 1) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).add
      tendsto_one_div_atTop_nhds_zero_nat).pow q).sub (tendsto_const_nhds (x := (1:ℝ)))
  apply squeeze_zero' (Eventually.of_forall (negativeBlock_nonneg s q)) _ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  let a := n^q
  let b := (n+1)^q
  have hab : a < b := Nat.pow_lt_pow_left (Nat.lt_succ_self n) hq.ne'
  have hna : 0 < a := pow_pos hn q
  have hr : (0:ℝ) < n := by exact_mod_cast hn
  have har : (0:ℝ) < a := by exact_mod_cast hna
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have he : -((s:ℝ)/q) ≤ -1 := by
    have h₁ : (1:ℝ) ≤ (s:ℝ)/q := (le_div_iff₀ hqr).2 (by simpa using (show (q:ℝ)≤s by exact_mod_cast hs))
    linarith
  have hcard : ((Finset.Ioo a b).card : ℝ) ≤ (b:ℝ) - a := by
    rw [← Nat.cast_sub hab.le]
    exact_mod_cast (show (Finset.Ioo a b).card ≤ b-a by simp)
  calc
    negativeBlock s q n ≤ ∑ _k ∈ Ioo a b, 1/(a:ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : a < k := (mem_Ioo.1 hk).1
      have hkr : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      calc
        (k:ℝ)^(-((s:ℝ)/q)) ≤ (k:ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hkr he
        _ = 1/(k:ℝ) := by rw [Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_one, one_div]
        _ ≤ _ := one_div_le_one_div_of_le har (by exact_mod_cast hk'.le)
    _ ≤ ((b:ℝ)-a) * (1/(a:ℝ)) := by simpa using mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 1/(a:ℝ))
    _ = _ := by
      dsimp [a,b]
      push_cast
      rw [show 1 + 1/(n:ℝ) = ((n:ℝ)+1)/n by field_simp, div_pow]
      field_simp

theorem negative_large_fract {s q : ℕ} (hq : 0 < q) (hs : q ≤ s) :
    Tendsto (fun n => Int.fract (negativeBlock s q n)) atTop (𝓝 0) := by
  exact fract_tendsto_zero_of_nonneg (z := fun _ => 0) (negative_large_tendsto hq hs)
    (Eventually.of_forall (negativeBlock_nonneg s q)) (by simp)

private theorem rectangles {f : ℝ → ℝ} {a b : ℕ} (hab : a < b)
    (hf : AntitoneOn f (Icc (a:ℝ) (b:ℝ))) :
    (∫ x in (a:ℝ)..b, f x) - f a ≤ ∑ k ∈ Ioo a b, f (k:ℝ) ∧
    (∑ k ∈ Ioo a b, f (k:ℝ)) ≤ (∫ x in (a:ℝ)..b, f x) - f b := by
  have h₁ := hf.integral_le_sum_Ico hab.le
  have h₂ := hf.sum_le_integral_Ico hab.le
  have ht := sum_differences (fun k : ℕ => f (k:ℝ)) hab.le
  rw [Finset.sum_sub_distrib] at ht
  have hs := Finset.add_sum_Ioo_eq_sum_Ico (f := fun k : ℕ => f (k:ℝ)) hab
  constructor <;> linarith only [h₁,h₂,ht,hs]

/-- The rational polynomial coming from the integral for -1 < -s/q < 0. -/
noncomputable def negativePoly (s q : ℕ) : Polynomial ℚ :=
  C ((q:ℚ)/(q-s:ℕ)) * ((X+1)^(q-s)-X^(q-s))

private theorem negative_proper_bounds {s q n : ℕ} (hs : 0 < s) (hsq : s < q) (hn : 0 < n) :
    1/((n:ℝ)+1)^s ≤ (((negativePoly s q).eval (n:ℚ) : ℚ):ℝ) - negativeBlock s q n ∧
    (((negativePoly s q).eval (n:ℚ) : ℚ):ℝ) - negativeBlock s q n ≤ 1/(n:ℝ)^s := by
  let a := n ^ q
  let b := (n+1)^q
  let f := fun x : ℝ => x ^ (-((s:ℝ)/q))
  have hq : 0 < q := hs.trans hsq
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hα : -1 < -((s:ℝ)/q) := by
    have hlt : (s:ℝ)/q < 1 := (div_lt_one hqr).2 (by exact_mod_cast hsq)
    linarith
  have hae : (0:ℝ) < a := by exact_mod_cast (pow_pos hn q)
  have hbe : (0:ℝ) < b := by exact_mod_cast (pow_pos (Nat.succ_pos n) q)
  have hab : a < b := Nat.pow_lt_pow_left (Nat.lt_succ_self n) hq.ne'
  have hanti : AntitoneOn f (Icc (a:ℝ) (b:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hae.trans_le hx.1) hxy (neg_nonpos.mpr (by positivity))
  have hr := rectangles hab hanti
  have hi : (∫ x in (a:ℝ)..(b:ℝ), f x) = (((negativePoly s q).eval (n:ℚ) : ℚ):ℝ) := by
    have he : -((s:ℝ)/q)+1 = ((q-s:ℕ):ℝ)/q := by rw [Nat.cast_sub hsq.le]; field_simp; ring
    dsimp [f]
    rw [integral_rpow (Or.inl hα), he, pow_endpoint (n+1) (q-s) q hq, pow_endpoint n (q-s) q hq]
    simp [negativePoly]
    field_simp
  have hfa : f a = 1/(n:ℝ)^s := by
    simp only [f,a, Real.rpow_neg (Nat.cast_nonneg _), pow_endpoint n s q hq, one_div]
  have hfb : f b = 1/((n:ℝ)+1)^s := by
    simp only [f,b, Real.rpow_neg (Nat.cast_nonneg _), pow_endpoint (n+1) s q hq, one_div,
      Nat.cast_succ]
  change _ - _ ≤ negativeBlock s q n ∧ negativeBlock s q n ≤ _ - _ at hr
  rw [hi,hfa,hfb] at hr
  constructor <;> linarith only [hr.1,hr.2]

private theorem power_gap {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (s : ℕ) :
    1-y^s ≤ (s:ℝ)*(1-y) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hh := mul_le_mul_of_nonneg_right (pow_le_one₀ hy hy' (n := s)) (sub_nonneg.mpr hy')
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, hh]

/-- For -1 < -s/q < 0, the error after subtracting the additional term
\(-n^{-s}\) is between zero and \(s/n^{s+1}\) at every positive block index. -/
theorem negative_proper_asymptotic_bound {s q n : ℕ} (hs : 0 < s) (hsq : s < q) (hn : 0 < n) :
    let remainder := negativeBlock s q n - (((negativePoly s q).eval (n:ℚ) : ℚ):ℝ) + 1/(n:ℝ)^s
    0 ≤ remainder ∧ remainder ≤ (s:ℝ)/(n:ℝ)^(s+1) := by
  dsimp only
  obtain ⟨hl,hu⟩ := negative_proper_bounds hs hsq hn
  refine ⟨by linarith only [hu], ?_⟩
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnp : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hrat : (n:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_one hnp).2 (by linarith)
  have hg := power_gap (show 0 ≤ (n:ℝ)/((n:ℝ)+1) by positivity) hrat s
  have hh := (div_le_div_iff_of_pos_right (pow_pos hnr s)).2 hg
  have hl' : (1-((n:ℝ)/((n:ℝ)+1))^s)/(n:ℝ)^s = 1/(n:ℝ)^s - 1/((n:ℝ)+1)^s := by
    rw [div_pow]; field_simp
  have hr' : ((s:ℝ)*(1-(n:ℝ)/((n:ℝ)+1)))/(n:ℝ)^s = (s:ℝ)/((n:ℝ)^s*((n:ℝ)+1)) := by
    field_simp; ring
  rw [hl',hr'] at hh
  have hr'' : (s:ℝ)/((n:ℝ)^s*((n:ℝ)+1)) ≤ (s:ℝ)/(n:ℝ)^(s+1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  linarith only [hh,hr'',hl]

theorem negative_proper_error {s q : ℕ} (hs : 0 < s) (hsq : s < q) :
    Tendsto (fun n : ℕ => negativeBlock s q n - (((negativePoly s q).eval (n:ℚ) : ℚ):ℝ))
      atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, negativeBlock s q n - (((negativePoly s q).eval (n:ℚ) : ℚ):ℝ) < 0 := by
  have hlo : Tendsto (fun n : ℕ => -(1/(n:ℝ)^s)) atTop (𝓝 0) := by
    simpa only [div_pow, one_pow, zero_pow hs.ne', neg_zero] using
      (tendsto_one_div_atTop_nhds_zero_nat.pow s).neg
  have h : ∀ᶠ n : ℕ in atTop, 0 < (((negativePoly s q).eval (n:ℚ) : ℚ):ℝ) - negativeBlock s q n ∧
      (((negativePoly s q).eval (n:ℚ) : ℚ):ℝ) - negativeBlock s q n ≤ 1/(n:ℝ)^s :=
    (eventually_gt_atTop 0).mono fun n hn =>
      ⟨lt_of_lt_of_le (by positivity) (negative_proper_bounds hs hsq hn).1,
       (negative_proper_bounds hs hsq hn).2⟩
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_, ?_⟩
  · exact h.mono fun n hn => by linarith only [hn.2]
  · exact h.mono fun n hn => by linarith only [hn.1]
  · exact h.mono fun n hn => by linarith only [hn.1]

theorem negative_proper_limits {s q : ℕ} (hs : 0 < s) (hsq : s < q) :
    ∃ D : ℕ, 0 < D ∧ ∀ r : ℕ, ∃ L : ℚ, 0 ≤ L ∧ L ≤ 1 ∧
      Tendsto (fun m => Int.fract (negativeBlock s q (D*m+r))) atTop (𝓝 (L : ℝ)) :=
  periodic_limits_of_signed_error (negativePoly s q) (negativeBlock s q)
    (negative_proper_error hs hsq).1 (Or.inl (negative_proper_error hs hsq).2)

end Forberg
