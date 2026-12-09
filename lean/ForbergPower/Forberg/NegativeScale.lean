import Forberg.Negative

open Filter Topology Finset

namespace Forberg

private noncomputable def countScale (q n : ℕ) : ℝ :=
  ((Finset.Ioo (n^q) ((n+1)^q)).card:ℝ) * n / (n:ℝ)^q

private theorem countScale_tendsto (q : ℕ) (hq : 2 ≤ q) :
    Tendsto (countScale q) atTop (𝓝 (q:ℝ)) := by
  have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)+1) atTop (𝓝 1) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add (tendsto_const_nhds (x := (1:ℝ)))
  have hpieces (i : ℕ) : Tendsto (fun n : ℕ => (1/(n:ℝ)+1)^i) atTop (𝓝 1) := by
    simpa using ht.pow i
  have hsum : Tendsto (fun n : ℕ => ∑ i ∈ range q, (1/(n:ℝ)+1)^i) atTop (𝓝 (q:ℝ)) := by
    simpa using (tendsto_finset_sum (range q) (fun i _ => hpieces i))
  have htiny : Tendsto (fun n : ℕ => (1/(n:ℝ))^(q-1)) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : q-1 ≠ 0)] using tendsto_one_div_atTop_nhds_zero_nat.pow (q-1)
  have hcomb := hsum.sub htiny
  rw [sub_zero] at hcomb
  apply hcomb.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq0 : q ≠ 0 := by omega
  have hab : n^q < (n+1)^q := Nat.pow_lt_pow_left (Nat.lt_succ_self n) hq0
  have hcard : ((Finset.Ioo (n^q) ((n+1)^q)).card:ℝ) = ((n:ℝ)+1)^q - (n:ℝ)^q - 1 := by
    rw [Nat.card_Ioo, Nat.cast_sub (by omega), Nat.cast_sub hab.le]
    push_cast; ring
  have hgeom := geom_sum_mul_add (1/(n:ℝ)) q
  have hh : (1/(n:ℝ)+1)^q = ((n:ℝ)+1)^q/(n:ℝ)^q := by
    rw [show 1/(n:ℝ)+1 = ((n:ℝ)+1)/n by field_simp; ring, div_pow]
  rw [hh] at hgeom
  have hnq : (n:ℝ)^(q-1)*(n:ℝ) = (n:ℝ)^q := by
    rw [← pow_succ, show q-1+1=q by omega]
  change _ = countScale q n
  rw [countScale,hcard]
  have hsmall : (1/(n:ℝ))^(q-1) = (n:ℝ)/(n:ℝ)^q := by
    rw [div_pow,one_pow,← hnq]
    field_simp
  have hbig : (∑ i ∈ range q, (1/(n:ℝ)+1)^i) =
      (((n:ℝ)+1)^q/(n:ℝ)^q - 1)*n := by
    rw [← eq_sub_of_add_eq hgeom, mul_assoc, one_div_mul_cancel (by positivity), mul_one]
  rw [hbig,hsmall]
  field_simp

private theorem negative_sandwich (s q n : ℕ) (hq : 0 < q) (hn : 0 < n) :
    let N := ((Finset.Ioo (n^q) ((n+1)^q)).card:ℝ)
    N / ((n:ℝ)+1)^s ≤ negativeBlock s q n ∧ negativeBlock s q n ≤ N/(n:ℝ)^s := by
  dsimp only
  let f := fun x : ℝ => x ^ (-((s:ℝ)/q))
  have hfa : f (n^q:ℕ) = 1/(n:ℝ)^s := by
    simp only [f, Real.rpow_neg (Nat.cast_nonneg _), pow_endpoint n s q hq, one_div]
  have hfb : f ((n+1)^q:ℕ) = 1/((n:ℝ)+1)^s := by
    simp only [f, Real.rpow_neg (Nat.cast_nonneg _), pow_endpoint (n+1) s q hq, one_div,
      Nat.cast_succ]
  have he : -((s:ℝ)/q) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hpos : (0:ℝ) < (n^q:ℕ) := by exact_mod_cast pow_pos hn q
  let I := Finset.Ioo (n^q) ((n+1)^q)
  have hterm (k : ℕ) (hk : k ∈ I) : f ((n+1)^q:ℕ) ≤ f k ∧ f k ≤ f (n^q:ℕ) := by
    have hlo : ((n^q:ℕ):ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ioo.mp hk).1.le
    have hhi : (k:ℝ) ≤ ((n+1)^q:ℕ) := by exact_mod_cast (Finset.mem_Ioo.mp hk).2.le
    exact ⟨Real.rpow_le_rpow_of_nonpos (hpos.trans_le hlo) hhi he,
      Real.rpow_le_rpow_of_nonpos hpos hlo he⟩
  have h₁ := Finset.sum_le_sum (s := I) (fun k hk => (hterm k hk).1)
  have h₂ := Finset.sum_le_sum (s := I) (fun k hk => (hterm k hk).2)
  simpa only [hfa,hfb,Finset.sum_const,nsmul_eq_mul,mul_one_div,negativeBlock,I,f] using And.intro h₁ h₂

/-- The leading term in the rapidly decaying case (numerator -s, with s ≥ q). -/
theorem negative_large_leading_term {s q : ℕ} (hq : 2 ≤ q) (hs : q ≤ s) :
    Tendsto (fun n : ℕ => (n:ℝ)^(s+1-q) * negativeBlock s q n) atTop (𝓝 (q:ℝ)) := by
  have hq' : 0 < q := by omega
  have hweight := countScale_tendsto q hq
  have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)+1) atTop (𝓝 1) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add (tendsto_const_nhds (x := (1:ℝ)))
  have hratio : Tendsto (fun n : ℕ => ((1/(n:ℝ)+1)⁻¹)^s) atTop (𝓝 1) := by
    simpa using (ht.inv₀ (by norm_num)).pow s
  have hlo := hweight.mul hratio
  rw [mul_one] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hweight
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
    have hnp : (0:ℝ) < (n:ℝ)+1 := by positivity
    have he : (n:ℝ)^(s+1-q) * (n:ℝ)^q = (n:ℝ)^s*(n:ℝ) := by
      rw [← pow_add, show s+1-q+q=s+1 by omega, pow_succ]
    obtain ⟨hl,hu⟩ := negative_sandwich s q n hq' hn
  · have hid : (1/(n:ℝ)+1)⁻¹ = (n:ℝ)/((n:ℝ)+1) := by
      rw [show 1/(n:ℝ)+1 = ((n:ℝ)+1)/n by field_simp; ring, inv_div]
    rw [hid, countScale, div_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ)^(s+1-q)))
    apply le_of_eq
    field_simp
    linear_combination -((Finset.Ioo (n^q) ((n+1)^q)).card : ℝ)*he
  · rw [countScale]
    apply le_trans (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n:ℝ)^(s+1-q))) _
    apply le_of_eq
    field_simp
    linear_combination ((Finset.Ioo (n^q) ((n+1)^q)).card : ℝ)*he

end Forberg
