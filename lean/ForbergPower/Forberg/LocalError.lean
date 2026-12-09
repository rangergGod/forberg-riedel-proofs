import Forberg.Radical
import Forberg.Primitive
import Forberg.Germ

namespace Forberg
open Finset Polynomial Filter
open scoped Topology

private theorem scaled_monomial (y s u z : ℝ) (q j d N : ℕ) (hn : N=q*j+d)
    (hu : y^q*u=1) (hz : s*y=z) :
    y^N*(u^j*(s^d-1)) = z^d-y^d := by
  have h1 : (y^q)^j*u^j=1 := by rw [← mul_pow,hu]; simp
  have h2 : s^d*y^d=z^d := by rw [← mul_pow,hz]
  rw [hn,pow_add,pow_mul]
  calc
    _ = ((y^q)^j*u^j)*(s^d*y^d-y^d) := by ring
    _ = _ := by rw [h1,h2,one_mul]

private theorem cell_evaluation (p q : ℕ) (A : ℕ → ℚ) (R : ℚ[X])
    (identity : (∑ j ∈ range (p/q+2), C (A j) * (powerIncrement q)^j *
        powerIncrement (p+q-j*q)) - powerIncrement q = X^(p/q+3)*R)
    (hq : 0 < q) (k : ℕ) (hk : 0 < k) :
    rad q k ^ p - (anti p q A (k+1)-anti p q A k) =
      (rad q k ^ (p+q) * stepRatio q k ^ (p/q+3)) *
        ((-R).eval₂ (Rat.castHom ℝ) (stepRatio q k)) := by
  let y := rad q k
  let t := stepRatio q k
  let u := (1+t)^q-1
  let z := rad q (k+1)
  have hu : y^q*u=1 := by
    dsimp [y,u,t]; rw [rad_pow _ _ hq,mul_comm]; exact step_relation _ _ hq hk
  have hz : (1+t)*y=z := step_mul q k hk
  have hui : y^(p+q)*u=y^p := by rw [pow_add,mul_assoc,hu,mul_one]
  let ev := eval₂RingHom (Rat.castHom ℝ) t
  have he := congrArg (fun Q : ℚ[X] => ev Q) identity
  have einc (v : ℕ) : ev (powerIncrement v) = (1+t)^v-1 := by
    simp only [powerIncrement,map_sub,map_pow,map_add,map_one]
    rw [show ev X = t by simp [ev]]
  simp only [map_sub,map_sum,map_mul,map_pow,einc] at he
  have ec (a : ℚ) : ev (C a) = (a:ℝ) := by simp [ev]
  have ex : ev X = t := by simp [ev]
  simp only [ec,ex] at he
  change (∑ j ∈ range _, (A j:ℝ)*u^j*((1+t)^(p+q-j*q)-1)) - u =
    t^(p/q+3) * ev R at he
  have hj (j : ℕ) (hj : j∈range (p/q+2)) :
      y^(p+q)*(u^j*((1+t)^(p+q-j*q)-1)) = z^(p+q-j*q)-y^(p+q-j*q) := by
    have hle : j ≤ p/q+1 := by simpa [Nat.lt_succ_iff] using (mem_range.mp hj)
    have hmult := Nat.mul_le_mul_right q hle
    have hdiv := Nat.div_mul_le_self p q
    simp only [Nat.add_mul,one_mul] at hmult
    apply scaled_monomial _ _ _ _ q j _ _ _ hu hz
    rw [Nat.mul_comm q j]; omega
  have hsum : y^(p+q)*(∑ j ∈ range (p/q+2), (A j:ℝ)*u^j*((1+t)^(p+q-j*q)-1)) =
      anti p q A (k+1) - anti p q A k := by
    rw [mul_sum, anti, anti, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j h
    calc
      _ = (A j:ℝ)*(y^(p+q)*(u^j*((1+t)^(p+q-j*q)-1))) := by ring
      _ = _ := by rw [hj j h]; dsimp [z,y]; ring
  have he' := congrArg (fun v : ℝ => y^(p+q)*v) he
  dsimp only at he'
  rw [mul_sub,hsum,hui] at he'
  change y^p - (anti p q A (k+1)-anti p q A k) =
    (y^(p+q)*t^(p/q+3)) * ev (-R)
  rw [map_neg]
  linarith only [he']

private theorem scale_bound (p q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    rad q k ^ (p+q) * stepRatio q k ^ (p/q+3) ≤ 1/(k:ℝ) := by
  let y := rad q k
  let t := stepRatio q k
  have hy := rad_pos q k hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hky : y^q=(k:ℝ) := rad_pow q k hq
  have hy1 : (1:ℝ) ≤ y := Real.one_le_rpow (by exact_mod_cast hk) (by positivity)
  have ht := step_bounds q k hq hk
  have hpower : t^(p/q+3) ≤ (1/(k:ℝ))^(p/q+3) :=
    pow_le_pow_left₀ ht.1.le ht.2 _
  have hexp : p+q+q ≤ q*(p/q+3) := by
    have hmod := Nat.mod_lt p hq
    have hd := Nat.mod_add_div p q
    rw [Nat.mul_add]; omega
  change y^(p+q)*t^(p/q+3) ≤ 1/(k:ℝ)
  calc
    _ ≤ y^(p+q)*(1/(k:ℝ))^(p/q+3) :=
      mul_le_mul_of_nonneg_left hpower (pow_nonneg hy.le _)
    _ ≤ _ := by
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      rw [← one_div]
      apply (div_le_div_iff₀ (pow_pos hk' _) hk').mpr
      rw [one_mul, ←hky, ←pow_add,←pow_mul]
      exact pow_le_pow_right₀ hy1 hexp

/-- The finite difference of the trial primitive has one sign eventually. Its
per-integer error is at most C/k. Both statements use the certified polynomial identity. -/
theorem local_errors (p q : ℕ) (hq : 0 < q) (hn : ¬ q ∣ p) :
    ∃ A : ℕ → ℚ,
      let e := fun k => rad q k ^ p - (anti p q A (k+1) - anti p q A k)
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, |e k| ≤ C / (k:ℝ)) ∧
      ((∀ᶠ k in atTop, e k = 0) ∨ (∀ᶠ k in atTop, e k < 0) ∨ (∀ᶠ k in atTop, 0 < e k)) := by
  obtain ⟨A,R,hR⟩ := primitive_identity p q hq hn
  refine ⟨A, ?_⟩
  dsimp only
  let g := fun t : ℝ => (-R).eval₂ (Rat.castHom ℝ) t
  have ht := step_zero q hq
  have hcont : Continuous g := by
    change Continuous (fun t : ℝ => Polynomial.aeval t (-R)); fun_prop
  have hg : Tendsto (fun k => |g (stepRatio q k)|) atTop (𝓝 |g 0|) :=
    (hcont.continuousAt.tendsto.comp ht).abs
  have han : AnalyticAt ℝ g 0 := (analyticAt_id (𝕜 := ℝ)).aeval_polynomial (-R)
  have hs := analytic_eventually_sign_along han (tendsto_nhdsWithin_iff.mpr
    ⟨ht, (eventually_ge_atTop 1).mono (fun k hk => (step_bounds q k hq hk).1)⟩)
  constructor
  · refine ⟨|g 0|+1, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hg.eventually_lt_const (show |g 0| < |g 0|+1 by linarith)] with k hk hb
    rw [cell_evaluation _ _ _ _ hR hq k hk, abs_mul,
      abs_of_nonneg (mul_nonneg (pow_nonneg (rad_pos _ _ hk).le _)
        (pow_nonneg (step_bounds _ _ hq hk).1.le _))]
    calc
      _ ≤ (1/(k:ℝ))*(|g 0|+1) :=
        mul_le_mul (scale_bound p q k hq hk) hb.le (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rcases hs with h | h | h
    · left
      filter_upwards [eventually_ge_atTop 1,h] with k hk hsign
      rw [cell_evaluation _ _ _ _ hR hq k hk]
      change g (stepRatio q k) = 0 at hsign
      change _ * g (stepRatio q k) = 0
      rw [hsign,mul_zero]
    · right; right
      filter_upwards [eventually_ge_atTop 1,h] with k hk hsign
      rw [cell_evaluation _ _ _ _ hR hq k hk]
      exact mul_pos (mul_pos (pow_pos (rad_pos _ _ hk) _)
        (pow_pos (step_bounds _ _ hq hk).1 _)) hsign
    · right; left
      filter_upwards [eventually_ge_atTop 1,h] with k hk hsign
      rw [cell_evaluation _ _ _ _ hR hq k hk]
      exact mul_neg_of_pos_of_neg (mul_pos (pow_pos (rad_pos _ _ hk) _)
        (pow_pos (step_bounds _ _ hq hk).1 _)) hsign

end Forberg
