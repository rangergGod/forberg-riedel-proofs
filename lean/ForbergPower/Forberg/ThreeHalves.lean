import Forberg.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter Finset
open scoped Topology
namespace Forberg

noncomputable def threePoly (n : ℕ) : ℝ :=
  2*(n:ℝ)^4 + 3*(n:ℝ)^3 + (5*(n:ℝ)^2+n)/2 + 1/40

private noncomputable def sroot (k : ℕ) : ℝ := Real.sqrt k
private noncomputable def jump (k : ℕ) : ℝ := sroot (k+1)-sroot k
private noncomputable def tprim (k : ℕ) : ℝ := 2/5*(sroot k)^5 + (sroot k)/8

private theorem sroot_sq (n : ℕ) : sroot (n^2) = (n:ℝ) := by
  simp [sroot, Real.sqrt_sq, Nat.cast_nonneg]

private theorem jump_pos (k : ℕ) : 0 < jump k :=
  sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast Nat.lt_succ_self k))

private theorem sroots_step (k : ℕ) : (sroot (k+1))^2-(sroot k)^2=1 := by
  dsimp [sroot]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast
  ring

private theorem three_cell (k : ℕ) :
    tprim (k+1) - tprim k - ((sroot k)^3+(sroot (k+1))^3)/2 = (jump k)^5/40 := by
  let a := sroot k
  let b := sroot (k+1)
  have hs : b^2-a^2=1 := sroots_step k
  change (2/5*b^5+b/8) - (2/5*a^5+a/8) - (a^3+b^3)/2 = (b-a)^5/40
  calc
    _ = 2/5*(b^5-a^5) - (a^3+b^3)*(b^2-a^2)/2 + (b-a)*(b^2-a^2)^2/8 := by rw [hs]; ring
    _ = _ := by ring

private theorem three_cells (n : ℕ) :
    threePoly n - blockSum 3 2 n = ∑ k ∈ Ico (n^2) ((n+1)^2), (jump k)^5/40 := by
  have hab : n^2 < (n+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) two_ne_zero
  have hb : blockSum 3 2 n = ∑ k ∈ Ioo (n^2) ((n+1)^2), (sroot k)^3 := by
    unfold blockSum
    apply sum_congr rfl
    intro k _
    rw [sroot, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
    congr 1; norm_num
  simp_rw [← three_cell]
  rw [sum_sub_distrib, sum_differences _ hab.le, open_sum_trapezoids (fun k => (sroot k)^3) hab, hb]
  simp only [tprim, sroot_sq, Nat.cast_add, Nat.cast_one, threePoly]
  ring

/-- The two-sided bound also pins down the first omitted asymptotic coefficient. -/
theorem three_bounds (n : ℕ) (hn : 0 < n) :
    1/(640*((n:ℝ)+1)^4) ≤ threePoly n - blockSum 3 2 n ∧
    threePoly n - blockSum 3 2 n ≤ 1/(640*(n:ℝ)^4) := by
  have hab : n^2 < (n+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) two_ne_zero
  have hsum : ∑ k ∈ Ico (n^2) ((n+1)^2), jump k = 1 := by
    unfold jump
    rw [sum_differences _ hab.le, sroot_sq, sroot_sq]
    push_cast; ring
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc (k : ℕ) (hk : k ∈ Ico (n^2) ((n+1)^2)) :
      1 ≤ 2*((n:ℝ)+1)*jump k ∧ 2*(n:ℝ)*jump k ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
    have hl : (n:ℝ) ≤ sroot k := by
      rw [← sroot_sq n]
      exact Real.sqrt_le_sqrt (by exact_mod_cast h₁)
    have hu : sroot (k+1) ≤ (n:ℝ)+1 := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← sroot_sq (n+1)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show k+1 ≤ (n+1)^2 by omega))
    have hgap := jump_pos k
    have hlt : sroot k < sroot (k+1) := sub_pos.mp hgap
    have hone : (sroot (k+1)+sroot k)*jump k=1 := by
      dsimp [jump]; nlinarith only [sroots_step k]
    constructor
    · rw [← hone]
      exact mul_le_mul_of_nonneg_right (by linarith) hgap.le
    · rw [← hone]
      exact mul_le_mul_of_nonneg_right (by linarith) hgap.le
  rw [three_cells]
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 640*((n:ℝ)+1)^4)).2
    rw [sum_mul]
    conv_lhs => rw [← hsum]
    apply sum_le_sum
    intro k hk
    have hj := jump_pos k
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (hc k hk).1 4
    nlinarith only [mul_le_mul_of_nonneg_right hpow hj.le]
  · apply (le_div_iff₀ (by positivity : 0 < 640*(n:ℝ)^4)).2
    rw [sum_mul, ← hsum]
    apply sum_le_sum
    intro k hk
    have hj := jump_pos k
    have hpow := pow_le_pow_left₀ (by positivity) (hc k hk).2 4
    nlinarith only [mul_le_mul_of_nonneg_right hpow hj.le]

private def threeWhole (n : ℕ) : ℤ :=
  2*(n:ℤ)^4 + 3*(n:ℤ)^3 + 2*(n:ℤ)^2 + (↑(n*(n+1)/2 : ℕ) : ℤ)

private theorem three_split (n : ℕ) : threePoly n = (threeWhole n : ℝ) + 1/40 := by
  have hd := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)
  have ht : (↑(n*(n+1)/2 : ℕ):ℝ) * 2 = (n:ℝ)*(n+1) := by exact_mod_cast hd
  simp only [threePoly, threeWhole, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_natCast]
  linarith only [ht]

/-- Effective version of the paper's first error term, with an explicit O(n⁻⁵) bound. -/
theorem three_first_error (n : ℕ) (hn : 0 < n) :
    0 ≤ blockSum 3 2 n - threePoly n + 1/(640*(n:ℝ)^4) ∧
    blockSum 3 2 n - threePoly n + 1/(640*(n:ℝ)^4) ≤ 1/(160*(n:ℝ)^5) := by
  have h := three_bounds n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hrat : 1/(640*(n:ℝ)^4) - 1/(640*((n:ℝ)+1)^4) ≤ 1/(160*(n:ℝ)^5) := by
    field_simp
    nlinarith only [show 0 ≤ 10*(n:ℝ)^3+20*(n:ℝ)^2+15*n+4 by positivity]
  constructor <;> linarith [h.1,h.2]

theorem three_exact_floor (n : ℕ) (hn : 0 < n) :
    ⌊blockSum 3 2 n⌋ = ⌊threePoly n⌋ := by
  have h := three_bounds n hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hden : (640:ℝ) ≤ 640*(n:ℝ)^4 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h₁ 4]
  have hub := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 640) hden
  have hpos : 0 < 1/(640*((n:ℝ)+1)^4) := by positivity
  rw [three_split] at *
  have hreal : ⌊blockSum 3 2 n⌋ = threeWhole n := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith [h.1,h.2]
  rw [hreal, Int.floor_intCast_add]
  norm_num

theorem three_fractional_limit :
    Tendsto (fun n : ℕ => Int.fract (blockSum 3 2 n)) atTop (𝓝 (1/40:ℝ)) := by
  have hboth : ∀ᶠ n : ℕ in atTop, 1/40 - 1/(n:ℝ) ≤ Int.fract (blockSum 3 2 n) ∧
      Int.fract (blockSum 3 2 n) ≤ 1/40 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := three_bounds n hn
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < 1/(640*((n:ℝ)+1)^4) := by positivity
    have hden : (n:ℝ) ≤ 640*(n:ℝ)^4 := by
      nlinarith only [le_self_pow₀ h₁ (by decide : (4:ℕ)≠0), pow_nonneg (by positivity : (0:ℝ)≤n) 4]
    have hub := one_div_le_one_div_of_le (by exact_mod_cast hn : (0:ℝ)<n) hden
    rw [Int.fract, three_exact_floor n hn, three_split, Int.floor_intCast_add]
    rw [show ⌊(1/40:ℝ)⌋ = 0 by norm_num, add_zero]
    rw [three_split] at h
    constructor <;> linarith [h.1,h.2]
  have hl : Tendsto (fun n : ℕ => 1/40-1/(n:ℝ)) atTop (𝓝 (1/40:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/40:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hboth.mono fun _ h => h.1) (hboth.mono fun _ h => h.2)

end Forberg
