import Forberg.FiveHalves
import Mathlib.Data.Nat.ModEq

namespace Forberg
open Filter
open scoped Topology

private def v (n : ℕ) := 16*n^6 + 40*n^5 + 60*n^4 + 40*n^3 + 13*n^2 + n
private def numerator (n : ℕ) := 21*v n + 167

/-- Numerators of the limiting fractions, with common denominator 168. -/
def fiveResidue (n : ℕ) := numerator n % 168

theorem five_table : (List.range 8).map fiveResidue = [167,41,125,83,83,125,41,167] := by
  decide

theorem five_residue_class (m r : ℕ) : fiveResidue (8*m+r) = fiveResidue r := by
  have h : 8*m+r ≡ r [MOD 8] := Nat.ModEq.self_mul_add
  have hv : v (8*m+r) ≡ v r [MOD 8] :=
    ((((((h.pow 6).mul_left 16).add ((h.pow 5).mul_left 40)).add
       ((h.pow 4).mul_left 60)).add ((h.pow 3).mul_left 40)).add
       ((h.pow 2).mul_left 13)).add h
  exact (hv.mul_left' 21).add_right 167

/-- Eight is the least positive period of the table of limits. -/
theorem five_least_period :
    (∀ n, fiveResidue (n+8) = fiveResidue n) ∧
    ∀ t : ℕ, 0 < t → t < 8 → ¬ (∀ n, fiveResidue (n+t) = fiveResidue n) := by
  constructor
  · intro n
    simpa [Nat.add_comm] using five_residue_class 1 n
  · intro t ht h8 hall
    have h0 := hall 0
    have h1 := hall 1
    have hall8 : ∀ i : Fin 8, 0 < i.val →
        fiveResidue i.val ≠ fiveResidue 0 ∨ fiveResidue (1+i.val) ≠ fiveResidue 1 := by decide
    simpa using (hall8 ⟨t,h8⟩ ht).elim (fun h => h (by simpa using h0)) (fun h => h h1)

private def whole (n : ℕ) : ℤ := (numerator n / 168 : ℕ) - (1 : ℤ)

private theorem poly_split (n : ℕ) :
    fivePoly n = (whole n : ℝ) + (fiveResidue n : ℝ)/168 := by
  have h : (fiveResidue n:ℝ) + 168 * ((numerator n / 168 : ℕ):ℝ) = (numerator n : ℝ) := by
    exact_mod_cast Nat.mod_add_div (numerator n) 168
  simp only [numerator, v, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  simp only [fivePoly, whole, numerator, v, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  linarith only [h]

private theorem tiny (n : ℕ) (hn : 0 < n) : blockSum 5 2 n - fivePoly n < 1/168 := by
  have hR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 168 < 192*(n:ℝ)*((n:ℝ)+1) := by nlinarith [sq_nonneg (n:ℝ)]
  exact (five_bounds n hn).2.trans_lt (one_div_lt_one_div_of_lt (by norm_num) hd)

private theorem sum_split (n : ℕ) : blockSum 5 2 n = (whole n:ℝ) +
    ((fiveResidue n:ℝ)/168 + (blockSum 5 2 n - fivePoly n)) := by linarith [poly_split n]

private theorem residue_bounds (n : ℕ) : 0 ≤ (fiveResidue n:ℝ) ∧ (fiveResidue n:ℝ) ≤ 167 := by
  refine ⟨by positivity, ?_⟩
  have h := Nat.mod_lt (numerator n) (by decide : 0 < 168)
  exact_mod_cast (show fiveResidue n ≤ 167 by unfold fiveResidue; omega)

private theorem range_small (n : ℕ) (hn : 0 < n) :
    0 ≤ (fiveResidue n:ℝ)/168 + (blockSum 5 2 n-fivePoly n) ∧
    (fiveResidue n:ℝ)/168 + (blockSum 5 2 n-fivePoly n) < 1 := by
  have hb := residue_bounds n
  have h := (five_bounds n hn).1
  have h' := tiny n hn
  constructor <;> linarith

theorem five_exact_floor (n : ℕ) (hn : 0 < n) :
    ⌊blockSum 5 2 n⌋ = ⌊fivePoly n⌋ := by
  have h := range_small n hn
  have hb := residue_bounds n
  conv_lhs => rw [sum_split n]
  conv_rhs => rw [poly_split n]
  simp only [Int.floor_intCast_add]
  rw [Int.floor_eq_zero_iff.mpr h,Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩]

theorem five_error_zero : Tendsto (fun n => blockSum 5 2 n-fivePoly n) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ tendsto_one_div_add_atTop_nhds_zero_nat
  · filter_upwards [eventually_ge_atTop 1] with n hn using (five_bounds n hn).1.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine (five_bounds n hn).2.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
    calc
      (n:ℝ)+1 = 1*((n:ℝ)+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 192*(n:ℝ)) (by positivity)

/-- This is a limit of ordinary fractional parts of the actual open-block power sums. -/
theorem five_limit (r : ℕ) : Tendsto (fun m => Int.fract (blockSum 5 2 (8*m+r)))
    atTop (𝓝 ((fiveResidue r:ℝ)/168)) := by
  have htop : Tendsto (fun m : ℕ => 8*m+r) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    exact Eventually.of_forall (fun m => by dsimp; omega)
  have hlim := tendsto_const_nhds (x := (fiveResidue r:ℝ)/168) |>.add (five_error_zero.comp htop)
  rw [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  dsimp [Function.comp_def]
  conv_rhs => rw [sum_split (8*m+r)]
  rw [Int.fract_intCast_add, Int.fract_eq_self.mpr (range_small _ (by omega)),
    five_residue_class]

end Forberg
