import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! A fixed sign and a harmonic majorant for the error on each unit step
give a fixed sign and a vanishing error on each complete power block. -/

open Filter
open scoped Topology

namespace Forberg

theorem blockErrors (e : ℕ → ℝ) (q : ℕ) (hq : 0 < q)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, |e k| ≤ C / (k:ℝ))
    (hsign : (∀ᶠ k in atTop, e k < 0) ∨ (∀ᶠ k in atTop, 0 ≤ e k)) :
    Tendsto (fun n => ∑ k ∈ Finset.Ico (n^q) ((n+1)^q), e k) atTop (𝓝 0) ∧
      ((∀ᶠ n in atTop, (∑ k ∈ Finset.Ico (n^q) ((n+1)^q), e k) < 0) ∨
       (∀ᶠ n in atTop, 0 ≤ ∑ k ∈ Finset.Ico (n^q) ((n+1)^q), e k)) := by
  obtain ⟨C,hC,hB⟩ := hbound
  have uniform {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P k) :
      ∀ᶠ n in atTop, ∀ k ∈ Finset.Ico (n^q) ((n+1)^q), P k := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hn1 k hk
    exact hN k ((hn.trans (le_self_pow₀ hn1 hq.ne')).trans (Finset.mem_Ico.mp hk).1)
  have hcard (n : ℕ) : n ^ q < (n+1)^q := Nat.pow_lt_pow_left (Nat.lt_succ_self n) hq.ne'
  constructor
  · apply squeeze_zero_norm' (a := fun n : ℕ => C * ((1 + 1/(n:ℝ))^q-1))
    · filter_upwards [uniform hB,eventually_ge_atTop 1] with n hn hn1
      have hp : (0:ℝ)<n := by exact_mod_cast hn1
      rw [Real.norm_eq_abs]
      calc
        _ ≤ ∑ k ∈ Finset.Ico (n^q) ((n+1)^q), |e k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Ico (n^q) ((n+1)^q), C / (n:ℝ)^q := by
          apply Finset.sum_le_sum
          intro k hk
          exact (hn k hk).trans (div_le_div_of_nonneg_left hC (pow_pos hp q)
            (by exact_mod_cast (Finset.mem_Ico.mp hk).1))
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (hcard n).le]
          push_cast
          rw [show (1:ℝ)+1/n = ((n:ℝ)+1)/n by field_simp,div_pow]
          field_simp
    · have H := (((tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_atTop_nhds_zero_nat).pow q).sub
        (tendsto_const_nhds (x := (1:ℝ)))
      simpa using (H.const_mul C)
  · rcases hsign with h | h
    · left
      filter_upwards [uniform h] with n hn
      exact Finset.sum_neg hn (Finset.nonempty_Ico.mpr (hcard n))
    · right
      filter_upwards [uniform h] with n hn
      exact Finset.sum_nonneg hn

/-- The nonempty integer block preserves each of the three eventual signs
separately, including identically zero. -/
theorem blockErrors_strict_or_zero (e : ℕ → ℝ) (q : ℕ) (hq : 0 < q)
    (hsign : (∀ᶠ k in atTop, e k = 0) ∨
             (∀ᶠ k in atTop, e k < 0) ∨ (∀ᶠ k in atTop, 0 < e k)) :
    (∀ᶠ n in atTop, (∑ k ∈ Finset.Ico (n^q) ((n+1)^q), e k) = 0) ∨
    (∀ᶠ n in atTop, (∑ k ∈ Finset.Ico (n^q) ((n+1)^q), e k) < 0) ∨
    (∀ᶠ n in atTop, 0 < ∑ k ∈ Finset.Ico (n^q) ((n+1)^q), e k) := by
  have uniform {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P k) :
      ∀ᶠ n in atTop, ∀ k ∈ Finset.Ico (n^q) ((n+1)^q), P k := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hn1 k hk
    exact hN k ((hn.trans (le_self_pow₀ hn1 hq.ne')).trans (Finset.mem_Ico.mp hk).1)
  have hnonempty (n : ℕ) : (Finset.Ico (n^q) ((n+1)^q)).Nonempty :=
    Finset.nonempty_Ico.mpr (Nat.pow_lt_pow_left (Nat.lt_succ_self n) hq.ne')
  rcases hsign with h | h | h
  · left
    filter_upwards [uniform h] with n hn using Finset.sum_eq_zero hn
  · right; left
    filter_upwards [uniform h] with n hn using Finset.sum_neg hn (hnonempty n)
  · right; right
    filter_upwards [uniform h] with n hn using Finset.sum_pos hn (hnonempty n)

end Forberg
