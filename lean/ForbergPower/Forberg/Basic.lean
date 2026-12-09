import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Forberg

/-- The paper's open block, with the positive real interpretation of a rational power. -/
noncomputable def blockSum (p q n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ioo (n ^ q) ((n + 1) ^ q), (k : ℝ) ^ ((p : ℝ) / (q : ℝ))

theorem sum_differences (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k+1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring

theorem open_sum_trapezoids (f : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    ∑ k ∈ Finset.Ico a b, ((f k + f (k+1))/2) =
      (∑ k ∈ Finset.Ioo a b, f k) + (f a + f b)/2 := by
  have he : Finset.Ico a b = insert a (Finset.Ioo a b) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]
    omega
  have hh : ∑ k ∈ Finset.Ico a b, f k = f a + ∑ k ∈ Finset.Ioo a b, f k := by
    rw [he, Finset.sum_insert (by simp)]
  calc
    _ = ∑ k ∈ Finset.Ico a b, (f k + (f (k+1) - f k)/2) := by
      apply Finset.sum_congr rfl
      intro k _; ring
    _ = _ := by
      simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_differences f hab.le, hh]
      ring

end Forberg
