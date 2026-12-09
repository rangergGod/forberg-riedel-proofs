import Forberg.Main
import Forberg.Negative

open Filter
open scoped Topology

namespace Forberg

/-- An integer numerator also allows zero and negative rational exponents. -/
noncomputable def signedBlock (p : ℤ) (q n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ioo (n^q) ((n+1)^q), (k:ℝ)^((p:ℝ)/(q:ℝ))

/-- The fractional-part assertion, with all integer numerators and all positive denominators. -/
theorem forberg_signed_periodic (p : ℤ) (q : ℕ) (hq : 0 < q) :
    ∃ D : ℕ, 0 < D ∧ ∀ r : ℕ, ∃ L : ℚ, 0 ≤ L ∧ L ≤ 1 ∧
      Tendsto (fun m => Int.fract (signedBlock p q (D*m+r))) atTop (𝓝 (L:ℝ)) := by
  cases p with
  | ofNat p =>
    simpa [signedBlock,blockSum] using forberg_periodic p q hq
  | negSucc j =>
    have he (n : ℕ) : signedBlock (.negSucc j) q n = negativeBlock (j+1) q n := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      push_cast
      ring
    simp only [he]
    by_cases h : j+1 < q
    · exact negative_proper_limits (Nat.succ_pos j) h
    · refine ⟨1,by decide,fun r => ⟨0,by norm_num,by norm_num,?_⟩⟩
      simpa using (negative_large_fract hq (le_of_not_gt h)).comp
        (progression_tendsto (D := 1) (by decide) r)

end Forberg
