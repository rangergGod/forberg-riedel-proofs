import Forberg.Main
import Forberg.Denominator

open Filter Topology Polynomial

namespace Forberg

/-- A single rational polynomial approximates the actual open-interval power sums.
For every positive common coefficient denominator, on every residue class the ordinary
fractional parts converge and floor, ceiling and half-up rounding eventually agree with
this very polynomial plus constants. -/
theorem forberg_any_denominator (p q : ℕ) (hq : 0 < q) :
    ∃ P : Polynomial ℚ,
      Tendsto (fun n => blockSum p q n - ((P.eval (n:ℚ):ℚ):ℝ)) atTop (𝓝 0) ∧
      ∀ D : ℕ, 0 < D → (∀ j, (P.coeff j).den ∣ D) → ∀ r : ℕ,
        ∃ L a b c : ℚ, 0 ≤ L ∧ L ≤ 1 ∧
          Tendsto (fun m => Int.fract (blockSum p q (D*m+r))) atTop (𝓝 (L:ℝ)) ∧
          ∀ᶠ m in atTop,
            (⌊blockSum p q (D*m+r)⌋ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + a ∧
            (⌈blockSum p q (D*m+r)⌉ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + b ∧
            (⌊blockSum p q (D*m+r) + 1/2⌋ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c := by
  obtain ⟨P,ht,hs⟩ := forberg_approximation p q hq
  refine ⟨P,ht,fun D hD hd r => ?_⟩
  have hs₁ : (∀ᶠ n in atTop, blockSum p q n - ((P.eval (n:ℚ):ℚ):ℝ) < 0) ∨
      (∀ᶠ n in atTop, 0 ≤ blockSum p q n - ((P.eval (n:ℚ):ℚ):ℝ)) := by
    rcases hs with h|h|h
    · exact Or.inr (h.mono fun _ hi => hi.ge)
    · exact Or.inl h
    · exact Or.inr (h.mono fun _ hi => hi.le)
  obtain ⟨L,hL,hL',hlt⟩ := limits_of_common_denominator P _ ht hs₁ hD hd r
  have hs₂ := hs.elim (fun h => Or.inr (Or.inr h))
    (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h)))
  obtain ⟨a,b,c,hr⟩ := rounding_of_period_and_signed_error P _ ht hs₂ hD
    (polynomial_period_of_common_denominator P D hd) r
  exact ⟨L,a,b,c,hL,hL',hlt,hr⟩

end Forberg
