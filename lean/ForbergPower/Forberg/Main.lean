import Forberg.Endpoints
import Forberg.BlockError
import Forberg.LocalError
import Forberg.Polynomial
import Forberg.Rounding

open Filter Polynomial
open scoped Topology

namespace Forberg

/-- The genuine power sum differs from a rational polynomial by a vanishing
error. On a tail the error is identically zero, strictly negative or strictly positive. -/
theorem forberg_approximation (p q : ℕ) (hq : 0 < q) :
    ∃ P : Polynomial ℚ,
      let e := fun n => blockSum p q n - ((P.eval (n:ℚ) : ℚ) : ℝ)
      Tendsto e atTop (𝓝 0) ∧
        ((∀ᶠ n in atTop, e n = 0) ∨ (∀ᶠ n in atTop, e n < 0) ∨
          (∀ᶠ n in atTop, 0 < e n)) := by
  by_cases hd : q ∣ p
  · obtain ⟨P,hP⟩ := integer_power_polynomial p q hq hd
    refine ⟨P, ?_⟩
    dsimp only
    simp only [hP,sub_self]
    exact ⟨tendsto_const_nhds, Or.inl (Eventually.of_forall fun _ => True.intro)⟩
  · obtain ⟨A, hb, hs⟩ := local_errors p q hq hd
    let e := fun k => rad q k ^ p - (anti p q A (k+1) - anti p q A k)
    obtain ⟨P,hP⟩ := endpoint_polynomial p q hq A
    have hs' : (∀ᶠ k in atTop, e k < 0) ∨ (∀ᶠ k in atTop, 0 ≤ e k) := by
      rcases hs with h|h|h
      · exact Or.inr (h.mono fun _ hz => hz.ge)
      · exact Or.inl h
      · exact Or.inr (h.mono fun _ hz => hz.le)
    have ht := (blockErrors e q hq hb hs').1
    have hsign := blockErrors_strict_or_zero e q hq hs
    have heq : (fun n => blockSum p q n - ((P.eval (n:ℚ) : ℚ) : ℝ)) =ᶠ[atTop]
      fun n => ∑ k ∈ Finset.Ico (n^q) ((n+1)^q), e k :=
      (eventually_ge_atTop 1).mono fun n hn => hP n hn
    refine ⟨P, ht.congr' heq.symm, ?_⟩
    rcases hsign with h|h|h
    · left; filter_upwards [heq,h] with n ha hb using ha.trans hb
    · right; left; filter_upwards [heq,h] with n ha hb using ha ▸ hb
    · right; right; filter_upwards [heq,h] with n ha hb using ha ▸ hb

/-- Forberg's periodic rational limits, with ordinary fractional parts in the real line. -/
theorem forberg_periodic (p q : ℕ) (hq : 0 < q) :
    ∃ D : ℕ, 0 < D ∧ ∀ r : ℕ, ∃ L : ℚ, 0 ≤ L ∧ L ≤ 1 ∧
      Tendsto (fun m => Int.fract (blockSum p q (D*m+r))) atTop (𝓝 (L:ℝ)) := by
  obtain ⟨P,ht,hs⟩ := forberg_approximation p q hq
  apply periodic_limits_of_signed_error P _ ht
  rcases hs with h|h|h
  · exact Or.inr (h.mono fun _ hz => hz.ge)
  · exact Or.inl h
  · exact Or.inr (h.mono fun _ hz => hz.le)

/-- All three choices of rounding are eventually rational polynomials on each
residue class. Nearest integer is expressed as floor after adding one half. -/
theorem forberg_rounding (p q : ℕ) (hq : 0 < q) :
    ∃ (P : Polynomial ℚ) (D : ℕ), 0 < D ∧ ∀ r : ℕ, ∃ a b c : ℚ, ∀ᶠ m in atTop,
      (⌊blockSum p q (D*m+r)⌋ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + a ∧
      (⌈blockSum p q (D*m+r)⌉ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + b ∧
      (⌊blockSum p q (D*m+r) + 1/2⌋ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c := by
  obtain ⟨P,ht,hs⟩ := forberg_approximation p q hq
  refine ⟨P, polynomial_rounding_of_error P _ ht ?_⟩
  rcases hs with h|h|h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end Forberg
