import Forberg.Recurrence
import Forberg.Growth

open Filter

namespace Forberg

/-- For q ≥ 2 the common annihilator of the three rounded sequences may be
taken to be (E^D − 1)^(p+q), where E shifts the index by one. -/
theorem forberg_recurrence_order (p q : ℕ) (hq : 2 ≤ q) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      recurrenceAt (fun i => ⌊blockSum p q i⌋) D (p+q) n ∧
      recurrenceAt (fun i => ⌈blockSum p q i⌉) D (p+q) n ∧
      recurrenceAt (fun i => ⌊blockSum p q i + 1/2⌋) D (p+q) n := by
  obtain ⟨P,ht,hs⟩ := forberg_approximation p q (by omega)
  have hdeg := (approximation_degree p q hq P ht).1
  have horder : P.natDegree+1 = p+q := by omega
  obtain ⟨D,hD,h⟩ := polynomial_rounding_of_error P _ ht
    (hs.elim (fun h => Or.inr (Or.inr h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))))
  exact ⟨D,hD,horder ▸ rounded_recurrences _ P D hD h⟩

end Forberg
