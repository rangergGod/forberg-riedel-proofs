import Shape
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace RiedelCycles.Profile

/-- Coordinate i counts cycles of length i+1. A size-n permutation has at most n cycles. -/
abbrev Vec (n : ℕ) := Fin n → Fin (n+1)

def cycles {n : ℕ} (v : Vec n) : ℕ := ∑ i, (v i).val

def lengths {n : ℕ} (v : Vec n) : List ℕ :=
  (List.finRange n).flatMap fun i => List.replicate (v i).val (i.val+1)

def largest {n : ℕ} (v : Vec n) : ℕ := (lengths v).foldr max 0

/-- The weight is the number of labelled permutations of this cycle profile divided by n!. -/
noncomputable def weight {n : ℕ} (v : Vec n) : ℝ :=
  ∏ i, ((((i.val+1 : ℕ) : ℝ) ^ (v i).val) * (((v i).val.factorial : ℕ) : ℝ))⁻¹

noncomputable def good (n : ℕ) : Finset (Vec n) := by
  classical
  exact Finset.univ.filter fun v => (lengths v).sum = n ∧ Gapless (lengths v) (largest v)

noncomputable def mass (n : ℕ) : ℝ := ∑ v ∈ good n, weight v

noncomputable def mean (n : ℕ) (f : Vec n → ℝ) : ℝ :=
  ∑ v ∈ good n, (weight v / mass n) * f v

end RiedelCycles.Profile
