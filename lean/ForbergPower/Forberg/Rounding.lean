import Forberg.Polynomial

open Filter Topology Polynomial

namespace Forberg

/-- A one-sided small perturbation of any fixed real number eventually has constant floor. -/
theorem eventually_constant_floor (u : ℝ) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0))
    (hs : (∀ᶠ n in atTop, t n < 0) ∨ (∀ᶠ n in atTop, 0 ≤ t n)) :
    ∃ d : ℤ, ∀ᶠ n in atTop, ⌊u + t n⌋ = d := by
  have hh : Tendsto (fun n => u + t n) atTop (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u) (f := atTop)).add ht
  have hupper := hh.eventually_lt_const (Int.lt_floor_add_one u)
  rcases eq_or_lt_of_le (Int.floor_le u) with hi | hi
  · rcases hs with hneg | hpos
    · refine ⟨⌊u⌋-1, ?_⟩
      have hl := hh.eventually_const_lt (show (⌊u⌋ : ℝ)-1 < u by linarith)
      filter_upwards [hl, hneg] with n hl hn
      apply Int.floor_eq_on_Ico
      constructor <;> push_cast <;> linarith
    · refine ⟨⌊u⌋, ?_⟩
      filter_upwards [hupper, hpos] with n hupper hn
      exact Int.floor_eq_on_Ico _ _ ⟨by linarith, hupper⟩
  · refine ⟨⌊u⌋, ?_⟩
    filter_upwards [hh.eventually_const_lt hi, hupper] with n hl hr
    exact Int.floor_eq_on_Ico _ _ ⟨hl.le,hr⟩

/-- The three rounded sequences are eventually a rational polynomial plus a
class-dependent constant on a common period. Nearest means floor of the argument plus half. -/
theorem rounding_of_period_and_signed_error (P : Polynomial ℚ) (x : ℕ → ℝ)
    (ht : Tendsto (fun n => x n - ((P.eval (n:ℚ):ℚ):ℝ)) atTop (𝓝 0))
    (hs : (∀ᶠ n in atTop, x n - ((P.eval (n:ℚ):ℚ):ℝ) < 0) ∨
          (∀ᶠ n in atTop, 0 < x n - ((P.eval (n:ℚ):ℚ):ℝ)) ∨
          (∀ᶠ n in atTop, x n - ((P.eval (n:ℚ):ℚ):ℝ) = 0))
    {D : ℕ} (hD : 0 < D) (hper : ∀ r m : ℕ, ∃ z : ℤ,
      P.eval ((D*m+r : ℕ) : ℚ) = P.eval (r : ℚ) + (z : ℚ)) :
    ∀ r : ℕ, ∃ c₁ c₂ c₃ : ℚ, ∀ᶠ m in atTop,
      (⌊x (D*m+r)⌋ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c₁ ∧
      (⌈x (D*m+r)⌉ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c₂ ∧
      (⌊x (D*m+r) + 1/2⌋ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c₃ := by
  intro r
  choose z hz using hper r
  let u : ℚ := P.eval (r : ℚ)
  let t : ℕ → ℝ := fun m => x (D*m+r) - ((P.eval ((D*m+r : ℕ) : ℚ) : ℚ) : ℝ)
  have he : Tendsto t atTop (𝓝 0) := ht.comp (progression_tendsto hD r)
  have hne : Tendsto (fun m => -t m) atTop (𝓝 0) := by simpa using he.neg
  have hs' : (∀ᶠ m in atTop, t m < 0) ∨ (∀ᶠ m in atTop, 0 < t m) ∨
      (∀ᶠ m in atTop, t m = 0) :=
    hs.imp (progression_tendsto hD r).eventually fun h =>
      h.imp (progression_tendsto hD r).eventually (progression_tendsto hD r).eventually
  have hA : (∀ᶠ m in atTop, t m < 0) ∨ ∀ᶠ m in atTop, 0 ≤ t m :=
    hs'.imp_right fun h => h.elim (fun hp => hp.mono fun _ hi => hi.le)
      (fun hz => hz.mono fun _ hi => hi.ge)
  have hB : (∀ᶠ m in atTop, -t m < 0) ∨ ∀ᶠ m in atTop, 0 ≤ -t m := by
    rcases hs' with hn | hp | hz
    · exact Or.inr (hn.mono fun _ hi => neg_nonneg.mpr hi.le)
    · exact Or.inl (hp.mono fun _ hi => neg_neg_of_pos hi)
    · exact Or.inr (hz.mono fun _ hi => by simp [hi])
  obtain ⟨a,ha⟩ := eventually_constant_floor (u : ℝ) he hA
  obtain ⟨b,hb⟩ := eventually_constant_floor (-(u : ℝ)) hne hB
  obtain ⟨c,hc⟩ := eventually_constant_floor ((u : ℝ)+1/2) he hA
  refine ⟨(a:ℚ)-u, -(b:ℚ)-u, (c:ℚ)-u, ?_⟩
  filter_upwards [ha,hb,hc] with m ha hb hc
  have hQ : P.eval ((D*m+r : ℕ) : ℚ) = u + (z m : ℚ) := hz m
  have hR : ((P.eval ((D*m+r:ℕ):ℚ):ℚ):ℝ) = (u:ℝ)+(z m : ℝ) := by exact_mod_cast hQ
  have hX : x (D*m+r) = (z m:ℝ) + ((u:ℝ) + t m) := by dsimp [t]; rw [hR]; ring
  have hY : -x (D*m+r) = ((-z m : ℤ):ℝ) + (-(u:ℝ) + -t m) := by rw [hX]; push_cast; ring
  have hZ : x (D*m+r) + 1/2 = (z m : ℝ) + ((u:ℝ) + 1/2 + t m) := by rw [hX]; ring
  have hCeil : ⌈x (D*m+r)⌉ = z m - b := by
    have h := Int.floor_neg (a := x (D*m+r))
    rw [hY, Int.floor_intCast_add, hb] at h
    omega
  rw [hCeil, hZ, hX, Int.floor_intCast_add, Int.floor_intCast_add, ha, hc, hQ]
  push_cast
  constructor
  · ring
  constructor <;> ring

/-- There is a common period for the three rounded sequences. -/
theorem polynomial_rounding_of_error (P : Polynomial ℚ) (x : ℕ → ℝ)
    (ht : Tendsto (fun n => x n - ((P.eval (n:ℚ):ℚ):ℝ)) atTop (𝓝 0))
    (hs : (∀ᶠ n in atTop, x n - ((P.eval (n:ℚ):ℚ):ℝ) < 0) ∨
          (∀ᶠ n in atTop, 0 < x n - ((P.eval (n:ℚ):ℚ):ℝ)) ∨
          (∀ᶠ n in atTop, x n - ((P.eval (n:ℚ):ℚ):ℝ) = 0)) :
    ∃ D : ℕ, 0 < D ∧ ∀ r : ℕ, ∃ c₁ c₂ c₃ : ℚ, ∀ᶠ m in atTop,
      (⌊x (D*m+r)⌋ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c₁ ∧
      (⌈x (D*m+r)⌉ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c₂ ∧
      (⌊x (D*m+r) + 1/2⌋ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c₃ := by
  obtain ⟨D,hD,hper⟩ := exists_polynomial_period P
  exact ⟨D,hD,rounding_of_period_and_signed_error P x ht hs hD hper⟩

theorem polynomial_rounding_of_strict_error (P : Polynomial ℚ) (x : ℕ → ℝ)
    (ht : Tendsto (fun n => x n - ((P.eval (n:ℚ):ℚ):ℝ)) atTop (𝓝 0))
    (hs : (∀ᶠ n in atTop, x n - ((P.eval (n:ℚ):ℚ):ℝ) < 0) ∨
          (∀ᶠ n in atTop, 0 < x n - ((P.eval (n:ℚ):ℚ):ℝ))) :
    ∃ D : ℕ, 0 < D ∧ ∀ r : ℕ, ∃ c₁ c₂ c₃ : ℚ, ∀ᶠ m in atTop,
      (⌊x (D*m+r)⌋ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c₁ ∧
      (⌈x (D*m+r)⌉ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c₂ ∧
      (⌊x (D*m+r) + 1/2⌋ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c₃ :=
  polynomial_rounding_of_error P x ht (hs.imp_right Or.inl)

end Forberg
