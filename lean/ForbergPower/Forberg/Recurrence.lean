import Forberg.Main
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic

open Finset Filter Polynomial
open scoped fwdDiff

namespace Forberg

/-- The homogeneous integer recurrence with characteristic polynomial (X^D−1)^L. -/
def recurrenceAt (a : ℕ → ℤ) (D L n : ℕ) : Prop :=
  (∑ j ∈ range (L+1), ((-1:ℤ)^(L-j)*(L.choose j:ℤ))*a (n+D*j)) = 0

private theorem class_recurrence (a : ℕ → ℤ) (P : Polynomial ℚ) (D r : ℕ) (c : ℚ)
    (h : ∀ᶠ m : ℕ in atTop, (a (D*m+r):ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c) :
    ∀ᶠ m : ℕ in atTop, recurrenceAt a D (P.natDegree+1) (D*m+r) := by
  let B : Polynomial ℚ := C (D:ℚ)*X + C (r:ℚ)
  let Q := P.comp B + C c
  let L := P.natDegree+1
  have hdB : B.natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le ..).trans natDegree_X_le
    · simp
  have hdQ : Q.natDegree < L := by
    apply Nat.lt_succ_of_le
    apply natDegree_add_le_of_degree_le
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hdB).trans_eq (Nat.mul_one _))
    · simp
  have hf := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdQ
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop K] with m hm
  change (∑ j ∈ range (L+1), ((-1:ℤ)^(L-j)*(L.choose j:ℤ))*a (D*m+r+D*j)) = 0
  apply Int.cast_injective (α := ℚ)
  push_cast
  have hh := congrFun hf (m:ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at hh
  change (∑ j ∈ range (L+1), ((-1:ℤ)^(L-j)*(L.choose j:ℤ)) • Q.eval ((m:ℚ)+j • 1)) = 0 at hh
  rw [← hh]
  apply sum_congr rfl
  intro j hj
  have ha := hK (m+j) (by omega)
  rw [show D*m+r+D*j=D*(m+j)+r by ring, ha]
  simp [Q,B,L,zsmul_eq_mul,mul_add]

private theorem global_recurrence (a : ℕ → ℤ) (P : Polynomial ℚ) (D : ℕ) (hD : 0 < D)
    (h : ∀ r : ℕ, ∃ c : ℚ, ∀ᶠ m : ℕ in atTop,
      (a (D*m+r):ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c) :
    ∀ᶠ n : ℕ in atTop, recurrenceAt a D (P.natDegree+1) n := by
  have hc : ∀ᶠ m : ℕ in atTop, ∀ r : Fin D,
      recurrenceAt a D (P.natDegree+1) (D*m+r) := by
    apply eventually_all.mpr
    intro r
    obtain ⟨c,hr⟩ := h r.val
    exact class_recurrence a P D r c hr
  obtain ⟨K,hK⟩ := eventually_atTop.mp hc
  filter_upwards [eventually_ge_atTop (K*D)] with n hn
  have hd : K ≤ n/D := (Nat.le_div_iff_mul_le hD).mpr hn
  have H := hK (n/D) hd ⟨n%D,Nat.mod_lt _ hD⟩
  simpa only [Nat.div_add_mod] using H

/-- Classwise polynomial values plus constant offsets give a common recurrence
for all three ways of rounding a real sequence. -/
theorem rounded_recurrences (x : ℕ → ℝ) (P : Polynomial ℚ) (D : ℕ) (hD : 0 < D)
    (h : ∀ r : ℕ, ∃ a b c : ℚ, ∀ᶠ m in atTop,
      (⌊x (D*m+r)⌋ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + a ∧
      (⌈x (D*m+r)⌉ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + b ∧
      (⌊x (D*m+r) + 1/2⌋ : ℚ) = P.eval ((D*m+r:ℕ):ℚ) + c) :
    ∀ᶠ n : ℕ in atTop,
      recurrenceAt (fun i => ⌊x i⌋) D (P.natDegree+1) n ∧
      recurrenceAt (fun i => ⌈x i⌉) D (P.natDegree+1) n ∧
      recurrenceAt (fun i => ⌊x i + 1/2⌋) D (P.natDegree+1) n := by
  apply Filter.Eventually.and
  · apply global_recurrence _ P D hD
    intro r
    obtain ⟨a,b,c,hr⟩ := h r
    exact ⟨a,hr.mono fun _ H => H.1⟩
  apply Filter.Eventually.and
  · apply global_recurrence _ P D hD
    intro r
    obtain ⟨a,b,c,hr⟩ := h r
    exact ⟨b,hr.mono fun _ H => H.2.1⟩
  · apply global_recurrence _ P D hD
    intro r
    obtain ⟨a,b,c,hr⟩ := h r
    exact ⟨c,hr.mono fun _ H => H.2.2⟩

/-- One eventual integer-coefficient recurrence governs all three rounded sequences
on the original full natural-number index, with a common step and order. -/
theorem forberg_recurrence (p q : ℕ) (hq : 0 < q) :
    ∃ D L : ℕ, 0 < D ∧ 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      recurrenceAt (fun i => ⌊blockSum p q i⌋) D L n ∧
      recurrenceAt (fun i => ⌈blockSum p q i⌉) D L n ∧
      recurrenceAt (fun i => ⌊blockSum p q i + 1/2⌋) D L n := by
  obtain ⟨P,D,hD,h⟩ := forberg_rounding p q hq
  exact ⟨D,P.natDegree+1,hD,Nat.succ_pos _,rounded_recurrences _ P D hD h⟩

end Forberg
