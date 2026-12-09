import Profile
import Mathlib.Data.List.FinRange
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

open Finset
namespace RiedelCycles.Profile

theorem length_eq_cycles {n : ℕ} (v : Vec n) : (lengths v).length = cycles v := by
  simp only [lengths, List.length_flatMap, List.length_replicate, ← List.ofFn_eq_map,
    List.sum_ofFn, cycles]

private theorem w_nonneg {n : ℕ} (v : Vec n) : 0 ≤ weight v := by
  unfold weight
  positivity

private theorem norm_sum {n : ℕ} (hp : 0 < mass n) :
    ∑ v ∈ good n, weight v / mass n = 1 := by
  rw [← Finset.sum_div]
  exact div_self hp.ne'

private theorem mean_const {n : ℕ} (hp : 0 < mass n) (c : ℝ) :
    mean n (fun _ => c) = c := by
  simp only [mean, ← Finset.sum_mul, norm_sum hp, one_mul]

private theorem mean_sub {n : ℕ} (f g : Vec n → ℝ) :
    mean n (fun v => f v - g v) = mean n f - mean n g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

private theorem mean_add {n : ℕ} (f g : Vec n → ℝ) :
    mean n (fun v => f v + g v) = mean n f + mean n g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

private theorem mean_scale {n : ℕ} (c : ℝ) (f : Vec n → ℝ) :
    mean n (fun v => c * f v) = c * mean n f := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

private theorem mean_mono {n : ℕ} (hp : 0 < mass n) {f g : Vec n → ℝ}
    (h : ∀ v ∈ good n, f v ≤ g v) : mean n f ≤ mean n g := by
  exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (h v hv)
    (div_nonneg (w_nonneg v) hp.le)

theorem point_shape {n : ℕ} {s : ℝ} (hs : 0 < s) (hsq : s^2 = 2*n)
    (v : Vec n) (hv : v ∈ good n) :
    (largest v : ℝ) ≤ s ∧ s - 1/2 ≤ (cycles v : ℝ) ∧
    (s-largest v)^2 ≤ 2*s*((cycles v : ℝ)-s+1/2) := by
  classical
  obtain ⟨hn, hg⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨ha, hb⟩ := shape_bounds hg
  rw [hn] at ha hb
  rw [length_eq_cycles] at hb
  let m : ℝ := largest v
  let k : ℝ := cycles v
  have ha' : m*m + m ≤ 2*(n:ℝ) := by dsimp [m]; exact_mod_cast ha
  have hb' : 2*(n:ℝ)+m*m ≤ 2*(m*k)+m := by dsimp [m, k]; exact_mod_cast hb
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hm : 0 < m := by
    by_contra! he
    have hz : m = 0 := le_antisymm he hm0
    rw [hz] at hb'
    nlinarith [sq_pos_of_pos hs]
  have hms : m ≤ s := by nlinarith [sq_nonneg (m-s)]
  have hi : (s-m)^2 ≤ (2*m)*(k-s+1/2) := by nlinarith
  have hk : 0 ≤ k-s+1/2 := by
    by_contra! he
    have hh := mul_neg_of_pos_of_neg (by positivity : 0 < 2*m) he
    nlinarith [sq_nonneg (s-m)]
  exact ⟨hms, by linarith, hi.trans (mul_le_mul_of_nonneg_right (by linarith) hk)⟩

/-- The squared deviation of the mean maximum is controlled by the excess mean cycle count. -/
theorem mean_shape {n : ℕ} {s : ℝ} (hp : 0 < mass n) (hs : 0 < s)
    (hsq : s^2 = 2*n) :
    s - 1/2 ≤ mean n (fun v => (cycles v : ℝ)) ∧
    mean n (fun v => (largest v : ℝ)) ≤ s ∧
    (s - mean n (fun v => (largest v : ℝ)))^2 ≤
      2*s*(mean n (fun v => (cycles v : ℝ))-s+1/2) := by
  let d (v : Vec n) : ℝ := s - largest v
  have hd (v) (hv : v ∈ good n) : 0 ≤ d v := sub_nonneg.mpr (point_shape hs hsq v hv).1
  have hj := (convexOn_pow (𝕜 := ℝ) 2).map_sum_le
    (t := good n) (w := fun v => weight v / mass n) (p := d)
    (fun v _ => div_nonneg (w_nonneg v) hp.le) (norm_sum hp) (fun v hv => hd v hv)
  simp only [smul_eq_mul] at hj
  change (mean n d)^2 ≤ mean n (fun v => (d v)^2) at hj
  have h1 := mean_mono hp (f := fun _ => s-1/2) (g := fun v => (cycles v:ℝ))
    (fun v hv => (point_shape hs hsq v hv).2.1)
  have h2 := mean_mono hp (f := fun v => (largest v:ℝ)) (g := fun _ => s)
    (fun v hv => (point_shape hs hsq v hv).1)
  rw [mean_const hp] at h1 h2
  have h3 := mean_mono hp (f := fun v => (d v)^2)
    (g := fun v => 2*s*((cycles v : ℝ)-s+1/2)) (fun v hv => (point_shape hs hsq v hv).2.2)
  rw [mean_scale, mean_add, mean_sub, mean_const hp, mean_const hp] at h3
  dsimp only [d] at hj
  rw [mean_sub, mean_const hp] at hj
  exact ⟨h1, h2, hj.trans h3⟩

end RiedelCycles.Profile
