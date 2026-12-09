import Profile
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace RiedelCycles.Profile

private theorem triangle_remainder (n : ℕ) : ∃ q r : ℕ,
    n = (List.range' 1 q).sum + r ∧ r ≤ q ∧ q ≤ n := by
  induction n with
  | zero => exact ⟨0,0,rfl,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨q,r,h,hr,hq⟩ := ih
    by_cases e : r=q
    · refine ⟨q+1,0,?_,by omega,by omega⟩
      rw [List.range'_concat, List.sum_append_nat]
      simp only [List.sum_cons,List.sum_nil,Nat.one_mul,Nat.add_zero]; omega
    · exact ⟨q,r+1,by omega,by omega,by omega⟩

private theorem profile_count {n : ℕ} (v : Vec n) (i : Fin n) :
    (lengths v).count (i.val+1) = (v i).val := by
  rw [lengths, List.count_flatMap, ← Fin.sum_univ_def]
  simp [List.count_replicate, Fin.val_inj]

private theorem profile_mem {n : ℕ} {v : Vec n} {j : ℕ} (h : j ∈ lengths v) :
    0 < j ∧ j ≤ n := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
  have := i.isLt
  omega

private theorem profile_length_cycles {n : ℕ} (v : Vec n) :
    (lengths v).length = cycles v := by
  simp [lengths, List.length_flatMap, cycles, Fin.sum_univ_def]

private theorem fold_is (l : List ℕ) (q : ℕ) (upper : ∀ j ∈ l, j ≤ q)
    (hit : q = 0 ∨ q ∈ l) : l.foldr max 0 = q := by
  have a : ∀ (l : List ℕ), (∀ j ∈ l, j ≤ q) → l.foldr max 0 ≤ q := by
    intro ls; induction ls with
    | nil => simp
    | cons x t ih => intro h; simp only [List.foldr_cons, max_le_iff]; exact ⟨h x (by simp),ih (fun j hj => h j (by simp [hj]))⟩
  apply le_antisymm (a l upper)
  rcases hit with h|h
  · omega
  · induction l with
    | nil => simp at h
    | cons x t ih =>
      simp only [List.mem_cons] at h
      rw [List.foldr_cons]
      rcases h with rfl|h
      · exact le_max_left _ _
      · exact le_trans (ih (fun j hj => upper j (by simp [hj])) h) (le_max_right _ _)

private theorem witness {n : ℕ} (hn : 2 ≤ n) : ∃ v ∈ good n,
    (cycles v : ℝ) ≤ Real.sqrt (2*n)+1 ∧ ∀ i, (v i).val ≤ 2 ∧
      (0 < (v i).val → ((i.val+1 : ℕ) : ℝ) ≤ Real.sqrt (2*n)) := by
  obtain ⟨q,r,hnr,hr,hqn⟩ := triangle_remainder n
  let extra : List ℕ := if r=0 then [] else [r]
  let w := List.range' 1 q ++ extra
  have hsum : w.sum = n := by
    have hs : extra.sum = r := by by_cases e : r=0 <;> simp [extra,e]
    simpa only [w,List.sum_append_nat,hs] using hnr.symm
  have hextra : ∀ j ∈ extra, 0 < j ∧ j ≤ q := by
    intro j hj; by_cases e : r=0 <;> simp [extra,e] at hj; omega
  have hgap : Gapless w q := gapless_iff_split.mpr ⟨extra, List.Perm.refl _,hextra⟩
  have hq : 0 < q := by
    by_contra! h
    have h0 : q=0 := by omega
    subst q
    have hr0 : r=0 := by omega
    subst r
    simp at hnr
    omega
  have hqr : (q : ℝ) ≤ Real.sqrt (2*n) := by
    have h := (shape_bounds hgap).1
    rw [hsum] at h
    have e : (q : ℝ)*q+q ≤ 2*n := by exact_mod_cast h
    apply Real.le_sqrt_of_sq_le; nlinarith
  have hc (j : ℕ) : w.count j ≤ 2 := by
    have ha := List.nodup_iff_count_le_one.mp (List.nodup_range' (s:=1) (n:=q)) j
    simp only [w,List.count_append]
    have hb : extra.count j ≤ 1 := by
      by_cases e : r=0
      · simp [extra,e]
      · exact List.nodup_iff_count_le_one.mp (by simp [extra,e]) j
    omega
  let v : Vec n := fun i => ⟨w.count (i.val+1),by have := hc (i.val+1); omega⟩
  have hp : (lengths v).Perm w := by
    apply List.perm_iff_count.mpr
    intro j
    by_cases hj : 0 < j ∧ j ≤ n
    · let i : Fin n := ⟨j-1,by omega⟩
      have hi : i.val+1 = j := by dsimp [i]; omega
      have hh := profile_count v i
      simpa only [v, hi] using hh
    · have ha : j ∉ lengths v := fun h => hj (profile_mem h)
      have hb : j ∉ w := fun h => by have := (hgap j).mp h; omega
      simp [List.count_eq_zero.mpr ha,List.count_eq_zero.mpr hb]
  have hg : Gapless (lengths v) q := fun j => hp.mem_iff.trans (hgap j)
  have hl : largest v = q := fold_is _ q (fun j h => ((hg j).mp h).2) (Or.inr ((hg q).mpr ⟨hq,le_rfl⟩))
  refine ⟨v,?_,?_,?_⟩
  · simp [good, hp.sum_nat.trans hsum,hl,hg]
  · have hx : extra.length ≤ 1 := by by_cases e : r=0 <;> simp [extra,e]
    have hh : cycles v ≤ q+1 := by rw [← profile_length_cycles,hp.length_eq]; simp [w]; omega
    exact le_trans (by exact_mod_cast hh : (cycles v : ℝ) ≤ q+1) (by linarith)
  · intro i; refine ⟨hc _,?_⟩; intro hi
    have hmem : (i.val+1) ∈ w := List.count_pos_iff.mp hi
    exact le_trans (by exact_mod_cast ((hgap _).mp hmem).2) hqr

private theorem factor_bound {s : ℝ} (hs : 1 ≤ s) {n : ℕ} (i : Fin n) (b : ℕ)
    (hb : b ≤ 2) (h : 0 < b → ((i.val+1 : ℕ) : ℝ) ≤ s) :
    ((i.val+1 : ℕ) : ℝ)^b * (b.factorial : ℝ) ≤ (2*s)^b := by
  interval_cases b
  · simp
  · simp only [pow_one,Nat.factorial_one,Nat.cast_one,mul_one]
    linarith [h (by decide)]
  · have hi := h (by decide)
    have hi0 : 0 ≤ ((i.val+1 : ℕ) : ℝ) := by positivity
    norm_num [Nat.factorial] at *
    nlinarith [sq_nonneg s, mul_self_le_mul_self hi0 hi]

/-- A single realizable profile bounds the loss incurred by conditioning on gaplessness. -/
theorem mass_log_bound {n : ℕ} (hn : 2 ≤ n) :
    0 < mass n ∧ -Real.log (mass n) ≤
      (Real.sqrt (2*n)+2)*Real.log (Real.sqrt (2*n)) + 2*Real.sqrt (2*n) := by
  classical
  let s := Real.sqrt (2*(n:ℝ))
  have hs : 1 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs' : 0 < s := by linarith
  obtain ⟨v,hv,hk,hb⟩ := witness hn
  change (cycles v : ℝ) ≤ s+1 at hk
  have hp : (∏ i : Fin n, (((i.val+1 : ℕ) : ℝ)^(v i).val * (((v i).val.factorial : ℕ) : ℝ))) ≤ (2*s)^(cycles v) := by
    rw [cycles,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (by intros; positivity) (fun i _ => factor_bound hs i _ (hb i).1 (hb i).2)
  have hd : 0 < ∏ i : Fin n, (((i.val+1 : ℕ) : ℝ)^(v i).val * (((v i).val.factorial : ℕ) : ℝ)) := by positivity
  have hm : ((2*s)^(cycles v))⁻¹ ≤ mass n := calc
    _ ≤ weight v := by rw [weight,Finset.prod_inv_distrib]; exact inv_anti₀ hd hp
    _ ≤ _ := Finset.single_le_sum (fun i _ => by unfold weight; positivity) hv
  have hpos : 0 < ((2*s)^(cycles v))⁻¹ := by positivity
  refine ⟨lt_of_lt_of_le hpos hm,?_⟩
  have hl := Real.log_le_log hpos hm
  rw [Real.log_inv,Real.log_pow,Real.log_mul (by norm_num) hs'.ne'] at hl
  have hln : 0 ≤ Real.log s := Real.log_nonneg hs
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hln2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  change -Real.log (mass n) ≤ (s+2)*Real.log s + 2*s
  nlinarith [mul_le_mul_of_nonneg_right hk (add_nonneg hln2 hln), mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤s+1)]

end RiedelCycles.Profile