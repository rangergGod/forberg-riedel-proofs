import Profile
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Data.Multiset.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RiedelCycles

noncomputable section

/-- All cycle lengths, including one entry for each fixed point. -/
def cycleLengths {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  σ.partition.parts.toList

def totalCycles {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := (cycleLengths σ).length

/-- Maximum length, with value zero for the unique empty permutation. -/
def maxCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := σ.partition.parts.sup

def admissible {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  Gapless (cycleLengths σ) (maxCycle σ)

def goodPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter admissible

@[simp] theorem mem_goodPerms {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ goodPerms n ↔ admissible σ := by
  classical
  simp [goodPerms]

@[simp] theorem cycleLengths_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (cycleLengths σ).sum = n := by
  change σ.partition.parts.toList.sum = n
  rw [← Multiset.sum_coe, Multiset.coe_toList, σ.partition.parts_sum, Fintype.card_fin]

theorem perm_shape {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : admissible σ) :
    maxCycle σ * maxCycle σ + maxCycle σ ≤ 2*n ∧
    2*n + maxCycle σ * maxCycle σ ≤ 2*(maxCycle σ * totalCycles σ)+maxCycle σ := by
  simpa only [cycleLengths_sum, totalCycles] using shape_bounds h

theorem perm_shape_real {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : admissible σ) :
    (maxCycle σ : ℝ)^2 + maxCycle σ ≤ 2*n ∧
    2*(n : ℝ) + (maxCycle σ : ℝ)^2 ≤ 2*(maxCycle σ : ℝ)*totalCycles σ + maxCycle σ := by
  obtain ⟨h₁,h₂⟩ := perm_shape σ h
  constructor
  · rw [pow_two]
    exact_mod_cast h₁
  · rw [pow_two, mul_assoc]
    exact_mod_cast h₂

/-- The full multiset represented by a multiplicity vector. -/
def fullType {n : ℕ} (v : Profile.Vec n) : Multiset ℕ := Profile.lengths v

theorem fullType_count {n : ℕ} (v : Profile.Vec n) (i : Fin n) :
    (fullType v).count (i.val + 1) = (v i).val := by
  rw [fullType, Multiset.coe_count]
  rw [Profile.lengths, List.count_flatMap, ← List.ofFn_eq_map, Fin.sum_ofFn]
  simp [List.count_replicate, ← Fin.ext_iff]

theorem fullType_range {n : ℕ} (v : Profile.Vec n) {j : ℕ} (hj : j ∈ fullType v) :
    1 ≤ j ∧ j ≤ n := by
  change j ∈ (Profile.lengths v : Multiset ℕ) at hj
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (Multiset.mem_coe.mp hj)
  have he := (List.mem_replicate.mp hi).2
  change j = i.val + 1 at he
  have := i.isLt
  omega

/-- The permutations with a specified multiplicity vector. -/
def profileFiber {n : ℕ} (v : Profile.Vec n) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun σ => σ.partition.parts = fullType v

private theorem class_card_fullType {n : ℕ} (w : Multiset ℕ) (hn : w.sum = n)
    (hpos : ∀ j ∈ w, 0 < j) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.partition.parts = w)).card *
      (w.prod * ∏ j ∈ w.toFinset, (w.count j).factorial) = n.factorial := by
  classical
  let t := w.filter (· ≠ 1)
  have hsplit : t + Multiset.replicate (w.count 1) 1 = w := by
    simpa [t, Multiset.filter_eq'] using w.filter_add_not (fun j => j ≠ 1)
  have hs : t.sum + w.count 1 = n := by
    simpa [Multiset.sum_add, hn] using congrArg Multiset.sum hsplit
  have ht : ∀ j ∈ t, 2 ≤ j := by
    intro j hj
    obtain ⟨hm,hne⟩ := Multiset.mem_filter.mp hj
    have := hpos j hm
    omega
  have hef : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.partition.parts = w)) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = t) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rw [← Equiv.Perm.filter_parts_partition_eq_cycleType, h]
      exact Multiset.filter_congr (by intro j hj; have := hpos j hj; omega)
    · intro h
      rw [Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType, h, Fintype.card_fin]
      simpa [show n - t.sum = w.count 1 by omega] using hsplit
  have hp : t.prod = w.prod := by
    simpa using congrArg Multiset.prod hsplit
  have hset : t.toFinset = w.toFinset.erase 1 := by
    ext j
    simp [t, and_comm]
  have hprod : (∏ j ∈ t.toFinset, (t.count j).factorial) =
      ∏ j ∈ w.toFinset.erase 1, (w.count j).factorial := by
    rw [hset]
    exact Finset.prod_congr rfl fun j hj => by
      rw [show t.count j = w.count j from Multiset.count_filter_of_pos (Finset.mem_erase.mp hj).1]
  have hm : (w.count 1).factorial * (∏ j ∈ w.toFinset.erase 1, (w.count j).factorial) =
      ∏ j ∈ w.toFinset, (w.count j).factorial := by
    by_cases h : 1 ∈ w.toFinset
    · exact Finset.mul_prod_erase w.toFinset (fun j => (w.count j).factorial) h
    · have hc : w.count 1 = 0 := Multiset.count_eq_zero.mpr (by simpa using h)
      simp [hc, Finset.erase_eq_of_notMem h]
  have hc := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) t
  rw [Fintype.card_fin, if_pos ⟨by omega, ht⟩, ← hef, hp, hprod,
    show n - t.sum = w.count 1 by omega] at hc
  rw [← hm]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hc

private theorem fullType_prod_indices {n : ℕ} (v : Profile.Vec n) (f : ℕ → ℕ)
    (h : ∀ j ∉ fullType v, f j = 1) :
    (∏ i : Fin n, f (i.val+1)) = ∏ j ∈ (fullType v).toFinset, f j := by
  classical
  let e : Fin n ↪ ℕ := ⟨fun i => i.val+1, fun i j hij => Fin.ext (by simpa using hij)⟩
  have hsub : (fullType v).toFinset ⊆ Finset.univ.map e := by
    intro j hj
    obtain ⟨h1,h2⟩ := fullType_range v (Multiset.mem_toFinset.mp hj)
    exact Finset.mem_map.mpr ⟨⟨j-1,by omega⟩,Finset.mem_univ _, by change j-1+1=j; omega⟩
  have he := Finset.prod_subset (f := f) hsub (by intro j _ hj; exact h j (by simpa using hj))
  simpa [Finset.prod_map, e] using he.symm

/-- The normalized cardinality of the actual permutation fiber equals its profile weight. -/
theorem profileFiber_card {n : ℕ} (v : Profile.Vec n) (hv : (Profile.lengths v).sum = n) :
    ((profileFiber v).card : ℝ) = (n.factorial : ℝ) * Profile.weight v := by
  classical
  let w := fullType v
  have he := class_card_fullType w (by simpa [w, fullType] using hv)
    (fun j hj => (fullType_range v hj).1)
  have h₁ : (∏ i : Fin n, (i.val+1)^(v i).val) = w.prod := by
    simp_rw [← fullType_count v]
    rw [Finset.prod_multiset_count w]
    exact fullType_prod_indices v (fun j => j^((fullType v).count j)) (fun j hj => by
      simp [Multiset.count_eq_zero.mpr hj])
  have h₂ : (∏ i : Fin n, (v i).val.factorial) = ∏ j ∈ w.toFinset, (w.count j).factorial := by
    simp_rw [← fullType_count v]
    exact fullType_prod_indices v (fun j => ((fullType v).count j).factorial) (fun j hj => by
      simp [Multiset.count_eq_zero.mpr hj])
  change (profileFiber v).card * (w.prod * ∏ j ∈ w.toFinset, (w.count j).factorial) = _ at he
  rw [← h₁, ← h₂, ← Finset.prod_mul_distrib] at he
  rw [Profile.weight, Finset.prod_inv_distrib, ← div_eq_mul_inv]
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast he

private theorem card_le_sum_of_positive (w : Multiset ℕ) (h : ∀ j ∈ w, 0 < j) :
    w.card ≤ w.sum := by
  induction w using Multiset.induction_on with
  | empty => simp
  | cons j w ih =>
    have hj := h j (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

/-- Record cycle multiplicities of an actual permutation. -/
def profileOf {n : ℕ} (σ : Equiv.Perm (Fin n)) : Profile.Vec n :=
  fun i => ⟨σ.partition.parts.count (i.val+1), by
    have hc := σ.partition.parts.count_le_card (i.val+1)
    have hl := card_le_sum_of_positive σ.partition.parts (fun _ => σ.partition.parts_pos)
    have hs : σ.partition.parts.sum = n := by simpa using σ.partition.parts_sum
    omega⟩

theorem fullType_profileOf {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    fullType (profileOf σ) = σ.partition.parts := by
  apply Multiset.ext.mpr
  intro j
  by_cases hj : 1 ≤ j ∧ j ≤ n
  · let i : Fin n := ⟨j-1,by omega⟩
    have e : i.val+1 = j := by dsimp [i]; omega
    simpa only [profileOf, e] using fullType_count (profileOf σ) i
  · have h₁ : j ∉ fullType (profileOf σ) := fun hm => hj (fullType_range _ hm)
    have h₂ : j ∉ σ.partition.parts := by
      intro hm
      have hp := σ.partition.parts_pos hm
      have hl := Multiset.le_sum_of_mem hm
      rw [σ.partition.parts_sum, Fintype.card_fin] at hl
      exact hj ⟨hp, hl⟩
    rw [Multiset.count_eq_zero.mpr h₁, Multiset.count_eq_zero.mpr h₂]

theorem fullType_injective (n : ℕ) : Function.Injective (@fullType n) := by
  intro u v huv
  funext i
  exact Fin.ext (by rw [← fullType_count u, huv, fullType_count])

theorem profileOf_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Profile.Vec n) :
    profileOf σ = v ↔ σ.partition.parts = fullType v := by
  rw [← fullType_profileOf σ, (fullType_injective n).eq_iff]

private theorem sup_list (xs : List ℕ) : (xs : Multiset ℕ).sup = xs.foldr max 0 := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    change (j ::ₘ (js : Multiset ℕ)).sup = _
    rw [Multiset.sup_cons, ih]
    rfl

theorem profileOf_largest {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Profile.largest (profileOf σ) = maxCycle σ := by
  rw [maxCycle, ← fullType_profileOf σ, fullType, sup_list, Profile.largest]

theorem profileOf_cycles {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Profile.cycles (profileOf σ) = totalCycles σ := by
  have hlen {v : Profile.Vec n} : (Profile.lengths v).length = Profile.cycles v := by
    rw [Profile.lengths, List.length_flatMap, ← List.ofFn_eq_map, Fin.sum_ofFn]
    simp [Profile.cycles]
  rw [← hlen, totalCycles, cycleLengths, Multiset.length_toList, ← fullType_profileOf σ,
    fullType, Multiset.coe_card]

theorem profileOf_mem_good {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    profileOf σ ∈ Profile.good n ↔ admissible σ := by
  classical
  have hp : (Profile.lengths (profileOf σ)).Perm (cycleLengths σ) := by
    apply Multiset.coe_eq_coe.mp
    simpa [cycleLengths, fullType] using fullType_profileOf σ
  have hn : (Profile.lengths (profileOf σ)).sum = n := hp.sum_nat.trans (cycleLengths_sum σ)
  simp only [Profile.good, Finset.mem_filter, Finset.mem_univ, true_and, hn, profileOf_largest,
    admissible, Gapless, hp.mem_iff]

/-- Finite change of variables from labelled permutations to their profiles. -/
theorem sum_good_perms {n : ℕ} (f : Profile.Vec n → ℝ) :
    (∑ σ ∈ goodPerms n, f (profileOf σ)) =
      (n.factorial : ℝ) * ∑ v ∈ Profile.good n, Profile.weight v * f v := by
  classical
  have hmap : ∀ σ ∈ goodPerms n, profileOf σ ∈ Profile.good n := by
    intro σ hσ
    exact (profileOf_mem_good σ).mpr (mem_goodPerms.mp hσ)
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hed : (goodPerms n).filter (fun σ => profileOf σ = v) = profileFiber v := by
    ext σ
    simp only [profileFiber, Finset.mem_filter, Finset.mem_univ, true_and, mem_goodPerms]
    constructor
    · exact fun h => (profileOf_eq_iff σ v).mp h.2
    · intro h
      have e := (profileOf_eq_iff σ v).mpr h
      exact ⟨(profileOf_mem_good σ).mp (e ▸ hv), e⟩
  have hn := (Finset.mem_filter.mp hv).2.1
  calc
    (∑ σ ∈ (goodPerms n).filter (fun σ => profileOf σ = v), f (profileOf σ)) =
        ∑ _σ ∈ (goodPerms n).filter (fun σ => profileOf σ = v), f v :=
          Finset.sum_congr rfl (fun _ hσ => congrArg f (Finset.mem_filter.mp hσ).2)
    _ = (n.factorial : ℝ) * (Profile.weight v * f v) := by
      rw [hed]
      simp [profileFiber_card v hn, mul_assoc]

/-- Uniform conditional expectation over the labelled permutations admitted by the problem. -/
def permMean (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (∑ σ ∈ goodPerms n, f σ) / (goodPerms n).card

theorem permMean_profile {n : ℕ} (f : Profile.Vec n → ℝ) :
    permMean n (fun σ => f (profileOf σ)) = Profile.mean n f := by
  have hcard : ((goodPerms n).card : ℝ) = (n.factorial : ℝ) * Profile.mass n := by
    simpa [Profile.mass] using sum_good_perms (n := n) (fun _ => (1 : ℝ))
  rw [permMean, sum_good_perms, hcard, mul_div_mul_left _ _ (by positivity)]
  simp only [Profile.mean, div_mul_eq_mul_div, Finset.sum_div]

theorem permMean_cycles (n : ℕ) :
    permMean n (fun σ => (totalCycles σ : ℝ)) = Profile.mean n (fun v => (Profile.cycles v : ℝ)) := by
  simpa [profileOf_cycles] using permMean_profile (n:=n) (fun v => (Profile.cycles v : ℝ))

theorem permMean_largest (n : ℕ) :
    permMean n (fun σ => (maxCycle σ : ℝ)) = Profile.mean n (fun v => (Profile.largest v : ℝ)) := by
  simpa [profileOf_largest] using permMean_profile (n:=n) (fun v => (Profile.largest v : ℝ))

end

end RiedelCycles
