import Lean

namespace RiedelCycles

/-- The cycle-length list has support exactly {1,...,m}.
Multiplicity and order are unrestricted. -/
def Gapless (lengths : List Nat) (m : Nat) : Prop :=
  ∀ j, j ∈ lengths ↔ 1 ≤ j ∧ j ≤ m

private theorem extract_once {required lengths : List Nat}
    (hd : required.Nodup) (ha : ∀ j ∈ required, j ∈ lengths) :
    ∃ extra, lengths.Perm (required ++ extra) := by
  induction required generalizing lengths with
  | nil => exact ⟨lengths, List.Perm.refl _⟩
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hd
    have hjl := ha j (by simp)
    have ht : ∀ b ∈ js, b ∈ lengths.erase j := by
      intro b hb
      have hne : j ≠ b := by intro e; exact hj (e ▸ hb)
      apply (List.mem_erase_of_ne (by omega : b ≠ j)).mpr
      exact ha b (by simp [hb])
    obtain ⟨extra, he⟩ := ih hjs ht
    exact ⟨extra, (List.perm_cons_erase hjl).trans (he.cons j)⟩

/-- Taking one occurrence of each mandatory length leaves only lengths in [1,m]. -/
theorem gapless_iff_split {lengths : List Nat} {m : Nat} :
    Gapless lengths m ↔ ∃ extra : List Nat,
      lengths.Perm (List.range' 1 m ++ extra) ∧
      ∀ j ∈ extra, 1 ≤ j ∧ j ≤ m := by
  constructor
  · intro h
    have ha : ∀ j ∈ List.range' 1 m, j ∈ lengths := by
      intro j hj
      have := List.mem_range'_1.mp hj
      exact (h j).mpr (by omega)
    obtain ⟨extra, hp⟩ := extract_once (List.nodup_range' (s := 1) (n := m)) ha
    exact ⟨extra, hp, fun j hj => (h j).mp (hp.mem_iff.mpr (List.mem_append_right _ hj))⟩
  · rintro ⟨extra, hp, hb⟩ j
    rw [hp.mem_iff, List.mem_append, List.mem_range'_1]
    constructor
    · rintro (hj | hj)
      · omega
      · exact hb j hj
    · intro hj
      left
      omega

/-- Twice the sum of the mandatory lengths. -/
theorem base_twice_sum (m : Nat) :
    2 * (List.range' 1 m).sum = m * m + m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [List.range'_concat, List.sum_append_nat]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.one_mul]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at *
    omega

private theorem sum_le_length_mul {extra : List Nat} {m : Nat}
    (h : ∀ j ∈ extra, j ≤ m) : extra.sum ≤ m * extra.length := by
  induction extra with
  | nil => simp
  | cons j js ih =>
    have hj := h j (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- The size and number of cycles satisfy the triangular and sharp occupancy bounds. -/
theorem shape_bounds {lengths : List Nat} {m : Nat} (h : Gapless lengths m) :
    m * m + m ≤ 2 * lengths.sum ∧
    2 * lengths.sum + m * m ≤ 2 * (m * lengths.length) + m := by
  obtain ⟨extra, hp, hb⟩ := gapless_iff_split.mp h
  have hs := hp.sum_nat
  rw [List.sum_append_nat] at hs
  have hk := hp.length_eq
  rw [List.length_append, List.length_range'] at hk
  have hbase := base_twice_sum m
  have hcap := sum_le_length_mul (fun j hj => (hb j hj).2)
  rw [hs, hk, Nat.mul_add m m extra.length]
  omega

end RiedelCycles
