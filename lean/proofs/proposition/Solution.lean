import Mathlib
import Target
open List

theorem rg_getElem? (s l i : ℕ) : (List.range' s l)[i]? = if i < l then some (s + i) else none := by
  by_cases h : i < l
  · rw [ite_eq_left h]; simpa using getElem?_range' (s := s) (step := 1) h
  · rw [ite_eq_right h]; exact getElem?_eq_none (by simp; omega)

theorem nd_getD (l : List ℕ) (h : l.Nodup) (i j : ℕ) (hi : i < l.length) (hj : j < l.length)
    (e : l.getD i 0 = l.getD j 0) : i = j := by
  rw [getD_eq_getElem _ _ hi, getD_eq_getElem _ _ hj] at e
  have := (nodup_iff_injective_getElem.1 h) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e
  exact congrArg Fin.val this

theorem idx_getD (a : ℕ) (l : List ℕ) (h : a ∈ l) : l.getD (l.idxOf a) 0 = a := by
  rw [getD_eq_getElem _ _ (idxOf_lt_length_of_mem h)]
  exact getElem_idxOf (idxOf_lt_length_of_mem h)

theorem getD_mem (l : List ℕ) (i : ℕ) (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [getD_eq_getElem _ _ h]; exact getElem_mem h

theorem sub3 {a b c : ℕ} {p : List ℕ} (h : [a, b, c] <+ p) :
    ∃ i j k, i < j ∧ j < k ∧ k < p.length ∧ p.getD i 0 = a ∧ p.getD j 0 = b ∧ p.getD k 0 = c := by
  obtain ⟨f, hf⟩ := sublist_iff_exists_orderEmbedding_getElem?_eq.1 h
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2
  simp at h0 h1 h2
  have l0 : f 0 < p.length := by
    by_contra hc; rw [getElem?_eq_none (by omega)] at h0; simp at h0
  have l1 : f 1 < p.length := by
    by_contra hc; rw [getElem?_eq_none (by omega)] at h1; simp at h1
  have l2 : f 2 < p.length := by
    by_contra hc; rw [getElem?_eq_none (by omega)] at h2; simp at h2
  refine ⟨f 0, f 1, f 2, f.strictMono (by norm_num), f.strictMono (by norm_num), l2, ?_, ?_, ?_⟩
  · rw [getD_eq_getElem _ _ l0]; rw [getElem?_eq_getElem l0] at h0; exact (Option.some.inj h0).symm
  · rw [getD_eq_getElem _ _ l1]; rw [getElem?_eq_getElem l1] at h1; exact (Option.some.inj h1).symm
  · rw [getD_eq_getElem _ _ l2]; rw [getElem?_eq_getElem l2] at h2; exact (Option.some.inj h2).symm

theorem sub4 {a b c d : ℕ} {p : List ℕ} (h : [a, b, c, d] <+ p) :
    ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < p.length ∧ p.getD i 0 = a ∧ p.getD j 0 = b ∧ p.getD k 0 = c ∧ p.getD l 0 = d := by
  obtain ⟨f, hf⟩ := sublist_iff_exists_orderEmbedding_getElem?_eq.1 h
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
  simp at h0 h1 h2 h3
  have l0 : f 0 < p.length := by
    by_contra hc; rw [getElem?_eq_none (by omega)] at h0; simp at h0
  have l1 : f 1 < p.length := by
    by_contra hc; rw [getElem?_eq_none (by omega)] at h1; simp at h1
  have l2 : f 2 < p.length := by
    by_contra hc; rw [getElem?_eq_none (by omega)] at h2; simp at h2
  have l3 : f 3 < p.length := by
    by_contra hc; rw [getElem?_eq_none (by omega)] at h3; simp at h3
  refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by norm_num), f.strictMono (by norm_num), f.strictMono (by norm_num), l3, ?_, ?_, ?_, ?_⟩
  · rw [getD_eq_getElem _ _ l0]; rw [getElem?_eq_getElem l0] at h0; exact (Option.some.inj h0).symm
  · rw [getD_eq_getElem _ _ l1]; rw [getElem?_eq_getElem l1] at h1; exact (Option.some.inj h1).symm
  · rw [getD_eq_getElem _ _ l2]; rw [getElem?_eq_getElem l2] at h2; exact (Option.some.inj h2).symm
  · rw [getD_eq_getElem _ _ l3]; rw [getElem?_eq_getElem l3] at h3; exact (Option.some.inj h3).symm

def idx3 (i j k N : ℕ) : ℕ → ℕ := fun t => if t = 0 then i else if t = 1 then j else if t = 2 then k else t + N

theorem sub3' {a b c : ℕ} {p : List ℕ} (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < p.length)
    (ha : p.getD i 0 = a) (hb : p.getD j 0 = b) (hc : p.getD k 0 = c) : [a, b, c] <+ p := by
  have mono : StrictMono (idx3 i j k p.length) := by
    intro x y hxy
    unfold idx3
    split_ifs <;> omega
  let f : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono (idx3 i j k p.length) mono
  apply sublist_of_orderEmbedding_getElem?_eq f
  intro t
  have hi : i < p.length := by omega
  have hj : j < p.length := by omega
  have key : ∀ u v, u < p.length → p.getD u 0 = v → some v = p[u]? := by
    intro u v hu hv
    rw [getElem?_eq_getElem hu, ← hv, getD_eq_getElem _ _ hu]
  match t with
  | 0 => exact key i a hi ha
  | 1 => exact key j b hj hb
  | 2 => exact key k c hk hc
  | (m+3) =>
    have e1 : ([a,b,c])[m+3]? = none := List.getElem?_eq_none (by simp)
    have e2 : p[(f (m+3))]? = none := by
      apply List.getElem?_eq_none
      show p.length ≤ idx3 i j k p.length (m+3)
      unfold idx3
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    rw [e1, e2]

def idx4 (i j k l N : ℕ) : ℕ → ℕ := fun t => if t = 0 then i else if t = 1 then j else if t = 2 then k else if t = 3 then l else t + N

theorem sub4' {a b c d : ℕ} {p : List ℕ} (i j k l : ℕ) (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < p.length)
    (ha : p.getD i 0 = a) (hb : p.getD j 0 = b) (hc : p.getD k 0 = c) (hd : p.getD l 0 = d) : [a, b, c, d] <+ p := by
  have mono : StrictMono (idx4 i j k l p.length) := by
    intro x y hxy
    unfold idx4
    split_ifs <;> omega
  let f : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono (idx4 i j k l p.length) mono
  apply sublist_of_orderEmbedding_getElem?_eq f
  intro t
  have hi : i < p.length := by omega
  have hj : j < p.length := by omega
  have hk : k < p.length := by omega
  have key : ∀ u v, u < p.length → p.getD u 0 = v → some v = p[u]? := by
    intro u v hu hv
    rw [getElem?_eq_getElem hu, ← hv, getD_eq_getElem _ _ hu]
  match t with
  | 0 => exact key i a hi ha
  | 1 => exact key j b hj hb
  | 2 => exact key k c hk hc
  | 3 => exact key l d hl hd
  | (m+4) =>
    have e1 : ([a,b,c,d])[m+4]? = none := List.getElem?_eq_none (by simp)
    have e2 : p[(f (m+4))]? = none := by
      apply List.getElem?_eq_none
      show p.length ≤ idx4 i j k l p.length (m+4)
      unfold idx4
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    rw [e1, e2]

/-! Permutation basics -/
theorem perm_len {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) : p.length = n := by
  rw [hp.length_eq, length_range']
theorem perm_nodup {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) : p.Nodup :=
  (hp.nodup_iff).2 (nodup_range' _)
theorem perm_mem {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) (x : ℕ) :
    x ∈ p ↔ 1 ≤ x ∧ x ≤ n := by
  rw [hp.mem_iff, mem_range']; constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
theorem perm_getD_bounds {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) (i : ℕ) (hi : i < p.length) :
    1 ≤ p.getD i 0 ∧ p.getD i 0 ≤ n := (perm_mem hp _).1 (getD_mem p i hi)

/-! Pattern occurrence characterizations -/
theorem occ321_iff (p : List ℕ) : EggeFishburnEq40.occurs [3, 2, 1] p ↔
    ∃ i j k, i < j ∧ j < k ∧ k < p.length ∧ p.getD k 0 < p.getD j 0 ∧ p.getD j 0 < p.getD i 0 := by
  unfold EggeFishburnEq40.occurs
  simp only [show ([3, 2, 1] : List ℕ).foldr max 0 = 3 from by decide]
  constructor
  · rintro ⟨v, hmono, -, hsub⟩
    simp at hsub
    obtain ⟨i, j, k, hij, hjk, hk, hi, hj, hk'⟩ := sub3 hsub
    have m1 := hmono 1 (by omega) (by omega)
    have m2 := hmono 2 (by omega) (by omega)
    norm_num at m1 m2
    exact ⟨i, j, k, hij, hjk, hk, by omega, by omega⟩
  · rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
    refine ⟨fun r => if r ≤ 1 then p.getD k 0 else if r = 2 then p.getD j 0 else p.getD i 0, ?_, ?_, ?_⟩
    · intro r hr1 hr2
      have : r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl
      · show p.getD k 0 < p.getD j 0
        omega
      · show p.getD j 0 < p.getD i 0
        omega
    · intro r hr1 hr2
      have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl
      · simpa using getD_mem p k hk
      · simp; exact getD_mem p j (by omega)
      · simp; exact getD_mem p i (by omega)
    · simp [getD_eq_getElem?_getD]
      exact sub3' i j k hij hjk hk (by simp) (by simp) (by simp)

def val4 (w x y z : ℕ) : ℕ → ℕ := fun r => if r ≤ 1 then w else if r = 2 then x else if r = 3 then y else z

theorem occ3142_iff (p : List ℕ) : EggeFishburnEq40.occurs [3, 1, 4, 2] p ↔
    ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < p.length ∧
      p.getD j 0 < p.getD l 0 ∧ p.getD l 0 < p.getD i 0 ∧ p.getD i 0 < p.getD k 0 := by
  unfold EggeFishburnEq40.occurs
  simp only [show ([3, 1, 4, 2] : List ℕ).foldr max 0 = 4 from by decide]
  constructor
  · rintro ⟨v, hmono, -, hsub⟩
    simp at hsub
    obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hi, hj, hk, hl'⟩ := sub4 hsub
    have m1 := hmono 1 (by omega) (by omega)
    have m2 := hmono 2 (by omega) (by omega)
    have m3 := hmono 3 (by omega) (by omega)
    norm_num at m1 m2 m3
    exact ⟨i, j, k, l, hij, hjk, hkl, hl, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
    refine ⟨val4 (p.getD j 0) (p.getD l 0) (p.getD i 0) (p.getD k 0), ?_, ?_, ?_⟩
    · intro r hr1 hr2
      have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl
      · show p.getD j 0 < p.getD l 0; omega
      · show p.getD l 0 < p.getD i 0; omega
      · show p.getD i 0 < p.getD k 0; omega
    · intro r hr1 hr2
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact getD_mem p j (by omega)
      · exact getD_mem p l (by omega)
      · exact getD_mem p i (by omega)
      · exact getD_mem p k (by omega)
    · simp [val4]
      exact sub4' i j k l hij hjk hkl hl (by simp [val4]) (by simp [val4]) (by simp [val4]) (by simp [val4])

theorem occ2143_iff (p : List ℕ) : EggeFishburnEq40.occurs [2, 1, 4, 3] p ↔
    ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < p.length ∧
      p.getD j 0 < p.getD i 0 ∧ p.getD i 0 < p.getD l 0 ∧ p.getD l 0 < p.getD k 0 := by
  unfold EggeFishburnEq40.occurs
  simp only [show ([2, 1, 4, 3] : List ℕ).foldr max 0 = 4 from by decide]
  constructor
  · rintro ⟨v, hmono, -, hsub⟩
    simp at hsub
    obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hi, hj, hk, hl'⟩ := sub4 hsub
    have m1 := hmono 1 (by omega) (by omega)
    have m2 := hmono 2 (by omega) (by omega)
    have m3 := hmono 3 (by omega) (by omega)
    norm_num at m1 m2 m3
    exact ⟨i, j, k, l, hij, hjk, hkl, hl, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
    refine ⟨val4 (p.getD j 0) (p.getD i 0) (p.getD l 0) (p.getD k 0), ?_, ?_, ?_⟩
    · intro r hr1 hr2
      have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl
      · show p.getD j 0 < p.getD i 0; omega
      · show p.getD i 0 < p.getD l 0; omega
      · show p.getD l 0 < p.getD k 0; omega
    · intro r hr1 hr2
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact getD_mem p j (by omega)
      · exact getD_mem p i (by omega)
      · exact getD_mem p l (by omega)
      · exact getD_mem p k (by omega)
    · simp [val4]
      exact sub4' i j k l hij hjk hkl hl (by simp [val4]) (by simp [val4]) (by simp [val4]) (by simp [val4])

theorem occ1423_iff (p : List ℕ) : EggeFishburnEq40.occurs [1, 4, 2, 3] p ↔
    ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < p.length ∧
      p.getD i 0 < p.getD k 0 ∧ p.getD k 0 < p.getD l 0 ∧ p.getD l 0 < p.getD j 0 := by
  unfold EggeFishburnEq40.occurs
  simp only [show ([1, 4, 2, 3] : List ℕ).foldr max 0 = 4 from by decide]
  constructor
  · rintro ⟨v, hmono, -, hsub⟩
    simp at hsub
    obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hi, hj, hk, hl'⟩ := sub4 hsub
    have m1 := hmono 1 (by omega) (by omega)
    have m2 := hmono 2 (by omega) (by omega)
    have m3 := hmono 3 (by omega) (by omega)
    norm_num at m1 m2 m3
    exact ⟨i, j, k, l, hij, hjk, hkl, hl, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
    refine ⟨val4 (p.getD i 0) (p.getD k 0) (p.getD l 0) (p.getD j 0), ?_, ?_, ?_⟩
    · intro r hr1 hr2
      have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl
      · show p.getD i 0 < p.getD k 0; omega
      · show p.getD k 0 < p.getD l 0; omega
      · show p.getD l 0 < p.getD j 0; omega
    · intro r hr1 hr2
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact getD_mem p i (by omega)
      · exact getD_mem p k (by omega)
      · exact getD_mem p l (by omega)
      · exact getD_mem p j (by omega)
    · simp [val4]
      exact sub4' i j k l hij hjk hkl hl (by simp [val4]) (by simp [val4]) (by simp [val4]) (by simp [val4])

theorem occ3124_iff (p : List ℕ) : EggeFishburnEq40.occurs [3, 1, 2, 4] p ↔
    ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < p.length ∧
      p.getD j 0 < p.getD k 0 ∧ p.getD k 0 < p.getD i 0 ∧ p.getD i 0 < p.getD l 0 := by
  unfold EggeFishburnEq40.occurs
  simp only [show ([3, 1, 2, 4] : List ℕ).foldr max 0 = 4 from by decide]
  constructor
  · rintro ⟨v, hmono, -, hsub⟩
    simp at hsub
    obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hi, hj, hk, hl'⟩ := sub4 hsub
    have m1 := hmono 1 (by omega) (by omega)
    have m2 := hmono 2 (by omega) (by omega)
    have m3 := hmono 3 (by omega) (by omega)
    norm_num at m1 m2 m3
    exact ⟨i, j, k, l, hij, hjk, hkl, hl, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
    refine ⟨val4 (p.getD j 0) (p.getD k 0) (p.getD i 0) (p.getD l 0), ?_, ?_, ?_⟩
    · intro r hr1 hr2
      have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl
      · show p.getD j 0 < p.getD k 0; omega
      · show p.getD k 0 < p.getD i 0; omega
      · show p.getD i 0 < p.getD l 0; omega
    · intro r hr1 hr2
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact getD_mem p j (by omega)
      · exact getD_mem p k (by omega)
      · exact getD_mem p i (by omega)
      · exact getD_mem p l (by omega)
    · simp [val4]
      exact sub4' i j k l hij hjk hkl hl (by simp [val4]) (by simp [val4]) (by simp [val4]) (by simp [val4])

theorem occ4123_iff (p : List ℕ) : EggeFishburnEq40.occurs [4, 1, 2, 3] p ↔
    ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < p.length ∧
      p.getD j 0 < p.getD k 0 ∧ p.getD k 0 < p.getD l 0 ∧ p.getD l 0 < p.getD i 0 := by
  unfold EggeFishburnEq40.occurs
  simp only [show ([4, 1, 2, 3] : List ℕ).foldr max 0 = 4 from by decide]
  constructor
  · rintro ⟨v, hmono, -, hsub⟩
    simp at hsub
    obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hi, hj, hk, hl'⟩ := sub4 hsub
    have m1 := hmono 1 (by omega) (by omega)
    have m2 := hmono 2 (by omega) (by omega)
    have m3 := hmono 3 (by omega) (by omega)
    norm_num at m1 m2 m3
    exact ⟨i, j, k, l, hij, hjk, hkl, hl, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
    refine ⟨val4 (p.getD j 0) (p.getD k 0) (p.getD l 0) (p.getD i 0), ?_, ?_, ?_⟩
    · intro r hr1 hr2
      have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl
      · show p.getD j 0 < p.getD k 0; omega
      · show p.getD k 0 < p.getD l 0; omega
      · show p.getD l 0 < p.getD i 0; omega
    · intro r hr1 hr2
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact getD_mem p j (by omega)
      · exact getD_mem p k (by omega)
      · exact getD_mem p l (by omega)
      · exact getD_mem p i (by omega)
    · simp [val4]
      exact sub4' i j k l hij hjk hkl hl (by simp [val4]) (by simp [val4]) (by simp [val4]) (by simp [val4])

/-! Lifting: prepend 1 and shift values up by one. -/
def lift (q : List ℕ) : List ℕ := 1 :: q.map (· + 1)
def unlift (p : List ℕ) : List ℕ := p.tail.map (· - 1)

theorem range'_map_add (s l c : ℕ) : (List.range' s l).map (· + c) = List.range' (s + c) l := by
  rw [range'_eq_map_range, range'_eq_map_range, List.map_map]
  congr 1
  funext x
  simp; omega

theorem range'_map_sub (s l c : ℕ) (h : c ≤ s) : (List.range' s l).map (· - c) = List.range' (s - c) l := by
  rw [range'_eq_map_range, range'_eq_map_range, List.map_map]
  congr 1
  funext x
  simp; omega

theorem lift_length (q : List ℕ) : (lift q).length = q.length + 1 := by simp [lift]
theorem lift_zero (q : List ℕ) : (lift q).getD 0 0 = 1 := rfl
theorem lift_succ (q : List ℕ) (t : ℕ) (ht : t < q.length) : (lift q).getD (t + 1) 0 = q.getD t 0 + 1 := by
  show (q.map (· + 1)).getD t 0 = _
  rw [getD_eq_getElem _ _ (by simpa using ht), getD_eq_getElem _ _ ht, List.getElem_map]

theorem unlift_lift (q : List ℕ) : unlift (lift q) = q := by
  simp [unlift, lift, List.map_map, Function.comp_def]

theorem lift_range' (m : ℕ) : lift (List.range' 1 m) = List.range' 1 (m + 1) := by
  simp only [lift]
  rw [List.range'_succ, range'_map_add]

theorem lift_perm {m : ℕ} {q : List ℕ} (hq : q.Perm (List.range' 1 m)) :
    (lift q).Perm (List.range' 1 (m + 1)) := by
  rw [← lift_range']
  exact (hq.map _).cons 1

theorem cons_tail_of_getD {p : List ℕ} (hl : 0 < p.length) (h0 : p.getD 0 0 = 1) : p = 1 :: p.tail := by
  rw [getD_eq_getElem _ _ hl] at h0
  conv_lhs => rw [← List.cons_head_tail (l := p) (List.ne_nil_of_length_pos hl)]
  rw [List.head_eq_getElem, h0]

theorem unlift_perm {m : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 (m + 1))) (h0 : p.getD 0 0 = 1) :
    (unlift p).Perm (List.range' 1 m) := by
  have hl : 0 < p.length := by rw [perm_len hp]; omega
  have hcons := cons_tail_of_getD hl h0
  have h2 : (1 :: p.tail).Perm (1 :: List.range' 2 m) := by
    rw [← hcons]
    have hr : List.range' 1 (m + 1) = 1 :: List.range' 2 m := List.range'_succ
    rw [hr] at hp
    exact hp
  have h3 : p.tail.Perm (List.range' 2 m) := (List.perm_cons 1).1 h2
  have h4 := h3.map (· - 1)
  rw [range'_map_sub 2 m 1 (by omega)] at h4
  simpa [unlift] using h4

theorem lift_unlift {m : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 (m + 1))) (h0 : p.getD 0 0 = 1) :
    lift (unlift p) = p := by
  have hl : 0 < p.length := by rw [perm_len hp]; omega
  have hcons := cons_tail_of_getD hl h0
  have hmem : ∀ x ∈ p.tail, 2 ≤ x := by
    intro x hx
    have hxp : x ∈ p := by rw [hcons]; exact List.mem_cons_of_mem _ hx
    have := (perm_mem hp x).1 hxp
    have hx1 : x ≠ 1 := by
      intro e
      have nd := perm_nodup hp
      rw [hcons] at nd
      exact (List.nodup_cons.1 nd).1 (e ▸ hx)
    omega
  have hmap : p.tail.map ((· + 1) ∘ (· - 1)) = p.tail := by
    conv_rhs => rw [← List.map_id p.tail]
    apply List.map_congr_left
    intro x hx
    have := hmem x hx
    simp; omega
  show 1 :: (p.tail.map (· - 1)).map (· + 1) = p
  rw [List.map_map, hmap]
  exact hcons.symm

/-! Fishburn under lifting -/
theorem fish_lift_iff (q : List ℕ) : EggeFishburnEq40.isFishburn (lift q) ↔ EggeFishburnEq40.isFishburn q := by
  unfold EggeFishburnEq40.isFishburn
  constructor
  · intro h i j hij hj
    have := h (i + 1) (j + 1) (by omega) (by rw [lift_length]; omega)
    rw [lift_succ q i (by omega), lift_succ q j (by omega), lift_succ q (i + 1) (by omega)] at this
    intro hc; exact this ⟨by omega, by omega⟩
  · intro h i j hij hj
    rw [lift_length] at hj
    cases i with
    | zero =>
      rw [lift_zero]
      have hb : 1 ≤ (lift q).getD j 0 := by
        cases j with
        | zero => omega
        | succ t => rw [lift_succ q t (by omega)]; omega
      intro hc; omega
    | succ t =>
      cases j with
      | zero => omega
      | succ u =>
        have := h t u (by omega) (by omega)
        rw [lift_succ q t (by omega), lift_succ q u (by omega),
          show t + 1 + 1 = (t + 1) + 1 by omega, lift_succ q (t + 1) (by omega)]
        intro hc; exact this ⟨by omega, by omega⟩

/-! Patterns not starting with rank 1 are preserved by lifting. -/
theorem lift_mem_iff (q : List ℕ) (x : ℕ) : x ∈ lift q ↔ x = 1 ∨ ∃ y ∈ q, x = y + 1 := by
  simp only [lift, List.mem_cons, List.mem_map]
  constructor
  · rintro (h | ⟨y, hy, he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, he.symm⟩
  · rintro (h | ⟨y, hy, he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, he.symm⟩

theorem occ_lift_fwd (pat q : List ℕ) (h : EggeFishburnEq40.occurs pat q) :
    EggeFishburnEq40.occurs pat (lift q) := by
  unfold EggeFishburnEq40.occurs at *
  obtain ⟨v, hm, hmem, hsub⟩ := h
  refine ⟨fun r => v r + 1, fun r h1 h2 => by have := hm r h1 h2; dsimp only; omega, ?_, ?_⟩
  · intro r h1 h2
    exact (lift_mem_iff q _).2 (Or.inr ⟨v r, hmem r h1 h2, rfl⟩)
  · have := hsub.map (· + 1)
    have e : pat.map ((fun x => x + 1) ∘ v) <+ lift q := by
      show _ <+ 1 :: q.map (· + 1)
      convert this.cons 1 using 1
      simp [Function.comp_def]
    have em : pat.map (fun x => v x + 1) = pat.map ((fun x => x + 1) ∘ v) := by
      simp [Function.comp_def]
    rw [em]
    exact e

theorem mono_chain (v : ℕ → ℕ) (R : ℕ) (hm : ∀ r, 1 ≤ r → r < R → v r < v (r + 1)) :
    ∀ a b, 1 ≤ a → a < b → b ≤ R → v a < v b := by
  intro a b ha hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a < b
    · have := ih h (by omega)
      have := hm b (by omega) (by omega)
      omega
    · have hba : b = a := by omega
      rw [hba]
      exact hm a ha (by omega)

theorem lift_pos (q : List ℕ) (t : ℕ) (ht : t < (lift q).length) : 1 ≤ (lift q).getD t 0 := by
  cases t with
  | zero => rw [lift_zero]
  | succ t => rw [lift_succ q t (by rw [lift_length] at ht; omega)]; omega

theorem sub_cons_of_not_mem {a : ℕ} {l t : List ℕ} (h : l <+ a :: t) (ha : a ∉ l) : l <+ t := by
  rw [List.sublist_cons_iff] at h
  rcases h with h | ⟨l', hl', -⟩
  · exact h
  · exfalso; apply ha; rw [hl']; simp

theorem occ_lift_bwd {m : ℕ} (pat q : List ℕ) (hq : q.Perm (List.range' 1 m)) (hone : 1 ∈ pat) (hc : 2 ≤ pat.getD 0 0)
    (hrank : ∀ x ∈ pat, 1 ≤ x ∧ x ≤ pat.foldr max 0)
    (h : EggeFishburnEq40.occurs pat (lift q)) : EggeFishburnEq40.occurs pat q := by
  unfold EggeFishburnEq40.occurs at *
  obtain ⟨v, hm, hmem, hsub⟩ := h
  set R := pat.foldr max 0 with hR
  have hpne : pat ≠ [] := by
    intro e; rw [e] at hc; simp at hc
  have hlen : 0 < pat.length := List.length_pos_of_ne_nil hpne
  have hx0 : pat.getD 0 0 ∈ pat := getD_mem pat 0 hlen
  obtain ⟨hs1, hsR⟩ := hrank _ hx0
  have hR1 : 1 ≤ R := by omega
  have hfirst : v 1 < v (pat.getD 0 0) := mono_chain v R hm 1 _ (by omega) (by omega) hsR
  have hv1mem : v 1 ∈ lift q := hmem 1 (by omega) hR1
  have hv1 : 1 ≤ v 1 := by
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hv1mem
    have htlt : t < (lift q).length := by
      by_contra hc'
      rw [List.getElem?_eq_none (by omega)] at ht; simp at ht
    have := lift_pos q t htlt
    rw [getD_eq_getElem?_getD, ht] at this
    simpa using this
  -- all entries of q are ≥ 1, so 1 occurs only at the head of lift q
  have hq1 : ∀ y ∈ q, 1 ≤ y := fun y hy => ((perm_mem hq y).1 hy).1
  have hhead : pat.map v = v (pat.getD 0 0) :: pat.tail.map v := by
    conv_lhs => rw [← List.cons_head_tail hpne]
    rw [List.head_eq_getElem, ← getD_eq_getElem pat 0 hlen]
    simp
  have hnot : 1 ∉ pat.map v := by
    intro hmem1
    -- 1 in the image means the image starts with 1
    have hstarts : ∃ rest, pat.map v = 1 :: rest := by
      have hs := hsub
      change pat.map v <+ 1 :: q.map (· + 1) at hs
      rw [List.sublist_cons_iff] at hs
      rcases hs with hs | ⟨rest, hrest, -⟩
      · exfalso
        obtain ⟨y, hy, hye⟩ := List.mem_map.1 (hs.subset hmem1)
        have := hq1 y hy
        omega
      · exact ⟨rest, hrest⟩
    obtain ⟨rest, hrest⟩ := hstarts
    rw [hhead] at hrest
    have : v (pat.getD 0 0) = 1 := (List.cons.inj hrest).1
    omega
  have htail : pat.map v <+ q.map (· + 1) := by
    apply sub_cons_of_not_mem (a := 1) _ hnot
    exact hsub
  -- values are ≥ 2
  have hv2 : ∀ r, 1 ≤ r → r ≤ R → 2 ≤ v r := by
    intro r h1 hr
    rcases (lift_mem_iff q _).1 (hmem r h1 hr) with e | ⟨y, hy, e⟩
    · exfalso
      apply hnot
      -- v r = 1 forces r = 1, and rank 1 occurs in pat
      have hr : r = 1 := by
        by_contra hne
        have := mono_chain v R hm 1 r (by omega) (by omega) hr
        omega
      refine List.mem_map.2 ⟨1, hone, ?_⟩
      rw [hr] at e; exact e
    · have := hq1 y hy; omega
  refine ⟨fun r => v r - 1, ?_, ?_, ?_⟩
  · intro r h1 h2
    have a := hm r h1 h2
    have b1 := hv2 r h1 (by omega)
    dsimp only
    omega
  · intro r h1 h2
    have b1 := hv2 r h1 h2
    rcases (lift_mem_iff q _).1 (hmem r h1 h2) with e | ⟨y, hy, e⟩
    · omega
    · dsimp only; rw [show v r - 1 = y by omega]; exact hy
  · have hmap : (pat.map v).map (· - 1) = pat.map (fun r => v r - 1) := by
      simp [List.map_map, Function.comp_def]
    have := htail.map (· - 1)
    rw [hmap] at this
    have hq : (q.map (· + 1)).map (· - 1) = q := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (l := q)]
      rfl
    rwa [hq] at this

/-! One is in position 0 or 1 for Fishburn permutations avoiding 321. -/
theorem ef_one_pos {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (hf : EggeFishburnEq40.isFishburn p) (h321 : ¬ EggeFishburnEq40.occurs [3, 2, 1] p)
    (hn : 1 ≤ n) :
    p.getD 0 0 = 1 ∨ p.getD 1 0 = 1 := by
  have hlen : p.length = n := perm_len hp
  have h1mem : 1 ∈ p := (perm_mem hp 1).2 ⟨by omega, hn⟩
  set t := p.idxOf 1 with ht
  have htlt : t < p.length := idxOf_lt_length_of_mem h1mem
  have htg : p.getD t 0 = 1 := idx_getD 1 p h1mem
  by_contra hc
  push Not at hc
  have ht2 : 2 ≤ t := by
    by_contra h
    have : t = 0 ∨ t = 1 := by omega
    rcases this with h0 | h1
    · apply hc.1; rw [← htg, h0]
    · apply hc.2; rw [h1] at htg; exact htg
  have h0 : 0 < p.length := by omega
  have h1 : 1 < p.length := by omega
  have hx := perm_getD_bounds hp 0 h0
  have hy := perm_getD_bounds hp 1 h1
  have hx1 : p.getD 0 0 ≠ 1 := hc.1
  have hy1 : p.getD 1 0 ≠ 1 := hc.2
  by_cases hxy : p.getD 1 0 < p.getD 0 0
  · apply h321
    rw [occ321_iff]
    exact ⟨0, 1, t, by omega, by omega, htlt, by omega, hxy⟩
  · -- x < y, then x - 1 lies to the right of y
    have hx2 : 2 ≤ p.getD 0 0 := by omega
    have hxy' : p.getD 0 0 < p.getD 1 0 := by
      have hne : p.getD 0 0 ≠ p.getD 1 0 := fun e => by
        have := nd_getD p (perm_nodup hp) 0 1 h0 h1 e; omega
      omega
    have hxm : p.getD 0 0 - 1 ∈ p := (perm_mem hp _).2 ⟨by omega, by omega⟩
    set u := p.idxOf (p.getD 0 0 - 1) with hu
    have hult : u < p.length := idxOf_lt_length_of_mem hxm
    have hug : p.getD u 0 = p.getD 0 0 - 1 := idx_getD _ p hxm
    have hu1 : 1 < u := by
      by_contra hle
      have : u = 0 ∨ u = 1 := by omega
      rcases this with h | h
      · rw [h] at hug; omega
      · rw [h] at hug; omega
    have hfu := hf 0 u (by omega) hult
    apply hfu
    constructor
    · show p.getD 0 0 = p.getD u 0 + 1
      omega
    · show p.getD u 0 + 1 < p.getD (0 + 1) 0
      have e01 : p.getD (0 + 1) 0 = p.getD 1 0 := rfl
      omega

/-! Family 1: F(321, 3142, 2143). -/
theorem list_ext_getD {p q : List ℕ} (hl : p.length = q.length)
    (h : ∀ i, i < p.length → p.getD i 0 = q.getD i 0) : p = q := by
  apply List.ext_getElem hl
  intro i hi1 hi2
  have := h i hi1
  rwa [getD_eq_getElem _ _ hi1, getD_eq_getElem _ _ hi2] at this

theorem rg_getD (s l i : ℕ) (hi : i < l) : (List.range' s l).getD i 0 = s + i := by
  rw [getD_eq_getElem?_getD, rg_getElem?, ite_eq_left hi]; rfl

def F1 (n k : ℕ) : List ℕ := [k, 1] ++ List.range' 2 (k - 2) ++ List.range' (k + 1) (n - k)

theorem F1_length (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : (F1 n k).length = n := by
  simp [F1]; omega

theorem getD_of_getElem?' {l : List ℕ} {i v : ℕ} (h : l[i]? = some v) : l.getD i 0 = v := by
  rw [getD_eq_getElem?_getD, h]; rfl

theorem app_getElem?' (l₁ l₂ : List ℕ) (i : ℕ) :
    (l₁ ++ l₂)[i]? = if i < l₁.length then l₁[i]? else l₂[i - l₁.length]? := by
  by_cases h : i < l₁.length
  · rw [ite_eq_left h]; exact List.getElem?_append_left h
  · rw [ite_eq_right h]; exact List.getElem?_append_right (by omega)

theorem pair_getElem? (k t : ℕ) : ([k, 1] : List ℕ)[t]? = if t = 0 then some k else if t = 1 then some 1 else none := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | (u+2) => simp

theorem F1_getElem? (n k t : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (F1 n k)[t]? = if t < n then some (if t = 0 then k else if t ≤ k - 1 then t else t + 1) else none := by
  unfold F1
  simp only [app_getElem?', rg_getElem?, length_append, length_range', length_cons, length_nil, pair_getElem?]
  split_ifs <;> simp_all <;> omega

theorem F1_getD (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (t : ℕ) (ht : t < n) :
    (F1 n k).getD t 0 = if t = 0 then k else if t ≤ k - 1 then t else t + 1 := by
  apply getD_of_getElem?'
  rw [F1_getElem? n k t hk hkn, ite_eq_left ht]

theorem nodup_of_getD_inj {l : List ℕ} (h : ∀ i j, i < l.length → j < l.length → l.getD i 0 = l.getD j 0 → i = j) :
    l.Nodup := by
  rw [nodup_iff_injective_getElem]
  intro i j e
  have e' : l.getD (i : ℕ) 0 = l.getD (j : ℕ) 0 := by
    rw [getD_eq_getElem _ _ i.2, getD_eq_getElem _ _ j.2]; exact e
  exact Fin.ext (h i j i.2 j.2 e')

theorem perm_of_nodup_mem {l₁ l₂ : List ℕ} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  rw [List.perm_iff_count]
  intro a
  by_cases ha : a ∈ l₁
  · rw [List.count_eq_one_of_mem h1 ha, List.count_eq_one_of_mem h2 ((h a).1 ha)]
  · rw [List.count_eq_zero.2 ha, List.count_eq_zero.2 (fun hb => ha ((h a).2 hb))]

theorem getD_eq_of_getElem? {l : List ℕ} {i x : ℕ} (h : l[i]? = some x) : l.getD i 0 = x ∧ i < l.length := by
  have hi : i < l.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; simp at h
  refine ⟨?_, hi⟩
  rw [getD_eq_getElem?_getD, h]; rfl

theorem perm_of_nodup_sub {l₁ l₂ : List ℕ} (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hs : ∀ x ∈ l₁, x ∈ l₂)
    (hl : l₁.length = l₂.length) : l₁.Perm l₂ := by
  apply (List.perm_ext_iff_of_nodup h1 h2).2
  intro a
  constructor
  · exact hs a
  · intro ha
    by_contra hna
    have hsub : l₁.toFinset ⊆ l₂.toFinset.erase a := by
      intro y hy
      rw [List.mem_toFinset] at hy
      refine Finset.mem_erase.2 ⟨?_, List.mem_toFinset.2 (hs y hy)⟩
      rintro rfl; exact hna hy
    have c1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (List.mem_toFinset.2 ha), List.toFinset_card_of_nodup h1,
      List.toFinset_card_of_nodup h2] at c1
    have : 0 < l₂.length := List.length_pos_of_mem ha
    omega

/-! Family G1: `[1..a-1] ++ [b] ++ [a..b-1] ++ [b+1..n]`, for `1 ≤ a ≤ b ≤ n`. -/
def G1 (n a b : ℕ) : List ℕ :=
  List.range' 1 (a - 1) ++ [b] ++ List.range' a (b - a) ++ List.range' (b + 1) (n - b)

theorem G1_length (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) : (G1 n a b).length = n := by
  simp [G1]; omega

theorem G1_getElem? (n a b t : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    (G1 n a b)[t]? = if t < n then
      some (if t + 1 < a then t + 1 else if t + 1 = a then b else if t < b then t else t + 1) else none := by
  unfold G1
  simp only [app_getElem?', rg_getElem?, length_append, length_range', length_cons, length_nil,
    List.getElem?_cons_zero]
  have hs : ([b] : List ℕ)[t - (a - 1)]? = if t - (a - 1) = 0 then some b else none := by
    match t - (a - 1) with
    | 0 => rfl
    | (u+1) => simp
  rw [hs]
  split_ifs <;> simp_all <;> omega

theorem G1_getD (n a b t : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) (ht : t < n) :
    (G1 n a b).getD t 0 =
      if t + 1 < a then t + 1 else if t + 1 = a then b else if t < b then t else t + 1 := by
  apply getD_of_getElem?'
  rw [G1_getElem? n a b t ha hab hbn, ite_eq_left ht]

theorem G1_perm (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) : (G1 n a b).Perm (List.range' 1 n) := by
  have hlen : (G1 n a b).length = n := G1_length n a b ha hab hbn
  have hnd : (G1 n a b).Nodup := by
    apply nodup_of_getD_inj
    intro i j hi hj e
    rw [hlen] at hi hj
    rw [G1_getD n a b i ha hab hbn hi, G1_getD n a b j ha hab hbn hj] at e
    split_ifs at e <;> omega
  apply perm_of_nodup_sub hnd (nodup_range' _)
  · intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨hg, hilt⟩ := getD_eq_of_getElem? hi
    rw [hlen] at hilt
    rw [G1_getD n a b i ha hab hbn hilt] at hg
    rw [mem_range']
    split_ifs at hg <;> exact ⟨x - 1, by omega, by omega⟩
  · rw [hlen, length_range']

/-! Generic structural lemmas -/
theorem sorted_of_step {p : List ℕ} (d e : ℕ)
    (h : ∀ t, d ≤ t → t + 1 < e → p.getD t 0 < p.getD (t + 1) 0) :
    ∀ i j, d ≤ i → i < j → j < e → p.getD i 0 < p.getD j 0 := by
  intro i j
  induction j with
  | zero => intro _ hij; omega
  | succ j ih =>
    intro hdi hij hje
    by_cases hlt : i < j
    · have := ih hdi hlt (by omega)
      have := h j (by omega) (by omega)
      omega
    · have heq : j = i := by omega
      have hs := h j (by omega) (by omega)
      rw [← heq]
      exact hs

theorem av321_of_split {p : List ℕ} (d : ℕ)
    (h1 : ∀ i j, i < j → j < d → p.getD i 0 < p.getD j 0)
    (h2 : ∀ i j, d ≤ i → i < j → j < p.length → p.getD i 0 < p.getD j 0) :
    ¬ EggeFishburnEq40.occurs [3, 2, 1] p := by
  rw [occ321_iff]
  rintro ⟨i, j, k, hij, hjk, hk, hkj, hji⟩
  by_cases hjd : j < d
  · have := h1 i j hij hjd; omega
  · have := h2 j k (by omega) hjk hk; omega

theorem fish_of_local {p : List ℕ}
    (h : ∀ i j, i + 1 < j → j < p.length → p.getD i 0 = p.getD j 0 + 1 →
      p.getD (i + 1) 0 ≤ p.getD i 0) : EggeFishburnEq40.isFishburn p := by
  intro i j hij hj hc
  have := h i j hij hj hc.1
  omega

/-! Family 1 properties -/
theorem G1_step (n a b t : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) (ht : t + 1 < n) (hne : t + 1 ≠ a) :
    (G1 n a b).getD t 0 < (G1 n a b).getD (t + 1) 0 := by
  rw [G1_getD n a b t ha hab hbn (by omega), G1_getD n a b (t + 1) ha hab hbn (by omega)]
  split_ifs <;> omega

theorem G1_sorted_left (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    ∀ i j, i < j → j < a - 1 → (G1 n a b).getD i 0 < (G1 n a b).getD j 0 := by
  intro i j hij hj
  have := sorted_of_step (p := G1 n a b) 0 (a - 1) (by
    intro t _ ht
    exact G1_step n a b t ha hab hbn (by omega) (by omega)) i j (by omega) hij hj
  exact this

theorem G1_sorted_right (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    ∀ i j, a - 1 ≤ i → i < j → j < (G1 n a b).length → (G1 n a b).getD i 0 < (G1 n a b).getD j 0 ∨ i = a - 1 := by
  intro i j hi hij hj
  rw [G1_length n a b ha hab hbn] at hj
  by_cases hia : i = a - 1
  · exact Or.inr hia
  · left
    have key : ∀ i j, a ≤ i → i < j → j < n → (G1 n a b).getD i 0 < (G1 n a b).getD j 0 := by
      apply sorted_of_step a n
      intro t ht1 ht2
      exact G1_step n a b t ha hab hbn ht2 (by omega)
    exact key i j (by omega) hij hj

theorem G1_av321 (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    ¬ EggeFishburnEq40.occurs [3, 2, 1] (G1 n a b) := by
  apply av321_of_split a
  · intro i j hij hj
    have hlen := G1_length n a b ha hab hbn
    rw [G1_getD n a b i ha hab hbn (by omega), G1_getD n a b j ha hab hbn (by omega)]
    split_ifs <;> omega
  · intro i j hi hij hj
    have hlen := G1_length n a b ha hab hbn
    have key : ∀ i j, a ≤ i → i < j → j < n → (G1 n a b).getD i 0 < (G1 n a b).getD j 0 := by
      apply sorted_of_step a n
      intro t ht1 ht2
      exact G1_step n a b t ha hab hbn ht2 (by omega)
    exact key i j hi hij (by omega)

theorem G1_fish (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    EggeFishburnEq40.isFishburn (G1 n a b) := by
  apply fish_of_local
  intro i j hij hj heq
  have hlen := G1_length n a b ha hab hbn
  rw [hlen] at hj
  rw [G1_getD n a b i ha hab hbn (by omega), G1_getD n a b j ha hab hbn hj] at heq
  -- determine i+1
  by_cases hi1 : i + 1 < n
  · rw [G1_getD n a b i ha hab hbn (by omega), G1_getD n a b (i + 1) ha hab hbn hi1]
    split_ifs at heq ⊢ <;> omega
  · omega

theorem G1_region (n a b t : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) (ht : t < n) :
    (t + 1 < a ∧ (G1 n a b).getD t 0 = t + 1) ∨
    (t + 1 = a ∧ (G1 n a b).getD t 0 = b) ∨
    (a ≤ t ∧ t < b ∧ (G1 n a b).getD t 0 = t) ∨
    (b ≤ t ∧ a < b ∧ (G1 n a b).getD t 0 = t + 1) ∨
    (b ≤ t ∧ a = b ∧ (G1 n a b).getD t 0 = t + 1) := by
  rw [G1_getD n a b t ha hab hbn ht]
  split_ifs <;> omega

theorem G1_av3142 (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    ¬ EggeFishburnEq40.occurs [3, 1, 4, 2] (G1 n a b) := by
  rw [occ3142_iff]
  rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  have hlen := G1_length n a b ha hab hbn
  have hi := G1_region n a b i ha hab hbn (by omega)
  have hj := G1_region n a b j ha hab hbn (by omega)
  have hk := G1_region n a b k ha hab hbn (by omega)
  have hl' := G1_region n a b l ha hab hbn (by omega)
  rcases hi with ⟨hiA, hiE⟩ | ⟨hiA, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ <;>
  rcases hj with ⟨hjA, hjE⟩ | ⟨hjA, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ <;>
  rcases hk with ⟨hkA, hkE⟩ | ⟨hkA, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ <;>
  rcases hl' with ⟨hlA, hlE⟩ | ⟨hlA, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ <;>
  omega

theorem G1_av2143 (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] (G1 n a b) := by
  rw [occ2143_iff]
  rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  have hlen := G1_length n a b ha hab hbn
  have hi := G1_region n a b i ha hab hbn (by omega)
  have hj := G1_region n a b j ha hab hbn (by omega)
  have hk := G1_region n a b k ha hab hbn (by omega)
  have hl' := G1_region n a b l ha hab hbn (by omega)
  rcases hi with ⟨hiA, hiE⟩ | ⟨hiA, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ <;>
  rcases hj with ⟨hjA, hjE⟩ | ⟨hjA, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ <;>
  rcases hk with ⟨hkA, hkE⟩ | ⟨hkA, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ <;>
  rcases hl' with ⟨hlA, hlE⟩ | ⟨hlA, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ <;>
  omega

/-! Family G3 -/
def G3 (n a b : ℕ) : List ℕ :=
  if a = b then List.range' 1 n else
  List.range' 1 (a - 1) ++ [b, a] ++ List.range' (b + 1) (n - b) ++ List.range' (a + 1) (b - a - 1)

theorem pair2_getElem? (b a t : ℕ) : ([b, a] : List ℕ)[t]? = if t = 0 then some b else if t = 1 then some a else none := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | (u+2) => simp

theorem G3_length (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) : (G3 n a b).length = n := by
  unfold G3; split_ifs <;> simp <;> omega

theorem G3_getElem? (n a b t : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    (G3 n a b)[t]? = if t < n then
      some (if a = b then t + 1 else if t + 1 < a then t + 1 else if t + 1 = a then b else if t = a then a
        else if t ≤ a + n - b then t + b - a else t + b - n) else none := by
  unfold G3
  by_cases hab' : a = b
  · rw [ite_eq_left hab']
    simp only [rg_getElem?]
    split_ifs <;> simp_all <;> omega
  · rw [ite_eq_right hab']
    simp only [app_getElem?', rg_getElem?, length_append, length_range', pair2_getElem?]
    split_ifs <;> simp_all <;> omega

theorem G3_getD (n a b t : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) (ht : t < n) :
    (G3 n a b).getD t 0 = if a = b then t + 1 else if t + 1 < a then t + 1 else if t + 1 = a then b else if t = a then a
        else if t ≤ a + n - b then t + b - a else t + b - n := by
  apply getD_of_getElem?'
  rw [G3_getElem? n a b t ha hab hbn, ite_eq_left ht]

theorem G3_perm (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) : (G3 n a b).Perm (List.range' 1 n) := by
  have hlen : (G3 n a b).length = n := G3_length n a b ha hab hbn
  have hnd : (G3 n a b).Nodup := by
    apply nodup_of_getD_inj
    intro i j hi hj e
    rw [hlen] at hi hj
    rw [G3_getD n a b i ha hab hbn hi, G3_getD n a b j ha hab hbn hj] at e
    split_ifs at e <;> omega
  apply perm_of_nodup_sub hnd (nodup_range' _)
  · intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨hg, hilt⟩ := getD_eq_of_getElem? hi
    rw [hlen] at hilt
    rw [G3_getD n a b i ha hab hbn hilt] at hg
    rw [mem_range']
    split_ifs at hg <;> exact ⟨x - 1, by omega, by omega⟩
  · rw [hlen, length_range']

theorem G3_region (n a b t : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) (ht : t < n) :
    (a = b ∧ (G3 n a b).getD t 0 = t + 1) ∨
    (a < b ∧ t + 1 < a ∧ (G3 n a b).getD t 0 = t + 1) ∨
    (a < b ∧ t + 1 = a ∧ (G3 n a b).getD t 0 = b) ∨
    (a < b ∧ t = a ∧ (G3 n a b).getD t 0 = a) ∨
    (a < b ∧ a < t ∧ t ≤ a + n - b ∧ (G3 n a b).getD t 0 = t + b - a) ∨
    (a < b ∧ a + n - b < t ∧ (G3 n a b).getD t 0 = t + b - n) := by
  rw [G3_getD n a b t ha hab hbn ht]
  split_ifs <;> omega

theorem G3_fish (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    EggeFishburnEq40.isFishburn (G3 n a b) := by
  apply fish_of_local
  intro i j hij hj heq
  have hlen := G3_length n a b ha hab hbn
  rw [hlen] at hj
  have hi1 : i + 1 < n := by omega
  rw [G3_getD n a b i ha hab hbn (by omega), G3_getD n a b j ha hab hbn hj] at heq
  rw [G3_getD n a b i ha hab hbn (by omega), G3_getD n a b (i + 1) ha hab hbn hi1]
  split_ifs at heq ⊢ <;> omega

theorem G3_av321 (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    ¬ EggeFishburnEq40.occurs [3, 2, 1] (G3 n a b) := by
  rw [occ321_iff]
  rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
  have hlen := G3_length n a b ha hab hbn
  have hi := G3_region n a b i ha hab hbn (by omega)
  have hj := G3_region n a b j ha hab hbn (by omega)
  have hk := G3_region n a b k ha hab hbn (by omega)
  rcases hi with ⟨hiA, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiC, hiE⟩ | ⟨hiA, hiB, hiE⟩ <;>
  rcases hj with ⟨hjA, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjC, hjE⟩ | ⟨hjA, hjB, hjE⟩ <;>
  rcases hk with ⟨hkA, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkC, hkE⟩ | ⟨hkA, hkB, hkE⟩ <;>
  omega

theorem G3_av2143 (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] (G3 n a b) := by
  rw [occ2143_iff]
  rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  have hlen := G3_length n a b ha hab hbn
  have hi := G3_region n a b i ha hab hbn (by omega)
  have hj := G3_region n a b j ha hab hbn (by omega)
  have hk := G3_region n a b k ha hab hbn (by omega)
  have hl' := G3_region n a b l ha hab hbn (by omega)
  rcases hi with ⟨hiA, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiC, hiE⟩ | ⟨hiA, hiB, hiE⟩ <;>
  rcases hj with ⟨hjA, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjC, hjE⟩ | ⟨hjA, hjB, hjE⟩ <;>
  rcases hk with ⟨hkA, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkC, hkE⟩ | ⟨hkA, hkB, hkE⟩ <;>
  rcases hl' with ⟨hlA, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlC, hlE⟩ | ⟨hlA, hlB, hlE⟩ <;>
  omega

theorem G3_av3124 (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    ¬ EggeFishburnEq40.occurs [3, 1, 2, 4] (G3 n a b) := by
  rw [occ3124_iff]
  rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  have hlen := G3_length n a b ha hab hbn
  have hi := G3_region n a b i ha hab hbn (by omega)
  have hj := G3_region n a b j ha hab hbn (by omega)
  have hk := G3_region n a b k ha hab hbn (by omega)
  have hl' := G3_region n a b l ha hab hbn (by omega)
  rcases hi with ⟨hiA, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiC, hiE⟩ | ⟨hiA, hiB, hiE⟩ <;>
  rcases hj with ⟨hjA, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjC, hjE⟩ | ⟨hjA, hjB, hjE⟩ <;>
  rcases hk with ⟨hkA, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkC, hkE⟩ | ⟨hkA, hkB, hkE⟩ <;>
  rcases hl' with ⟨hlA, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlC, hlE⟩ | ⟨hlA, hlB, hlE⟩ <;>
  omega

/-! Family G2: `[k] ++ [1..k-2] ++ [k+1..j] ++ [k-1] ++ [j+1..n]`, for `3 ≤ k`, `k ≤ j ≤ n`. -/
def G2 (n k j : ℕ) : List ℕ :=
  [k] ++ List.range' 1 (k - 2) ++ List.range' (k + 1) (j - k) ++ [k - 1] ++ List.range' (j + 1) (n - j)

theorem single_getElem? (k t : ℕ) : ([k] : List ℕ)[t]? = if t = 0 then some k else none := by
  match t with
  | 0 => rfl
  | (u+1) => simp

theorem G2_length (n k j : ℕ) (hk : 3 ≤ k) (hkj : k ≤ j) (hjn : j ≤ n) : (G2 n k j).length = n := by
  simp [G2]; omega

theorem G2_getElem? (n k j t : ℕ) (hk : 3 ≤ k) (hkj : k ≤ j) (hjn : j ≤ n) :
    (G2 n k j)[t]? = if t < n then
      some (if t = 0 then k else if t + 1 < k then t else if t + 2 ≤ j then t + 2
        else if t + 1 = j then k - 1 else t + 1) else none := by
  unfold G2
  simp only [app_getElem?', rg_getElem?, length_append, length_range', single_getElem?]
  split_ifs <;> simp_all <;> omega

theorem G2_getD (n k j t : ℕ) (hk : 3 ≤ k) (hkj : k ≤ j) (hjn : j ≤ n) (ht : t < n) :
    (G2 n k j).getD t 0 = if t = 0 then k else if t + 1 < k then t else if t + 2 ≤ j then t + 2
        else if t + 1 = j then k - 1 else t + 1 := by
  apply getD_of_getElem?'
  rw [G2_getElem? n k j t hk hkj hjn, ite_eq_left ht]

theorem G2_perm (n k j : ℕ) (hk : 3 ≤ k) (hkj : k ≤ j) (hjn : j ≤ n) : (G2 n k j).Perm (List.range' 1 n) := by
  have hlen : (G2 n k j).length = n := G2_length n k j hk hkj hjn
  have hnd : (G2 n k j).Nodup := by
    apply nodup_of_getD_inj
    intro i j' hi hj e
    rw [hlen] at hi hj
    rw [G2_getD n k j i hk hkj hjn hi, G2_getD n k j j' hk hkj hjn hj] at e
    split_ifs at e <;> omega
  apply perm_of_nodup_sub hnd (nodup_range' _)
  · intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨hg, hilt⟩ := getD_eq_of_getElem? hi
    rw [hlen] at hilt
    rw [G2_getD n k j i hk hkj hjn hilt] at hg
    rw [mem_range']
    split_ifs at hg <;> exact ⟨x - 1, by omega, by omega⟩
  · rw [hlen, length_range']

theorem G2_region (n k j t : ℕ) (hk : 3 ≤ k) (hkj : k ≤ j) (hjn : j ≤ n) (ht : t < n) :
    (t = 0 ∧ (G2 n k j).getD t 0 = k) ∨
    (1 ≤ t ∧ t + 1 < k ∧ (G2 n k j).getD t 0 = t) ∨
    (k ≤ t + 1 ∧ t + 2 ≤ j ∧ (G2 n k j).getD t 0 = t + 2) ∨
    (j ≤ t + 1 ∧ t + 1 = j ∧ (G2 n k j).getD t 0 = k - 1) ∨
    (j < t + 1 ∧ (G2 n k j).getD t 0 = t + 1) := by
  rw [G2_getD n k j t hk hkj hjn ht]
  split_ifs <;> omega

theorem G2_fish (n k j : ℕ) (hk : 3 ≤ k) (hkj : k ≤ j) (hjn : j ≤ n) :
    EggeFishburnEq40.isFishburn (G2 n k j) := by
  apply fish_of_local
  intro i j' hij hj heq
  have hlen := G2_length n k j hk hkj hjn
  rw [hlen] at hj
  have hi1 : i + 1 < n := by omega
  rw [G2_getD n k j i hk hkj hjn (by omega), G2_getD n k j j' hk hkj hjn hj] at heq
  rw [G2_getD n k j i hk hkj hjn (by omega), G2_getD n k j (i + 1) hk hkj hjn hi1]
  split_ifs at heq ⊢ <;> omega

theorem G2_av321 (n k j : ℕ) (hk : 3 ≤ k) (hkj : k ≤ j) (hjn : j ≤ n) :
    ¬ EggeFishburnEq40.occurs [3, 2, 1] (G2 n k j) := by
  rw [occ321_iff]
  rintro ⟨i, j1, k1, hij, hjk, hk1, h1, h2⟩
  have hlen := G2_length n k j hk hkj hjn
  have hi := G2_region n k j i hk hkj hjn (by omega)
  have hj := G2_region n k j j1 hk hkj hjn (by omega)
  have hk' := G2_region n k j k1 hk hkj hjn (by omega)
  rcases hi with ⟨hiA, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiE⟩ <;>
  rcases hj with ⟨hjA, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjE⟩ <;>
  rcases hk' with ⟨hkA, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkE⟩ <;>
  omega

theorem G2_av2143 (n k j : ℕ) (hk : 3 ≤ k) (hkj : k ≤ j) (hjn : j ≤ n) :
    ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] (G2 n k j) := by
  rw [occ2143_iff]
  rintro ⟨i, j1, k1, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  have hlen := G2_length n k j hk hkj hjn
  have hi := G2_region n k j i hk hkj hjn (by omega)
  have hj := G2_region n k j j1 hk hkj hjn (by omega)
  have hk' := G2_region n k j k1 hk hkj hjn (by omega)
  have hl' := G2_region n k j l hk hkj hjn (by omega)
  rcases hi with ⟨hiA, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiE⟩ <;>
  rcases hj with ⟨hjA, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjE⟩ <;>
  rcases hk' with ⟨hkA, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkE⟩ <;>
  rcases hl' with ⟨hlA, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlE⟩ <;>
  omega

theorem G2_av1423 (n k j : ℕ) (hk : 3 ≤ k) (hkj : k ≤ j) (hjn : j ≤ n) :
    ¬ EggeFishburnEq40.occurs [1, 4, 2, 3] (G2 n k j) := by
  rw [occ1423_iff]
  rintro ⟨i, j1, k1, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  have hlen := G2_length n k j hk hkj hjn
  have hi := G2_region n k j i hk hkj hjn (by omega)
  have hj := G2_region n k j j1 hk hkj hjn (by omega)
  have hk' := G2_region n k j k1 hk hkj hjn (by omega)
  have hl' := G2_region n k j l hk hkj hjn (by omega)
  rcases hi with ⟨hiA, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiE⟩ <;>
  rcases hj with ⟨hjA, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjE⟩ <;>
  rcases hk' with ⟨hkA, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkE⟩ <;>
  rcases hl' with ⟨hlA, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlE⟩ <;>
  omega

/-! Family G4: `[1..a-1] ++ [a+2, a] ++ [a+3..j] ++ [a+1] ++ [j+1..n]`, for `1 ≤ a`, `a + 2 ≤ j ≤ n`. -/
def G4 (n a j : ℕ) : List ℕ :=
  List.range' 1 (a - 1) ++ [a + 2, a] ++ List.range' (a + 3) (j - a - 2) ++ [a + 1] ++ List.range' (j + 1) (n - j)

theorem G4_length (n a j : ℕ) (ha : 1 ≤ a) (haj : a + 2 ≤ j) (hjn : j ≤ n) : (G4 n a j).length = n := by
  simp [G4]; omega

theorem G4_getElem? (n a j t : ℕ) (ha : 1 ≤ a) (haj : a + 2 ≤ j) (hjn : j ≤ n) :
    (G4 n a j)[t]? = if t < n then
      some (if t + 1 < a then t + 1 else if t + 1 = a then a + 2 else if t = a then a
        else if t + 2 ≤ j then t + 2 else if t + 1 = j then a + 1 else t + 1) else none := by
  unfold G4
  simp only [app_getElem?', rg_getElem?, length_append, length_range', pair2_getElem?]
  split_ifs <;> simp_all <;> omega

theorem G4_getD (n a j t : ℕ) (ha : 1 ≤ a) (haj : a + 2 ≤ j) (hjn : j ≤ n) (ht : t < n) :
    (G4 n a j).getD t 0 = if t + 1 < a then t + 1 else if t + 1 = a then a + 2 else if t = a then a
        else if t + 2 ≤ j then t + 2 else if t + 1 = j then a + 1 else t + 1 := by
  apply getD_of_getElem?'
  rw [G4_getElem? n a j t ha haj hjn, ite_eq_left ht]

theorem G4_perm (n a j : ℕ) (ha : 1 ≤ a) (haj : a + 2 ≤ j) (hjn : j ≤ n) : (G4 n a j).Perm (List.range' 1 n) := by
  have hlen : (G4 n a j).length = n := G4_length n a j ha haj hjn
  have hnd : (G4 n a j).Nodup := by
    apply nodup_of_getD_inj
    intro i j' hi hj e
    rw [hlen] at hi hj
    rw [G4_getD n a j i ha haj hjn hi, G4_getD n a j j' ha haj hjn hj] at e
    split_ifs at e <;> omega
  apply perm_of_nodup_sub hnd (nodup_range' _)
  · intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨hg, hilt⟩ := getD_eq_of_getElem? hi
    rw [hlen] at hilt
    rw [G4_getD n a j i ha haj hjn hilt] at hg
    rw [mem_range']
    split_ifs at hg <;> exact ⟨x - 1, by omega, by omega⟩
  · rw [hlen, length_range']

theorem G4_region (n a j t : ℕ) (ha : 1 ≤ a) (haj : a + 2 ≤ j) (hjn : j ≤ n) (ht : t < n) :
    (t + 1 < a ∧ (G4 n a j).getD t 0 = t + 1) ∨
    (t + 1 = a ∧ (G4 n a j).getD t 0 = a + 2) ∨
    (t = a ∧ (G4 n a j).getD t 0 = a) ∨
    (a < t ∧ t + 2 ≤ j ∧ (G4 n a j).getD t 0 = t + 2) ∨
    (j ≤ t + 1 ∧ t + 1 = j ∧ a < t ∧ (G4 n a j).getD t 0 = a + 1) ∨
    (j < t + 1 ∧ (G4 n a j).getD t 0 = t + 1) := by
  rw [G4_getD n a j t ha haj hjn ht]
  split_ifs <;> omega

theorem G4_fish (n a j : ℕ) (ha : 1 ≤ a) (haj : a + 2 ≤ j) (hjn : j ≤ n) :
    EggeFishburnEq40.isFishburn (G4 n a j) := by
  apply fish_of_local
  intro i j' hij hj heq
  have hlen := G4_length n a j ha haj hjn
  rw [hlen] at hj
  have hi1 : i + 1 < n := by omega
  rw [G4_getD n a j i ha haj hjn (by omega), G4_getD n a j j' ha haj hjn hj] at heq
  rw [G4_getD n a j i ha haj hjn (by omega), G4_getD n a j (i + 1) ha haj hjn hi1]
  split_ifs at heq ⊢ <;> omega

theorem G4_av321 (n a j : ℕ) (ha : 1 ≤ a) (haj : a + 2 ≤ j) (hjn : j ≤ n) :
    ¬ EggeFishburnEq40.occurs [3, 2, 1] (G4 n a j) := by
  rw [occ321_iff]
  rintro ⟨i, j1, k1, hij, hjk, hk1, h1, h2⟩
  have hlen := G4_length n a j ha haj hjn
  have hi := G4_region n a j i ha haj hjn (by omega)
  have hj := G4_region n a j j1 ha haj hjn (by omega)
  have hk' := G4_region n a j k1 ha haj hjn (by omega)
  rcases hi with ⟨hiA, hiE⟩ | ⟨hiA, hiE⟩ | ⟨hiA, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiC, hiE⟩ | ⟨hiA, hiE⟩ <;>
  rcases hj with ⟨hjA, hjE⟩ | ⟨hjA, hjE⟩ | ⟨hjA, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjC, hjE⟩ | ⟨hjA, hjE⟩ <;>
  rcases hk' with ⟨hkA, hkE⟩ | ⟨hkA, hkE⟩ | ⟨hkA, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkC, hkE⟩ | ⟨hkA, hkE⟩ <;>
  omega

theorem G4_av2143 (n a j : ℕ) (ha : 1 ≤ a) (haj : a + 2 ≤ j) (hjn : j ≤ n) :
    ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] (G4 n a j) := by
  rw [occ2143_iff]
  rintro ⟨i, j1, k1, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  have hlen := G4_length n a j ha haj hjn
  have hi := G4_region n a j i ha haj hjn (by omega)
  have hj := G4_region n a j j1 ha haj hjn (by omega)
  have hk' := G4_region n a j k1 ha haj hjn (by omega)
  have hl' := G4_region n a j l ha haj hjn (by omega)
  rcases hi with ⟨hiA, hiE⟩ | ⟨hiA, hiE⟩ | ⟨hiA, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiC, hiE⟩ | ⟨hiA, hiE⟩ <;>
  rcases hj with ⟨hjA, hjE⟩ | ⟨hjA, hjE⟩ | ⟨hjA, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjC, hjE⟩ | ⟨hjA, hjE⟩ <;>
  rcases hk' with ⟨hkA, hkE⟩ | ⟨hkA, hkE⟩ | ⟨hkA, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkE⟩ <;>
  rcases hl' with ⟨hlA, hlE⟩ | ⟨hlA, hlE⟩ | ⟨hlA, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlE⟩ <;>
  omega

theorem G4_av4123 (n a j : ℕ) (ha : 1 ≤ a) (haj : a + 2 ≤ j) (hjn : j ≤ n) :
    ¬ EggeFishburnEq40.occurs [4, 1, 2, 3] (G4 n a j) := by
  rw [occ4123_iff]
  rintro ⟨i, j1, k1, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  have hlen := G4_length n a j ha haj hjn
  have hi := G4_region n a j i ha haj hjn (by omega)
  have hj := G4_region n a j j1 ha haj hjn (by omega)
  have hk' := G4_region n a j k1 ha haj hjn (by omega)
  have hl' := G4_region n a j l ha haj hjn (by omega)
  rcases hi with ⟨hiA, hiE⟩ | ⟨hiA, hiE⟩ | ⟨hiA, hiE⟩ | ⟨hiA, hiB, hiE⟩ | ⟨hiA, hiB, hiC, hiE⟩ | ⟨hiA, hiE⟩ <;>
  rcases hj with ⟨hjA, hjE⟩ | ⟨hjA, hjE⟩ | ⟨hjA, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjB, hjE⟩ | ⟨hjA, hjE⟩ <;>
  rcases hk' with ⟨hkA, hkE⟩ | ⟨hkA, hkE⟩ | ⟨hkA, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkB, hkE⟩ | ⟨hkA, hkE⟩ <;>
  rcases hl' with ⟨hlA, hlE⟩ | ⟨hlA, hlE⟩ | ⟨hlA, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlB, hlE⟩ | ⟨hlA, hlE⟩ <;>
  omega

/-! Index of a value -/
theorem exists_pos_of_mem {p : List ℕ} {x : ℕ} (h : x ∈ p) : ∃ t, t < p.length ∧ p.getD t 0 = x := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  obtain ⟨h1, h2⟩ := getD_eq_of_getElem? hi
  exact ⟨i, h2, h1⟩

/-! Converse for family 1, case where 1 is in position 1. -/
theorem fam1_second {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (h321 : ¬ EggeFishburnEq40.occurs [3, 2, 1] p)
    (h3142 : ¬ EggeFishburnEq40.occurs [3, 1, 4, 2] p)
    (h2143 : ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] p)
    (h1 : p.getD 1 0 = 1) (hn : 2 ≤ n) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ p = G1 n 1 k := by
  have hlen : p.length = n := perm_len hp
  have h0 : 0 < p.length := by omega
  have hk2 : 2 ≤ p.getD 0 0 := by
    have := perm_getD_bounds hp 0 h0
    have hne : p.getD 0 0 ≠ 1 := by
      intro e
      have := nd_getD p (perm_nodup hp) 0 1 h0 (by omega) (by rw [e, h1])
      omega
    omega
  have hkn : p.getD 0 0 ≤ n := (perm_getD_bounds hp 0 h0).2
  set k := p.getD 0 0 with hk
  have hinc : ∀ i j, 1 ≤ i → i < j → j < p.length → p.getD i 0 < p.getD j 0 := by
    intro i j hi hij hj
    by_contra hle
    have hne : p.getD i 0 ≠ p.getD j 0 := fun e => by
      have := nd_getD p (perm_nodup hp) i j (by omega) hj e; omega
    have hlt : p.getD j 0 < p.getD i 0 := by omega
    by_cases hi1 : i = 1
    · have hgj : 1 ≤ p.getD j 0 := (perm_getD_bounds hp j hj).1
      have : p.getD j 0 ≠ 1 := by
        intro e
        have := nd_getD p (perm_nodup hp) j 1 hj (by omega) (by rw [e, h1])
        omega
      rw [hi1] at hlt
      omega
    · have hi2 : 2 ≤ i := by omega
      by_cases hik : p.getD i 0 < k
      · apply h321
        rw [occ321_iff]
        exact ⟨0, i, j, by omega, hij, hj, hlt, hik⟩
      · have hki : k < p.getD i 0 := by
          have : p.getD i 0 ≠ k := by
            intro e
            have := nd_getD p (perm_nodup hp) i 0 (by omega) h0 (by rw [e, hk])
            omega
          omega
        by_cases hjk : k < p.getD j 0
        · apply h2143
          rw [occ2143_iff]
          refine ⟨0, 1, i, j, by omega, by omega, hij, hj, ?_, ?_, ?_⟩ <;> omega
        · have hjk' : p.getD j 0 < k := by
            have : p.getD j 0 ≠ k := by
              intro e
              have := nd_getD p (perm_nodup hp) j 0 hj h0 (by rw [e, hk])
              omega
            omega
          have hj1 : 1 < p.getD j 0 := by
            have := (perm_getD_bounds hp j hj).1
            have : p.getD j 0 ≠ 1 := by
              intro e
              have := nd_getD p (perm_nodup hp) j 1 hj (by omega) (by rw [e, h1])
              omega
            omega
          apply h3142
          rw [occ3142_iff]
          refine ⟨0, 1, i, j, by omega, by omega, hij, hj, ?_, ?_, ?_⟩ <;> omega
  refine ⟨k, hk2, hkn, ?_⟩
  apply list_ext_getD
  · rw [hlen, G1_length n 1 k (by omega) (by omega) hkn]
  · intro t ht
    rw [hlen] at ht
    rw [G1_getD n 1 k t (by omega) (by omega) hkn ht]
    by_cases h0t : t = 0
    · subst h0t
      simp only [show ¬ (0 + 1 < 1) by omega, show (0 + 1 = 1) by omega, ite_false, ite_true]
      exact hk.symm
    · have key : ∀ t, 1 ≤ t → t < n → p.getD t 0 = if t ≤ k - 1 then t else t + 1 := by
        intro t
        induction t with
        | zero => intro h; omega
        | succ t ih =>
          intro ht1n ht
          by_cases ht1 : t = 0
          · rw [ht1] at ht1n ⊢; rw [ite_eq_left (by omega)]; exact h1
          · have iht := ih (by omega) (by omega)
            have hlt := hinc t (t + 1) (by omega) (by omega) (by omega)
            have hlb : (if t ≤ k - 1 then t else t + 1) < p.getD (t + 1) 0 := by rw [← iht]; exact hlt
            have hnek : p.getD (t + 1) 0 ≠ k := by
              intro e
              have := nd_getD p (perm_nodup hp) (t + 1) 0 (by omega) h0 (by omega)
              omega
            have hprev : ∀ u, 1 ≤ u → u ≤ t → p.getD u 0 ≤ (if t ≤ k - 1 then t else t + 1) := by
              intro u hu1 hut
              by_cases hut' : u = t
              · rw [hut', iht]
              · have := hinc u t hu1 (by omega) (by omega)
                rw [iht] at this
                omega
            by_cases htk : t + 1 ≤ k - 1
            · rw [ite_eq_left htk]
              rw [ite_eq_left (by omega)] at hlb hprev
              by_contra hne
              have hmem : t + 1 ∈ p := (perm_mem hp _).2 ⟨by omega, by omega⟩
              obtain ⟨u, hult, hug⟩ := exists_pos_of_mem hmem
              have hu0 : u ≠ 0 := by intro e; rw [e] at hug; omega
              by_cases hut : u ≤ t
              · have := hprev u (by omega) hut
                omega
              · by_cases hue : u = t + 1
                · rw [hue] at hug; omega
                · have := hinc (t + 1) u (by omega) (by omega) hult
                  omega
            · rw [ite_eq_right htk]
              by_contra hne
              have hge : t + 3 ≤ p.getD (t + 1) 0 := by
                by_cases htk2 : t ≤ k - 1
                · rw [ite_eq_left htk2] at hlb; omega
                · rw [ite_eq_right htk2] at hlb; omega
              have hmem : t + 2 ∈ p := (perm_mem hp _).2 ⟨by omega, by omega⟩
              obtain ⟨u, hult, hug⟩ := exists_pos_of_mem hmem
              have hu0 : u ≠ 0 := by intro e; rw [e] at hug; omega
              by_cases hut : u ≤ t
              · have := hprev u (by omega) hut
                by_cases htk2 : t ≤ k - 1
                · rw [ite_eq_left htk2] at this; omega
                · rw [ite_eq_right htk2] at this; omega
              · by_cases hue : u = t + 1
                · rw [hue] at hug; omega
                · have := hinc (t + 1) u (by omega) (by omega) hult
                  omega
      have := key t (by omega) ht
      split_ifs at this ⊢ <;> omega

theorem G1_zero : G1 0 1 1 = [1] := rfl

theorem lift_G1 (m a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbm : b ≤ m) :
    lift (G1 m a b) = G1 (m + 1) (a + 1) (b + 1) := by
  apply list_ext_getD
  · rw [lift_length, G1_length m a b ha hab hbm, G1_length (m+1) (a+1) (b+1) (by omega) (by omega) (by omega)]
  · intro t ht
    rw [lift_length, G1_length m a b ha hab hbm] at ht
    cases t with
    | zero =>
      rw [lift_zero, G1_getD (m+1) (a+1) (b+1) 0 (by omega) (by omega) (by omega) (by omega)]
      split_ifs <;> omega
    | succ t =>
      rw [lift_succ _ t (by have := lift_length (G1 m a b); have := G1_length m a b ha hab hbm; omega), G1_getD m a b t ha hab hbm (by omega),
        G1_getD (m+1) (a+1) (b+1) (t+1) (by omega) (by omega) (by omega) (by omega)]
      split_ifs <;> omega

theorem lift_range'_G1 (m : ℕ) : lift (List.range' 1 m) = List.range' 1 (m + 1) := lift_range' m

/-! Converse for family 1. -/
theorem fam1_converse : ∀ n : ℕ, ∀ p : List ℕ, p.Perm (List.range' 1 n) →
    EggeFishburnEq40.isFishburn p → ¬ EggeFishburnEq40.occurs [3, 2, 1] p →
    ¬ EggeFishburnEq40.occurs [3, 1, 4, 2] p → ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] p →
    p = List.range' 1 n ∨ ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ p = G1 n a b := by
  intro n
  induction n with
  | zero =>
    intro p hp _ _ _ _
    have hlen := perm_len hp
    left
    cases p with
    | nil => rfl
    | cons x xs => simp at hlen
  | succ m ih =>
    intro p hp hf h321 h3142 h2143
    have hlen := perm_len hp
    have hone := ef_one_pos hp hf h321 (by omega)
    rcases hone with h0 | h1
    · -- starts with 1
      have hq := unlift_perm hp h0
      have hlu := lift_unlift hp h0
      have hqf : EggeFishburnEq40.isFishburn (unlift p) := by
        rw [← fish_lift_iff, hlu]; exact hf
      have hrank : ∀ pat : List ℕ, pat ∈ ([[3,2,1],[3,1,4,2],[2,1,4,3]] : List (List ℕ)) →
          ∀ x ∈ pat, 1 ≤ x ∧ x ≤ pat.foldr max 0 := by decide
      have hav : ∀ pat ∈ ([[3,2,1],[3,1,4,2],[2,1,4,3]] : List (List ℕ)), ¬ EggeFishburnEq40.occurs pat (unlift p) := by
        intro pat hpat hocc
        have := occ_lift_fwd pat (unlift p) hocc
        rw [hlu] at this
        simp at hpat
        rcases hpat with rfl | rfl | rfl
        · exact h321 this
        · exact h3142 this
        · exact h2143 this
      rcases ih (unlift p) hq hqf (hav _ (by simp)) (hav _ (by simp)) (hav _ (by simp)) with hq' | ⟨a, b, ha, hab, hbm, hq'⟩
      · left
        rw [← hlu, hq', lift_range']
      · right
        refine ⟨a + 1, b + 1, by omega, by omega, by omega, ?_⟩
        rw [← hlu, hq', lift_G1 m a b ha (by omega) (by omega)]
    · -- 1 in position 1
      by_cases hm : m = 0
      · exfalso
        have : p.length = 1 := by omega
        have hmem : 1 ∈ p := (perm_mem hp 1).2 ⟨by omega, by omega⟩
        obtain ⟨t, ht, htg⟩ := exists_pos_of_mem hmem
        have ht0 : t = 0 := by omega
        rw [ht0] at htg
        have hpos : p.getD 0 0 = 1 := htg
        have : p.getD 1 0 = 0 := by
          rw [getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        omega
      · obtain ⟨k, hk2, hkn, hpk⟩ := fam1_second hp h321 h3142 h2143 h1 (by omega)
        right
        exact ⟨1, k, by omega, by omega, hkn, hpk⟩

/-! Family 2, case starting with 1. -/
theorem fam2_start1 {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (hf : EggeFishburnEq40.isFishburn p)
    (h321 : ¬ EggeFishburnEq40.occurs [3, 2, 1] p)
    (h1423 : ¬ EggeFishburnEq40.occurs [1, 4, 2, 3] p)
    (h2143 : ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] p)
    (h0 : p.getD 0 0 = 1) :
    p = List.range' 1 n ∨ ∃ a, 1 ≤ a ∧ a + 1 ≤ n ∧ p = G1 n a (a + 1) := by
  have hlen : p.length = n := perm_len hp
  by_cases hall : ∀ t, t < n → p.getD t 0 = t + 1
  · left
    apply list_ext_getD
    · rw [hlen, length_range']
    · intro t ht
      rw [hlen] at ht
      rw [hall t ht, rg_getD 1 n t ht]; omega
  · right
    push Not at hall
    -- least index where p differs from the identity
    classical
    have hex : ∃ t, t < n ∧ p.getD t 0 ≠ t + 1 := hall
    let t := Nat.find hex
    have ht : t < n ∧ p.getD t 0 ≠ t + 1 := Nat.find_spec hex
    have hmin : ∀ u, u < t → p.getD u 0 = u + 1 := by
      intro u hu
      by_contra hc
      have := Nat.find_min hex hu
      exact this ⟨by omega, hc⟩
    have ht1 : 1 ≤ t := by
      by_contra hc
      have : t = 0 := by omega
      rw [this] at ht
      exact ht.2 (by rw [h0])
    -- values 1..t sit at positions 0..t-1
    have hsmall : ∀ u, u < n → p.getD u 0 ≤ t → u < t := by
      intro u hu hle
      by_contra hc
      -- p u ≤ t, and value p u occurs at position p u - 1 < t
      have hb := perm_getD_bounds hp u (by omega)
      have hpu := hmin (p.getD u 0 - 1) (by omega)
      have : p.getD (p.getD u 0 - 1) 0 = p.getD u 0 := by omega
      have := nd_getD p (perm_nodup hp) (p.getD u 0 - 1) u (by omega) (by omega) this
      omega
    have hbt : t + 2 ≤ p.getD t 0 := by
      have hb := perm_getD_bounds hp t (by omega)
      have h1 : t < t ∨ ¬ (p.getD t 0 ≤ t) := by
        by_cases hle : p.getD t 0 ≤ t
        · left; exact hsmall t ht.1 hle
        · right; exact hle
      omega
    set b := p.getD t 0 with hbd
    have hbn : b ≤ n := (perm_getD_bounds hp t (by omega)).2
    -- position of t+1
    have hmem : t + 1 ∈ p := (perm_mem hp _).2 ⟨by omega, by omega⟩
    obtain ⟨s, hs, hsg⟩ := exists_pos_of_mem hmem
    have hst : t < s := by
      by_contra hc
      by_cases hst' : s < t
      · have := hmin s hst'; omega
      · have : s = t := by omega
        rw [this] at hsg
        exact ht.2 hsg
    -- the next entry is t+1
    have hnext : p.getD (t + 1) 0 = t + 1 := by
      by_contra hne
      have ht1n : t + 1 < n := by
        by_contra hc
        have : s = t + 1 ∨ s < t + 1 := by omega
        omega
      have hq := perm_getD_bounds hp (t+1) (by omega)
      have hq1 : t + 2 ≤ p.getD (t+1) 0 := by
        have : ¬ p.getD (t+1) 0 ≤ t + 1 := by
          intro hle
          have := hsmall (t+1) ht1n (by omega)
          omega
        omega
      have hqb : p.getD (t+1) 0 ≠ b := by
        intro e
        have := nd_getD p (perm_nodup hp) (t+1) t (by omega) (by omega) (by rw [e])
        omega
      have hs2 : t + 2 ≤ s := by
        by_contra hc
        have : s = t + 1 := by omega
        rw [this] at hsg
        exact hne hsg
      have hprev : p.getD (t - 1) 0 = t := by
        have := hmin (t - 1) (by omega); omega
      by_cases hqb' : b < p.getD (t+1) 0
      · -- b - 1 lies after position t+1: Fishburn violation at t
        have hbm : b - 1 ∈ p := (perm_mem hp _).2 ⟨by omega, by omega⟩
        obtain ⟨r, hr, hrg⟩ := exists_pos_of_mem hbm
        have hrt : t + 1 < r := by
          rcases Nat.lt_or_ge r t with h' | h'
          · have := hmin r h'; omega
          · by_contra hc
            have : r = t ∨ r = t + 1 := by omega
            rcases this with h1 | h1
            · rw [h1] at hrg; omega
            · rw [h1] at hrg; omega
        have hfv := hf t r (by omega) (by omega)
        apply hfv
        constructor
        · show p.getD t 0 = p.getD r 0 + 1
          omega
        · show p.getD r 0 + 1 < p.getD (t + 1) 0
          omega
      · apply h321
        rw [occ321_iff]
        refine ⟨t, t + 1, s, by omega, by omega, hs, ?_, ?_⟩ <;> omega
    have ht1n : t + 1 < n ∨ t + 1 = n := by omega
    -- b = t+2
    have hb2 : b = t + 2 := by
      by_contra hne
      have hb3 : t + 3 ≤ b := by omega
      -- t+2 is at some position > t+1
      have hmem2 : t + 2 ∈ p := (perm_mem hp _).2 ⟨by omega, by omega⟩
      obtain ⟨r, hr, hrg⟩ := exists_pos_of_mem hmem2
      have hrt : t + 1 < r := by
        by_contra hc
        have : r ≤ t + 1 := by omega
        rcases Nat.lt_or_ge r t with h | h
        · have := hmin r h; omega
        · have : r = t ∨ r = t + 1 := by omega
          rcases this with h1 | h1
          · rw [h1] at hrg; omega
          · rw [h1] at hrg; omega
      have hprev : p.getD (t - 1) 0 = t := by
        have := hmin (t - 1) (by omega); omega
      apply h1423
      rw [occ1423_iff]
      refine ⟨t - 1, t, t + 1, r, by omega, by omega, by omega, hr, ?_, ?_, ?_⟩ <;> omega
    -- suffix from t+1 is increasing
    have hinc : ∀ i j, t + 1 ≤ i → i < j → j < n → p.getD i 0 < p.getD j 0 := by
      intro i j hi hij hj
      by_contra hle
      have hne : p.getD i 0 ≠ p.getD j 0 := fun e => by
        have := nd_getD p (perm_nodup hp) i j (by omega) (by omega) e; omega
      have hlt : p.getD j 0 < p.getD i 0 := by omega
      -- p j > t+1 unless ... p j ≥ t+2
      have hji : t + 2 ≤ p.getD j 0 := by
        have hb := perm_getD_bounds hp j (by omega)
        have : ¬ p.getD j 0 ≤ t + 1 := by
          intro hle2
          -- value ≤ t+1 occurs only at positions ≤ t+1
          by_cases hle3 : p.getD j 0 ≤ t
          · have := hsmall j hj hle3; omega
          · have : p.getD j 0 = t + 1 := by omega
            have := nd_getD p (perm_nodup hp) j (t+1) (by omega) (by omega) (by rw [this, hnext])
            omega
        have hjb : p.getD j 0 ≠ b := by
          intro e
          have := nd_getD p (perm_nodup hp) j t (by omega) (by omega) (by rw [e])
          omega
        omega
      have hi' : t + 1 < i := by
        by_contra hc
        have : i = t + 1 := by omega
        rw [this, hnext] at hlt
        omega
      have hjb : p.getD j 0 ≠ b := by
        intro e
        have := nd_getD p (perm_nodup hp) j t (by omega) (by omega) (by rw [e])
        omega
      apply h2143
      rw [occ2143_iff]
      refine ⟨t, t + 1, i, j, by omega, by omega, hij, by omega, ?_, ?_, ?_⟩ <;> omega
    -- positions after t+1 carry their own index + 1
    have hafter : ∀ d u, t + 2 ≤ u → u < n → n ≤ u + d + 1 → p.getD u 0 = u + 1 := by
      intro d
      induction d with
      | zero =>
        intro u hu1 hu2 hd
        have h2 := (perm_getD_bounds hp u (by omega)).2
        by_contra hne
        have hmem5 : n ∈ p := (perm_mem hp _).2 ⟨by omega, by omega⟩
        obtain ⟨r, hr, hrg⟩ := exists_pos_of_mem hmem5
        have hrn : r < n := by omega
        rcases Nat.lt_or_ge r (t + 2) with h | h
        · rcases Nat.lt_or_ge r t with h' | h'
          · have := hmin r h'; omega
          · have : r = t ∨ r = t + 1 := by omega
            rcases this with h1' | h1'
            · rw [h1'] at hrg; omega
            · rw [h1'] at hrg; omega
        · by_cases hru : r < u
          · have := hinc r u (by omega) hru hu2; omega
          · have : r = u := by omega
            rw [this] at hrg; omega
      | succ d ih =>
        intro u hu1 hu2 hd
        by_cases hlast : u + 1 = n
        · have h2 := (perm_getD_bounds hp u (by omega)).2
          by_contra hne
          have hmem5 : n ∈ p := (perm_mem hp _).2 ⟨by omega, by omega⟩
          obtain ⟨r, hr, hrg⟩ := exists_pos_of_mem hmem5
          have hrn : r < n := by omega
          rcases Nat.lt_or_ge r (t + 2) with h | h
          · rcases Nat.lt_or_ge r t with h' | h'
            · have := hmin r h'; omega
            · have : r = t ∨ r = t + 1 := by omega
              rcases this with h1' | h1'
              · rw [h1'] at hrg; omega
              · rw [h1'] at hrg; omega
          · by_cases hru : r < u
            · have := hinc r u (by omega) hru hu2; omega
            · have : r = u := by omega
              rw [this] at hrg; omega
        · have hnxt := ih (u + 1) (by omega) (by omega) (by omega)
          have h1 := hinc u (u+1) (by omega) (by omega) (by omega)
          have h3 := hinc (t+1) u (by omega) (by omega) hu2
          rw [hnext] at h3
          -- u + 2 ≤ p u
          have hlow : u + 1 ≤ p.getD u 0 := by
            by_contra hc
            -- value u+1 occurs somewhere
            have hmem4 : u + 1 ∈ p := (perm_mem hp _).2 ⟨by omega, by omega⟩
            obtain ⟨r, hr, hrg⟩ := exists_pos_of_mem hmem4
            have hrn : r < n := by omega
            rcases Nat.lt_or_ge r (t + 2) with h | h
            · rcases Nat.lt_or_ge r t with h' | h'
              · have := hmin r h'; omega
              · have : r = t ∨ r = t + 1 := by omega
                rcases this with h1' | h1'
                · rw [h1'] at hrg; omega
                · rw [h1'] at hrg; omega
            · -- t+2 ≤ r
              by_cases hru : r < u
              · have := hinc r u (by omega) hru hu2; omega
              · by_cases hru2 : r = u
                · rw [hru2] at hrg; omega
                · by_cases hru3 : r = u + 1
                  · rw [hru3] at hrg; omega
                  · have := hinc (u+1) r (by omega) (by omega) hrn; omega
          omega
    refine ⟨t + 1, by omega, by omega, ?_⟩
    apply list_ext_getD
    · rw [hlen, G1_length n (t+1) (t+2) (by omega) (by omega) (by omega)]
    · intro u hu
      rw [hlen] at hu
      rw [G1_getD n (t+1) (t+2) u (by omega) (by omega) (by omega) hu]
      by_cases h1 : u < t
      · rw [hmin u h1]; split_ifs <;> omega
      · by_cases h2 : u = t
        · rw [h2]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rw [← hbd]; omega
        · by_cases h3 : u = t + 1
          · rw [h3, hnext]; split_ifs <;> omega
          · have := hafter (n - u) u (by omega) hu (by omega)
            rw [this]; split_ifs <;> omega

/-! Family 2, case where 1 is in position 1. -/
theorem pos_of_value {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ n) :
    ∃ r, r < n ∧ p.getD r 0 = x := by
  have hm : x ∈ p := (perm_mem hp _).2 ⟨h1, h2⟩
  obtain ⟨r, hr, hrg⟩ := exists_pos_of_mem hm
  exact ⟨r, by have := perm_len hp; omega, hrg⟩

theorem small_pos {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) (c : ℕ)
    (hfix : ∀ u, u < c → p.getD u 0 = u + 1) :
    ∀ r, r < n → p.getD r 0 ≤ c → r < c := by
  intro r hr hle
  by_contra hc
  have hlen := perm_len hp
  have hb := perm_getD_bounds hp r (by omega)
  have hlt : p.getD r 0 - 1 < c := by omega
  have := hfix (p.getD r 0 - 1) hlt
  have e : p.getD (p.getD r 0 - 1) 0 = p.getD r 0 := by omega
  have := nd_getD p (perm_nodup hp) (p.getD r 0 - 1) r (by omega) (by omega) e
  omega

theorem G1_one_two (n : ℕ) (_hn : 2 ≤ n) : G1 n 1 2 = [2, 1] ++ List.range' 3 (n - 2) := by
  simp [G1]


theorem getD_zero_of_ge (l : List ℕ) (i : ℕ) (h : l.length ≤ i) : l.getD i 0 = 0 :=
  getD_eq_default _ _ h

/-! Family 2, case where 1 is in position 1. -/
theorem fam2_prefix {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (h321 : ¬ EggeFishburnEq40.occurs [3, 2, 1] p)
    (h1423 : ¬ EggeFishburnEq40.occurs [1, 4, 2, 3] p)
    (h1 : p.getD 1 0 = 1) (k : ℕ) (hk : p.getD 0 0 = k) (hk3 : 3 ≤ k) :
    ∀ u, 1 ≤ u → u ≤ k - 2 → p.getD u 0 = u := by
  have hlen := perm_len hp
  have h0n : 0 < p.length := by
    by_contra hc
    have := getD_zero_of_ge p 0 (by omega); omega
  have hkn : k ≤ n := by rw [← hk]; exact (perm_getD_bounds hp 0 h0n).2
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro h1u huk
  by_cases hu1 : u = 1
  · rw [hu1]; exact h1
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    have hv1 : 1 ≤ v := by omega
    have ihv : p.getD v 0 = v := ih v (by omega) hv1 (by omega)
    have hpre : ∀ w, 1 ≤ w → w ≤ v → p.getD w 0 = w := fun w hw1 hwv => ih w (by omega) hw1 (by omega)
    by_contra hne
    have hu1n : v + 1 < p.length := by omega
    have hpos := perm_getD_bounds hp (v+1) hu1n
    -- every value < v+1 sits before position v+1 (or is 1 at position 1)
    have hsmall : v + 2 ≤ p.getD (v + 1) 0 := by
      by_contra hc
      have hlt : p.getD (v+1) 0 < v + 1 := by
        have hne2 : p.getD (v+1) 0 ≠ v + 1 := hne
        omega
      set w := p.getD (v+1) 0
      have hw1 : w ≠ 1 := by
        intro e
        have := nd_getD p (perm_nodup hp) (v+1) 1 (by omega) (by omega) (by dsimp only [w] at e; omega)
        omega
      have hw := hpre w (by omega) (by omega)
      have := nd_getD p (perm_nodup hp) w (v+1) (by omega) (by omega) (by dsimp only [w] at hw ⊢; omega)
      omega
    obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := v + 1) (by omega) (by omega)
    have hsu : v + 1 < s := by
      rcases Nat.lt_or_ge s (v + 1) with hlt | hge
      · exfalso
        rcases Nat.eq_zero_or_pos s with hs0 | hsp
        · rw [hs0] at hsg; omega
        · have := hpre s (by omega) (by omega); omega
      · by_contra hc
        have : s = v + 1 := by omega
        rw [this] at hsg; exact hne hsg
    by_cases hsmall2 : p.getD (v + 1) 0 < k
    · apply h321
      rw [occ321_iff]
      refine ⟨0, v + 1, s, by omega, by omega, (by omega : s < p.length), ?_, ?_⟩
      · omega
      · omega
    · have hbig : k < p.getD (v + 1) 0 := by
        have hnek : p.getD (v+1) 0 ≠ k := by
          intro e
          have := nd_getD p (perm_nodup hp) (v+1) 0 (by omega) (by omega) (by rw [e, hk]); omega
        omega
      obtain ⟨s', hs', hs'g⟩ := pos_of_value hp (x := v + 2) (by omega) (by omega)
      have hs'u : v + 1 < s' := by
        rcases Nat.lt_or_ge s' (v + 1) with hlt | hge
        · exfalso
          rcases Nat.eq_zero_or_pos s' with hs0 | hsp
          · rw [hs0] at hs'g; omega
          · have := hpre s' (by omega) (by omega); omega
        · by_contra hc
          have : s' = v + 1 := by omega
          rw [this] at hs'g; omega
      by_cases hss : s < s'
      · apply h1423
        rw [occ1423_iff]
        refine ⟨v, v + 1, s, s', by omega, by omega, hss, (by omega : s' < p.length), ?_, ?_, ?_⟩
        · omega
        · omega
        · have hvk : v + 3 ≤ k := by omega
          rw [hs'g]; omega
      · have hne' : s' ≠ s := by
          intro e; rw [e] at hs'g; omega
        have hlt' : s' < s := by omega
        have hvk : v + 3 ≤ k := by omega
        apply h321
        rw [occ321_iff]
        refine ⟨v + 1, s', s, by omega, hlt', (by omega : s < p.length), ?_, ?_⟩
        · rw [hs'g]; omega
        · rw [hs'g]; omega

/-! Converse for family 3, case where 1 is in position 1. -/
theorem fam3_second {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (h321 : ¬ EggeFishburnEq40.occurs [3, 2, 1] p)
    (h2143 : ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] p)
    (h3124 : ¬ EggeFishburnEq40.occurs [3, 1, 2, 4] p)
    (h1 : p.getD 1 0 = 1) (hn : 2 ≤ n) :
    ∃ b, 2 ≤ b ∧ b ≤ n ∧ p = G3 n 1 b := by
  have hlen : p.length = n := perm_len hp
  have h0 : 0 < p.length := by omega
  have hk2 : 2 ≤ p.getD 0 0 := by
    have := perm_getD_bounds hp 0 h0
    have hne : p.getD 0 0 ≠ 1 := by
      intro e
      have := nd_getD p (perm_nodup hp) 0 1 h0 (by omega) (by rw [e, h1])
      omega
    omega
  have hkn : p.getD 0 0 ≤ n := (perm_getD_bounds hp 0 h0).2
  set b := p.getD 0 0 with hb
  have hbd : ∀ t, t < n → 1 ≤ p.getD t 0 ∧ p.getD t 0 ≤ n := fun t ht => perm_getD_bounds hp t (by omega)
  have hne_b : ∀ t, 1 ≤ t → t < n → p.getD t 0 ≠ b := by
    intro t ht1 ht e
    have := nd_getD p (perm_nodup hp) t 0 (by omega) h0 (by rw [e])
    omega
  have hne_1 : ∀ t, 2 ≤ t → t < n → p.getD t 0 ≠ 1 := by
    intro t ht1 ht e
    have := nd_getD p (perm_nodup hp) t 1 (by omega) (by omega) (by rw [e, h1])
    omega
  -- separation: a small entry (< b) is never followed by a large entry (> b)
  have hsep : ∀ i j, 2 ≤ i → i < j → j < n → p.getD i 0 < b → b < p.getD j 0 → False := by
    intro i j hi hij hj hsi hlj
    have h2 := hbd i (by omega)
    have hi1 := hne_1 i hi (by omega)
    apply h3124
    rw [occ3124_iff]
    refine ⟨0, 1, i, j, by omega, by omega, hij, (by omega : j < p.length), ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
  let P : ℕ → Prop := fun t => n ≤ t ∨ (2 ≤ t ∧ p.getD t 0 < b)
  have hPn : P n := Or.inl (le_refl n)
  let c := Nat.find (⟨n, hPn⟩ : ∃ t, P t)
  have hc : P c := Nat.find_spec _
  have hcmin : ∀ t, t < c → ¬ P t := fun t ht => Nat.find_min _ ht
  have hcn : c ≤ n := Nat.find_le hPn
  have hc2 : 2 ≤ c := by
    rcases hc with h | h
    · omega
    · exact h.1
  -- before c (from 2) entries are > b
  have hbig : ∀ t, 2 ≤ t → t < c → b < p.getD t 0 := by
    intro t ht2 htc
    have := hcmin t htc
    have h1' : ¬ n ≤ t := by omega
    have h2' : ¬ p.getD t 0 < b := by
      intro h; exact this (Or.inr ⟨ht2, h⟩)
    have := hne_b t (by omega) (by omega)
    omega
  -- from c on entries are < b
  have hsmall : ∀ t, c ≤ t → t < n → p.getD t 0 < b := by
    intro t hct ht
    rcases Nat.lt_or_ge (p.getD t 0) b with h | h
    · exact h
    · exfalso
      have hne := hne_b t (by omega) ht
      have hlt : b < p.getD t 0 := by omega
      rcases hc with hcn' | ⟨hc2', hcs⟩
      · omega
      · rcases Nat.eq_or_lt_of_le hct with heq | hlt2
        · rw [← heq] at hlt; omega
        · exact hsep c t hc2' hlt2 ht hcs hlt
  -- big block is strictly increasing
  have hbigstep : ∀ t, 2 ≤ t → t + 1 < c → p.getD t 0 < p.getD (t + 1) 0 := by
    intro t ht2 htc
    by_contra hcon
    have hne : p.getD t 0 ≠ p.getD (t+1) 0 := by
      intro e; have := nd_getD p (perm_nodup hp) t (t+1) (by omega) (by omega) e; omega
    have hgt : p.getD (t+1) 0 < p.getD t 0 := by omega
    have hb1 := hbig t ht2 (by omega)
    have hb2 := hbig (t+1) (by omega) htc
    apply h2143
    rw [occ2143_iff]
    refine ⟨0, 1, t, t + 1, by omega, by omega, by omega, (by omega : t + 1 < p.length), ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
  have hbigmono := sorted_of_step 2 c hbigstep
  -- small block is strictly increasing
  have hsmallstep : ∀ t, c ≤ t → t + 1 < n → p.getD t 0 < p.getD (t + 1) 0 := by
    intro t hct htn
    by_contra hcon
    have hne : p.getD t 0 ≠ p.getD (t+1) 0 := by
      intro e; have := nd_getD p (perm_nodup hp) t (t+1) (by omega) (by omega) e; omega
    have hgt : p.getD (t+1) 0 < p.getD t 0 := by omega
    have hs1 := hsmall t hct (by omega)
    apply h321
    rw [occ321_iff]
    refine ⟨0, t, t + 1, by omega, by omega, (by omega : t + 1 < p.length), ?_, ?_⟩
    · omega
    · omega
  have hsmallmono := sorted_of_step c n hsmallstep
  -- all large values lie before c: count
  have hlarge_pos : ∀ x, b < x → x ≤ n → ∃ t, 2 ≤ t ∧ t < c ∧ p.getD t 0 = x := by
    intro x hx hxn
    obtain ⟨t, ht, htg⟩ := pos_of_value hp (x := x) (by omega) hxn
    have ht2 : 2 ≤ t := by
      rcases Nat.lt_or_ge t 2 with h | h
      · exfalso
        have : t = 0 ∨ t = 1 := by omega
        rcases this with rfl | rfl <;> omega
      · exact h
    have htc : t < c := by
      by_contra hcon
      have := hsmall t (by omega) ht
      omega
    exact ⟨t, ht2, htc, htg⟩
  -- positions of small values (2 ≤ x < b) are ≥ c and ≥ 2
  have hsmall_pos : ∀ x, 2 ≤ x → x < b → ∃ t, c ≤ t ∧ t < n ∧ p.getD t 0 = x := by
    intro x hx2 hxb
    obtain ⟨t, ht, htg⟩ := pos_of_value hp (x := x) (by omega) (by omega)
    have ht2 : 2 ≤ t := by
      rcases Nat.lt_or_ge t 2 with h | h
      · exfalso
        have : t = 0 ∨ t = 1 := by omega
        rcases this with rfl | rfl <;> omega
      · exact h
    have htc : c ≤ t := by
      by_contra hcon
      have := hbig t ht2 (by omega); omega
    exact ⟨t, htc, ht, htg⟩
  -- big block values are consecutive
  have hbigval : ∀ d, 2 + d < c → p.getD (2 + d) 0 = b + 1 + d := by
    intro d
    induction d with
    | zero =>
      intro hc'
      simp only [Nat.add_zero]
      have hgt := hbig 2 (by omega) hc'
      by_contra hne
      have hgt2 : b + 2 ≤ p.getD 2 0 := by omega
      obtain ⟨t, ht2, htc, htg⟩ := hlarge_pos (b + 1) (by omega) (by have := hbd 2 (by omega); omega)
      have htne : t ≠ 2 := by intro e; rw [e] at htg; omega
      have := hbigmono 2 t (by omega) (by omega) htc
      omega
    | succ d ih =>
      intro hc'
      have hprev := ih (by omega)
      have hstep := hbigmono (2 + d) (2 + d + 1) (by omega) (by omega) hc'
      have hcur : b + 1 + d < p.getD (2 + d + 1) 0 := by omega
      have heq : p.getD (2 + (d + 1)) 0 = p.getD (2 + d + 1) 0 := by rw [show 2 + (d + 1) = 2 + d + 1 by omega]
      rw [heq]
      by_contra hne
      have hgt2 : b + d + 3 ≤ p.getD (2 + d + 1) 0 := by omega
      obtain ⟨t, ht2, htc, htg⟩ := hlarge_pos (b + d + 2) (by omega) (by
        have := hbd (2 + d + 1) (by omega); omega)
      -- t cannot be ≤ 2 + d because values there are ≤ b + 1 + d
      have htgt : 2 + d + 1 < t := by
        rcases Nat.lt_or_ge (2 + d + 1) t with h | h
        · exact h
        · exfalso
          rcases Nat.eq_or_lt_of_le h with heq | hlt
          · rw [heq] at htg; omega
          · -- t < 2+d+1, t ≥ 2
            have := hbigmono t (2 + d + 1) (by omega) hlt hc'
            have htle : p.getD t 0 ≤ b + 1 + d := by
              rcases Nat.eq_or_lt_of_le (show t ≤ 2 + d by omega) with he | hl
              · rw [he]; omega
              · have := hbigmono t (2 + d) (by omega) hl (by omega); omega
            omega
      have := hbigmono (2 + d + 1) t (by omega) htgt htc
      omega
  -- determine c
  have hceq : c = n - b + 2 := by
    by_cases hbn : b = n
    · have : c = 2 := by
        by_contra hcon
        have := hbig 2 (by omega) (by omega)
        have := hbd 2 (by omega)
        omega
      omega
    · obtain ⟨t, ht2, htc, htg⟩ := hlarge_pos n (by omega) (le_refl n)
      have hv := hbigval (t - 2) (by omega)
      rw [show 2 + (t - 2) = t by omega] at hv
      -- upper bound: p[c-1] ≤ n
      have hv2 := hbigval (c - 3) (by omega)
      have hb2 := hbd (2 + (c - 3)) (by omega)
      omega
  refine ⟨b, hk2, hkn, ?_⟩
  apply list_ext_getD
  · rw [hlen, G3_length n 1 b (by omega) (by omega) hkn]
  · intro t ht
    rw [hlen] at ht
    rw [G3_getD n 1 b t (by omega) (by omega) hkn ht]
    rw [ite_eq_right (by omega : ¬ 1 = b)]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [ite_eq_left (show (0:ℕ) + 1 = 1 by omega), ite_eq_right (show ¬ (0:ℕ) + 1 < 1 by omega),
        ite_eq_right (show ¬ (1:ℕ) = b by omega)]
      exact hb.symm
    · rw [ite_eq_right (by omega : ¬ t + 1 < 1), ite_eq_right (by omega : ¬ t + 1 = 1)]
      by_cases ht1 : t = 1
      · subst ht1; rw [ite_eq_left rfl]; exact h1
      · rw [ite_eq_right ht1]
        by_cases htc : t < c
        · have hv := hbigval (t - 2) (by omega)
          rw [show 2 + (t - 2) = t by omega] at hv
          rw [ite_eq_left (by omega : t ≤ 1 + n - b)]
          omega
        · have hct : c ≤ t := by omega
          rw [ite_eq_right (by omega : ¬ t ≤ 1 + n - b)]
          -- small block consecutive
          have hsv : ∀ d, c + d < n → p.getD (c + d) 0 = 2 + d := by
            intro d
            induction d with
            | zero =>
              intro hcn'
              simp only [Nat.add_zero]
              have hs := hsmall c (le_refl c) hcn'
              have hb1 := hbd c (by omega)
              have hn1 := hne_1 c (by omega) hcn'
              by_contra hne
              have hgt2 : 3 ≤ p.getD c 0 := by omega
              have hb3 : 3 ≤ b := by omega
              obtain ⟨s, hsc, hsn, hsg⟩ := hsmall_pos 2 (by omega) (by omega)
              have hsne : s ≠ c := by intro e; rw [e] at hsg; omega
              have := hsmallmono c s (le_refl c) (by omega) hsn
              omega
            | succ d ih =>
              intro hcn'
              have hprev := ih (by omega)
              have hstep := hsmallmono (c + d) (c + d + 1) (by omega) (by omega) hcn'
              have hs := hsmall (c + d + 1) (by omega) hcn'
              have heq : p.getD (c + (d + 1)) 0 = p.getD (c + d + 1) 0 := by
                rw [show c + (d + 1) = c + d + 1 by omega]
              rw [heq]
              by_contra hne
              have hgt : 2 + d + 2 ≤ p.getD (c + d + 1) 0 := by omega
              obtain ⟨s, hsc, hsn, hsg⟩ := hsmall_pos (2 + d + 1) (by omega) (by omega)
              have hsgt : c + d + 1 < s := by
                rcases Nat.lt_or_ge (c + d + 1) s with h | h
                · exact h
                · exfalso
                  rcases Nat.eq_or_lt_of_le h with he | hl
                  · rw [he] at hsg; omega
                  · have hle : p.getD s 0 ≤ 2 + d := by
                      rcases Nat.eq_or_lt_of_le (show s ≤ c + d by omega) with he2 | hl2
                      · rw [he2]; omega
                      · have := hsmallmono s (c + d) hsc hl2 (by omega); omega
                    omega
              have := hsmallmono (c + d + 1) s (by omega) hsgt hsn
              omega
          have hv := hsv (t - c) (by omega)
          rw [show c + (t - c) = t by omega] at hv
          omega

theorem lift_G3 (m a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbm : b ≤ m) :
    lift (G3 m a b) = G3 (m + 1) (a + 1) (b + 1) := by
  apply list_ext_getD
  · rw [lift_length, G3_length m a b ha hab hbm, G3_length (m+1) (a+1) (b+1) (by omega) (by omega) (by omega)]
  · intro t ht
    rw [lift_length, G3_length m a b ha hab hbm] at ht
    cases t with
    | zero =>
      rw [lift_zero, G3_getD (m+1) (a+1) (b+1) 0 (by omega) (by omega) (by omega) (by omega)]
      split_ifs <;> omega
    | succ t =>
      rw [lift_succ _ t (by have := lift_length (G3 m a b); have := G3_length m a b ha hab hbm; omega),
        G3_getD m a b t ha hab hbm (by omega),
        G3_getD (m+1) (a+1) (b+1) (t+1) (by omega) (by omega) (by omega) (by omega)]
      split_ifs <;> omega

theorem fam3_converse : ∀ n : ℕ, ∀ p : List ℕ, p.Perm (List.range' 1 n) →
    EggeFishburnEq40.isFishburn p → ¬ EggeFishburnEq40.occurs [3, 2, 1] p →
    ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] p → ¬ EggeFishburnEq40.occurs [3, 1, 2, 4] p →
    p = List.range' 1 n ∨ ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ p = G3 n a b := by
  intro n
  induction n with
  | zero =>
    intro p hp _ _ _ _
    have hlen := perm_len hp
    left
    cases p with
    | nil => rfl
    | cons x xs => simp at hlen
  | succ m ih =>
    intro p hp hf h321 h2143 h3124
    have hlen := perm_len hp
    have hone := ef_one_pos hp hf h321 (by omega)
    rcases hone with h0 | h1
    · have hq := unlift_perm hp h0
      have hlu := lift_unlift hp h0
      have hqf : EggeFishburnEq40.isFishburn (unlift p) := by
        rw [← fish_lift_iff, hlu]; exact hf
      have hav : ∀ pat ∈ ([[3,2,1],[2,1,4,3],[3,1,2,4]] : List (List ℕ)), ¬ EggeFishburnEq40.occurs pat (unlift p) := by
        intro pat hpat hocc
        have := occ_lift_fwd pat (unlift p) hocc
        rw [hlu] at this
        simp at hpat
        rcases hpat with rfl | rfl | rfl
        · exact h321 this
        · exact h2143 this
        · exact h3124 this
      rcases ih (unlift p) hq hqf (hav _ (by simp)) (hav _ (by simp)) (hav _ (by simp)) with hq' | ⟨a, b, ha, hab, hbm, hq'⟩
      · left
        rw [← hlu, hq', lift_range']
      · right
        refine ⟨a + 1, b + 1, by omega, by omega, by omega, ?_⟩
        rw [← hlu, hq', lift_G3 m a b ha (by omega) (by omega)]
    · right
      have hn2 : 2 ≤ m + 1 := by
        by_contra hc
        have : p.getD 1 0 = 0 := getD_zero_of_ge p 1 (by omega)
        omega
      obtain ⟨b, hb2, hbn, hpe⟩ := fam3_second hp h321 h2143 h3124 h1 hn2
      exact ⟨1, b, by omega, by omega, hbn, hpe⟩

theorem lift_G4 (m a j : ℕ) (ha : 1 ≤ a) (haj : a + 2 ≤ j) (hjm : j ≤ m) :
    lift (G4 m a j) = G4 (m + 1) (a + 1) (j + 1) := by
  apply list_ext_getD
  · rw [lift_length, G4_length m a j ha haj hjm, G4_length (m+1) (a+1) (j+1) (by omega) (by omega) (by omega)]
  · intro t ht
    rw [lift_length, G4_length m a j ha haj hjm] at ht
    cases t with
    | zero =>
      rw [lift_zero, G4_getD (m+1) (a+1) (j+1) 0 (by omega) (by omega) (by omega) (by omega)]
      split_ifs <;> omega
    | succ t =>
      rw [lift_succ _ t (by have := lift_length (G4 m a j); have := G4_length m a j ha haj hjm; omega),
        G4_getD m a j t ha haj hjm (by omega),
        G4_getD (m+1) (a+1) (j+1) (t+1) (by omega) (by omega) (by omega) (by omega)]
      split_ifs <;> omega

theorem G1_adj_eq (n a : ℕ) (ha : 1 ≤ a) (han : a + 1 ≤ n) :
    G1 n 1 2 = [2, 1] ++ List.range' 3 (n - 2) ∨ True := Or.inr trivial

/-! Converse for family 4, case where 1 is in position 1. -/
theorem fam4_second {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (h321 : ¬ EggeFishburnEq40.occurs [3, 2, 1] p)
    (h2143 : ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] p)
    (h4123 : ¬ EggeFishburnEq40.occurs [4, 1, 2, 3] p)
    (h1 : p.getD 1 0 = 1) (hn : 2 ≤ n) :
    (p.getD 0 0 = 2 ∧ p = [2, 1] ++ List.range' 3 (n - 2)) ∨
    ∃ j, 3 ≤ j ∧ j ≤ n ∧ p = G4 n 1 j := by
  have hlen : p.length = n := perm_len hp
  have h0 : 0 < p.length := by omega
  have hbd : ∀ t, t < n → 1 ≤ p.getD t 0 ∧ p.getD t 0 ≤ n := fun t ht => perm_getD_bounds hp t (by omega)
  have hk2 : 2 ≤ p.getD 0 0 := by
    have := hbd 0 (by omega)
    have hne : p.getD 0 0 ≠ 1 := by
      intro e
      have := nd_getD p (perm_nodup hp) 0 1 h0 (by omega) (by rw [e, h1])
      omega
    omega
  have hkn : p.getD 0 0 ≤ n := (hbd 0 (by omega)).2
  set k := p.getD 0 0 with hk
  have hne1 : ∀ t, 2 ≤ t → t < n → p.getD t 0 ≠ 1 := by
    intro t ht1 ht e
    have := nd_getD p (perm_nodup hp) t 1 (by omega) (by omega) (by rw [e, h1])
    omega
  have hnek : ∀ t, 1 ≤ t → t < n → p.getD t 0 ≠ k := by
    intro t ht1 ht e
    have := nd_getD p (perm_nodup hp) t 0 (by omega) h0 (by rw [e])
    omega
  -- k is 2 or 3
  have hk3 : k ≤ 3 := by
    by_contra hcon
    have hk4 : 4 ≤ k := by omega
    have hn4 : 4 ≤ n := by omega
    obtain ⟨s2, hs2, hs2g⟩ := pos_of_value hp (x := 2) (by omega) (by omega)
    obtain ⟨s3, hs3, hs3g⟩ := pos_of_value hp (x := 3) (by omega) (by omega)
    have hs2' : 2 ≤ s2 := by
      rcases Nat.lt_or_ge s2 2 with h | h
      · exfalso; have : s2 = 0 ∨ s2 = 1 := by omega
        rcases this with rfl | rfl <;> omega
      · exact h
    have hs3' : 2 ≤ s3 := by
      rcases Nat.lt_or_ge s3 2 with h | h
      · exfalso; have : s3 = 0 ∨ s3 = 1 := by omega
        rcases this with rfl | rfl <;> omega
      · exact h
    have hne23 : s2 ≠ s3 := by intro e; rw [e] at hs2g; omega
    rcases Nat.lt_or_ge s3 s2 with hlt | hge
    · apply h321
      rw [occ321_iff]
      refine ⟨0, s3, s2, by omega, hlt, (by omega : s2 < p.length), ?_, ?_⟩ <;> omega
    · have hlt : s2 < s3 := by omega
      apply h4123
      rw [occ4123_iff]
      refine ⟨0, 1, s2, s3, by omega, by omega, hlt, (by omega : s3 < p.length), ?_, ?_, ?_⟩ <;> omega
  by_cases hk2' : k = 2
  · left
    refine ⟨hk2', ?_⟩
    -- tail strictly increasing
    have hstep : ∀ t, 2 ≤ t → t + 1 < n → p.getD t 0 < p.getD (t + 1) 0 := by
      intro t ht2 htn
      by_contra hcon
      have hne : p.getD t 0 ≠ p.getD (t+1) 0 := by
        intro e; have := nd_getD p (perm_nodup hp) t (t+1) (by omega) (by omega) e; omega
      have hy := hbd (t+1) (by omega)
      have hx := hbd t (by omega)
      have hy1 := hne1 (t+1) (by omega) (by omega)
      have hy2 : p.getD (t+1) 0 ≠ 2 := by
        intro e; have := hnek (t+1) (by omega) (by omega); omega
      apply h2143
      rw [occ2143_iff]
      refine ⟨0, 1, t, t + 1, by omega, by omega, by omega, (by omega : t + 1 < p.length), ?_, ?_, ?_⟩ <;> omega
    have hmono := sorted_of_step 2 n hstep
    -- values: p[t] = t+1 for t ≥ 2
    have hval : ∀ d, 2 + d < n → p.getD (2 + d) 0 = 3 + d := by
      intro d
      induction d with
      | zero =>
        intro h
        simp only [Nat.add_zero]
        have hb := hbd 2 (by omega)
        have n1 := hne1 2 (by omega) h
        have n2 : p.getD 2 0 ≠ 2 := by intro e; have := hnek 2 (by omega) h; omega
        by_contra hne
        have hge : 4 ≤ p.getD 2 0 := by omega
        obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := 3) (by omega) (by omega)
        have hs2 : 2 ≤ s := by
          rcases Nat.lt_or_ge s 2 with h' | h'
          · exfalso; have : s = 0 ∨ s = 1 := by omega
            rcases this with rfl | rfl <;> omega
          · exact h'
        have hsne : s ≠ 2 := by intro e; rw [e] at hsg; omega
        have := hmono 2 s (by omega) (by omega) hs
        omega
      | succ d ih =>
        intro h
        have hprev := ih (by omega)
        have hstep' := hmono (2 + d) (2 + d + 1) (by omega) (by omega) h
        have heq : p.getD (2 + (d + 1)) 0 = p.getD (2 + d + 1) 0 := by rw [show 2 + (d + 1) = 2 + d + 1 by omega]
        rw [heq]
        have hb := hbd (2 + d + 1) (by omega)
        by_contra hne
        have hge : 3 + d + 2 ≤ p.getD (2 + d + 1) 0 := by omega
        obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := 3 + d + 1) (by omega) (by omega)
        have hs2 : 2 ≤ s := by
          rcases Nat.lt_or_ge s 2 with h' | h'
          · exfalso; have : s = 0 ∨ s = 1 := by omega
            rcases this with rfl | rfl
            · omega
            · omega
          · exact h'
        -- s > 2+d+1
        have hsgt : 2 + d + 1 < s := by
          rcases Nat.lt_or_ge (2 + d + 1) s with h' | h'
          · exact h'
          · exfalso
            rcases Nat.eq_or_lt_of_le h' with he | hl
            · rw [he] at hsg; omega
            · have hle : p.getD s 0 ≤ 3 + d := by
                rcases Nat.eq_or_lt_of_le (show s ≤ 2 + d by omega) with he2 | hl2
                · rw [he2]; omega
                · have := hmono s (2 + d) hs2 hl2 (by omega); omega
              omega
        have := hmono (2 + d + 1) s (by omega) hsgt hs
        omega
    apply list_ext_getD
    · simp [hlen]; omega
    · intro t ht
      rw [hlen] at ht
      have hrhs : ([2, 1] ++ List.range' 3 (n - 2)).getD t 0 = if t = 0 then 2 else if t = 1 then 1 else t + 1 := by
        rw [getD_eq_getElem?_getD, app_getElem?']
        simp only [List.length_cons, List.length_nil]
        by_cases ht2 : t < 2
        · rw [ite_eq_left ht2]
          have : t = 0 ∨ t = 1 := by omega
          rcases this with rfl | rfl <;> rfl
        · rw [ite_eq_right ht2, rg_getElem?, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          simp; omega
      rw [hrhs]
      by_cases ht0 : t = 0
      · subst ht0; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right ht0]
        by_cases ht1 : t = 1
        · subst ht1; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right ht1]
          have hv := hval (t - 2) (by omega)
          rw [show 2 + (t - 2) = t by omega] at hv
          omega
  · right
    have hk3' : k = 3 := by omega
    -- position of 2
    have hn3 : 3 ≤ n := by omega
    obtain ⟨r, hr, hrg⟩ := pos_of_value hp (x := 2) (by omega) (by omega)
    have hr2 : 2 ≤ r := by
      rcases Nat.lt_or_ge r 2 with h | h
      · exfalso; have : r = 0 ∨ r = 1 := by omega
        rcases this with rfl | rfl <;> omega
      · exact h
    have hne2 : ∀ t, t ≠ r → t < n → p.getD t 0 ≠ 2 := by
      intro t htr ht e
      have := nd_getD p (perm_nodup hp) t r (by omega) (by omega) (by rw [e, hrg])
      exact htr this
    -- before r (t ≥ 2) values ≥ 4
    have hbefore : ∀ t, 2 ≤ t → t < r → 4 ≤ p.getD t 0 := by
      intro t ht2 htr
      have := hbd t (by omega)
      have n1 := hne1 t ht2 (by omega)
      have n2 := hne2 t (by omega) (by omega)
      have n3 : p.getD t 0 ≠ 3 := by intro e; have := hnek t (by omega) (by omega); omega
      omega
    have hafter : ∀ t, r < t → t < n → 4 ≤ p.getD t 0 := by
      intro t hrt ht
      have := hbd t ht
      have n1 := hne1 t (by omega) ht
      have n2 := hne2 t (by omega) ht
      have n3 : p.getD t 0 ≠ 3 := by intro e; have := hnek t (by omega) ht; omega
      omega
    -- increasing before r
    have hstepb : ∀ t, 2 ≤ t → t + 1 < r → p.getD t 0 < p.getD (t + 1) 0 := by
      intro t ht2 htr
      by_contra hcon
      have hne : p.getD t 0 ≠ p.getD (t+1) 0 := by
        intro e; have := nd_getD p (perm_nodup hp) t (t+1) (by omega) (by omega) e; omega
      have h4a := hbefore t ht2 (by omega)
      have h4b := hbefore (t+1) (by omega) htr
      apply h2143
      rw [occ2143_iff]
      refine ⟨0, 1, t, t + 1, by omega, by omega, by omega, (by omega : t + 1 < p.length), ?_, ?_, ?_⟩ <;> omega
    have hmonob := sorted_of_step 2 r hstepb
    -- increasing after r
    have hstepa : ∀ t, r < t → t + 1 < n → p.getD t 0 < p.getD (t + 1) 0 := by
      intro t hrt htn
      by_contra hcon
      have hne : p.getD t 0 ≠ p.getD (t+1) 0 := by
        intro e; have := nd_getD p (perm_nodup hp) t (t+1) (by omega) (by omega) e; omega
      have h4a := hafter t hrt (by omega)
      have h4b := hafter (t+1) (by omega) htn
      apply h2143
      rw [occ2143_iff]
      refine ⟨0, r, t, t + 1, by omega, by omega, by omega, (by omega : t + 1 < p.length), ?_, ?_, ?_⟩ <;> omega
    have hmonoa := sorted_of_step (r + 1) n hstepa
    -- before r: p[t] = t + 2
    have hbval : ∀ d, 2 + d < r → p.getD (2 + d) 0 = 4 + d := by
      intro d
      induction d with
      | zero =>
        intro h
        simp only [Nat.add_zero]
        have h4 := hbefore 2 (by omega) h
        by_contra hne
        have hge : 5 ≤ p.getD 2 0 := by omega
        obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := 4) (by omega) (by omega)
        have hs2 : 2 ≤ s := by
          rcases Nat.lt_or_ge s 2 with h' | h'
          · exfalso; have : s = 0 ∨ s = 1 := by omega
            rcases this with rfl | rfl <;> omega
          · exact h'
        have hsne : s ≠ r := by intro e; rw [e] at hsg; omega
        rcases Nat.lt_or_ge s r with hsr | hsr
        · have hsne2 : s ≠ 2 := by intro e; rw [e] at hsg; omega
          have := hmonob 2 s (by omega) (by omega) hsr
          omega
        · -- s > r: then p[r-1] ≥ 4 and ... value 4 after r means before r all ≥ 5? 
          -- p[2] ≥ 5 and increasing, so all before r ≥ 5, and after r: p[r+1] ≤ 4? 
          -- s > r, p[s] = 4. If s > r+1, p[r+1] < p[s] = 4 and p[r+1] ≥ 4 impossible.
          -- so s = r+1, p[r+1] = 4. Then no contradiction yet?? 
          -- Actually 3,1,5,...,4? Check 2143: positions 0,1,2,s: 3,1,5,4. 2143 requires p1<p0<p_s<p2: 1<3<4<5 yes!
          have := hbefore 2 (by omega) h
          apply h2143
          rw [occ2143_iff]
          refine ⟨0, 1, 2, s, by omega, by omega, by omega, (by omega : s < p.length), ?_, ?_, ?_⟩ <;> omega
      | succ d ih =>
        intro h
        have hprev := ih (by omega)
        have hstep' := hmonob (2 + d) (2 + d + 1) (by omega) (by omega) h
        have heq : p.getD (2 + (d + 1)) 0 = p.getD (2 + d + 1) 0 := by rw [show 2 + (d + 1) = 2 + d + 1 by omega]
        rw [heq]
        have hb := hbd (2 + d + 1) (by omega)
        by_contra hne
        have hge : 4 + d + 2 ≤ p.getD (2 + d + 1) 0 := by omega
        obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := 4 + d + 1) (by omega) (by omega)
        have hs2 : 2 ≤ s := by
          rcases Nat.lt_or_ge s 2 with h' | h'
          · exfalso; have : s = 0 ∨ s = 1 := by omega
            rcases this with rfl | rfl <;> omega
          · exact h'
        have hsr : s ≠ r := by intro e; rw [e] at hsg; omega
        rcases Nat.lt_or_ge s r with hslt | hsge
        · have hsgt : 2 + d + 1 < s := by
            rcases Nat.lt_or_ge (2 + d + 1) s with h' | h'
            · exact h'
            · exfalso
              rcases Nat.eq_or_lt_of_le h' with he | hl
              · rw [he] at hsg; omega
              · have hle : p.getD s 0 ≤ 4 + d := by
                  rcases Nat.eq_or_lt_of_le (show s ≤ 2 + d by omega) with he2 | hl2
                  · rw [he2]; omega
                  · have := hmonob s (2 + d) hs2 hl2 (by omega); omega
                omega
          have := hmonob (2 + d + 1) s (by omega) hsgt hslt
          omega
        · -- s > r: 2143 on positions 0, 1, 2+d+1, s : 3, 1, big, 4+d+1
          apply h2143
          rw [occ2143_iff]
          refine ⟨0, 1, 2 + d + 1, s, by omega, by omega, by omega, (by omega : s < p.length), ?_, ?_, ?_⟩ <;> omega
    -- after r: p[t] = t + 1
    have haval : ∀ d, r + 1 + d < n → p.getD (r + 1 + d) 0 = r + 2 + d := by
      intro d
      induction d with
      | zero =>
        intro h
        simp only [Nat.add_zero]
        have h4 := hafter (r + 1) (by omega) h
        -- p[r+1] = r+2. Values ≤ r+1 are: 1,2,3 and 4..r+1 which are before r (positions 2..r-1), so p[r+1] ≥ r+2
        have hlow : r + 2 ≤ p.getD (r + 1) 0 := by
          by_contra hcon
          -- p[r+1] ≤ r+1, and ≥ 4 so 4 ≤ p ≤ r+1, hence r ≥ 3, and its position is before r
          have hb := hbd (r+1) h
          obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := p.getD (r+1) 0) (by omega) (by omega)
          have hse : s = r + 1 := nd_getD p (perm_nodup hp) s (r+1) (by omega) (by omega) hsg
          have hv4 : 4 ≤ p.getD (r+1) 0 := h4
          have hvr : p.getD (r+1) 0 ≤ r + 1 := by omega
          -- position of value v = p[r+1] is  v - 2, from hbval
          have hv := hbval (p.getD (r+1) 0 - 4) (by omega)
          have hpos : p.getD (2 + (p.getD (r+1) 0 - 4)) 0 = p.getD (r+1) 0 := by omega
          have := nd_getD p (perm_nodup hp) (2 + (p.getD (r+1) 0 - 4)) (r+1) (by omega) (by omega) hpos
          omega
        by_contra hne
        have hge : r + 3 ≤ p.getD (r + 1) 0 := by omega
        obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := r + 2) (by omega) (by omega)
        -- s cannot be ≤ r
        have hsgt : r + 1 < s := by
          rcases Nat.lt_or_ge (r + 1) s with h' | h'
          · exact h'
          · exfalso
            rcases Nat.eq_or_lt_of_le h' with he | hl
            · rw [he] at hsg; omega
            · -- s ≤ r
              rcases Nat.lt_or_ge s 2 with h2 | h2
              · have : s = 0 ∨ s = 1 := by omega
                rcases this with rfl | rfl <;> omega
              · rcases Nat.lt_or_ge s r with h3 | h3
                · have := hbval (s - 2) (by omega)
                  rw [show 2 + (s - 2) = s by omega] at this
                  omega
                · have : s = r := by omega
                  rw [this] at hsg; omega
        have := hmonoa (r + 1) s (by omega) hsgt hs
        omega
      | succ d ih =>
        intro h
        have hprev := ih (by omega)
        have hstep' := hmonoa (r + 1 + d) (r + 1 + d + 1) (by omega) (by omega) h
        have heq : p.getD (r + 1 + (d + 1)) 0 = p.getD (r + 1 + d + 1) 0 := by
          rw [show r + 1 + (d + 1) = r + 1 + d + 1 by omega]
        rw [heq]
        have hb := hbd (r + 1 + d + 1) (by omega)
        by_contra hne
        have hge : r + 2 + d + 2 ≤ p.getD (r + 1 + d + 1) 0 := by omega
        obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := r + 2 + d + 1) (by omega) (by omega)
        have hsgt : r + 1 + d + 1 < s := by
          rcases Nat.lt_or_ge (r + 1 + d + 1) s with h' | h'
          · exact h'
          · exfalso
            rcases Nat.eq_or_lt_of_le h' with he | hl
            · rw [he] at hsg; omega
            · -- s < r+1+d+1: value at s ≤ r+2+d unless s ≤ r
              rcases Nat.lt_or_ge r s with hrs | hsr
              · have hle : p.getD s 0 ≤ r + 2 + d := by
                  rcases Nat.eq_or_lt_of_le (show s ≤ r + 1 + d by omega) with he2 | hl2
                  · rw [he2]; omega
                  · have := hmonoa s (r + 1 + d) (by omega) hl2 (by omega); omega
                omega
              · -- s ≤ r
                rcases Nat.lt_or_ge s 2 with h2 | h2
                · have : s = 0 ∨ s = 1 := by omega
                  rcases this with rfl | rfl <;> omega
                · rcases Nat.lt_or_ge s r with h3 | h3
                  · have := hbval (s - 2) (by omega)
                    rw [show 2 + (s - 2) = s by omega] at this
                    omega
                  · have : s = r := by omega
                    rw [this] at hsg; omega
        have := hmonoa (r + 1 + d + 1) s (by omega) hsgt hs
        omega
    refine ⟨r + 1, by omega, by omega, ?_⟩
    apply list_ext_getD
    · rw [hlen, G4_length n 1 (r + 1) (by omega) (by omega) (by omega)]
    · intro t ht
      rw [hlen] at ht
      rw [G4_getD n 1 (r + 1) t (by omega) (by omega) (by omega) ht]
      by_cases ht0 : t = 0
      · subst ht0
        split_ifs <;> omega
      · rw [ite_eq_right (by omega : ¬ t + 1 < 1)]
        by_cases ht1 : t = 1
        · subst ht1
          split_ifs <;> omega
        · rw [ite_eq_right (by omega : ¬ t + 1 = 1), ite_eq_right (by omega : ¬ t = 1)]
          by_cases htr : t < r
          · rw [ite_eq_left (by omega : t + 2 ≤ r + 1)]
            have := hbval (t - 2) (by omega)
            rw [show 2 + (t - 2) = t by omega] at this
            omega
          · rw [ite_eq_right (by omega : ¬ t + 2 ≤ r + 1)]
            by_cases htr' : t = r
            · subst htr'
              rw [ite_eq_left (by omega : t + 1 = t + 1)]
              omega
            · rw [ite_eq_right (by omega : ¬ t + 1 = r + 1)]
              have := haval (t - (r + 1)) (by omega)
              rw [show r + 1 + (t - (r + 1)) = t by omega] at this
              omega

theorem fam4_converse : ∀ n : ℕ, ∀ p : List ℕ, p.Perm (List.range' 1 n) →
    EggeFishburnEq40.isFishburn p → ¬ EggeFishburnEq40.occurs [3, 2, 1] p →
    ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] p → ¬ EggeFishburnEq40.occurs [4, 1, 2, 3] p →
    p = List.range' 1 n ∨ (∃ a, 1 ≤ a ∧ a + 1 ≤ n ∧ p = G1 n a (a + 1)) ∨
    ∃ a j, 1 ≤ a ∧ a + 2 ≤ j ∧ j ≤ n ∧ p = G4 n a j := by
  intro n
  induction n with
  | zero =>
    intro p hp _ _ _ _
    have hlen := perm_len hp
    left
    cases p with
    | nil => rfl
    | cons x xs => simp at hlen
  | succ m ih =>
    intro p hp hf h321 h2143 h4123
    have hlen := perm_len hp
    have hone := ef_one_pos hp hf h321 (by omega)
    rcases hone with h0 | h1
    · have hq := unlift_perm hp h0
      have hlu := lift_unlift hp h0
      have hqf : EggeFishburnEq40.isFishburn (unlift p) := by
        rw [← fish_lift_iff, hlu]; exact hf
      have hav : ∀ pat ∈ ([[3,2,1],[2,1,4,3],[4,1,2,3]] : List (List ℕ)), ¬ EggeFishburnEq40.occurs pat (unlift p) := by
        intro pat hpat hocc
        have := occ_lift_fwd pat (unlift p) hocc
        rw [hlu] at this
        simp at hpat
        rcases hpat with rfl | rfl | rfl
        · exact h321 this
        · exact h2143 this
        · exact h4123 this
      rcases ih (unlift p) hq hqf (hav _ (by simp)) (hav _ (by simp)) (hav _ (by simp)) with hq' | ⟨a, ha, han, hq'⟩ | ⟨a, j, ha, haj, hjm, hq'⟩
      · left
        rw [← hlu, hq', lift_range']
      · right; left
        refine ⟨a + 1, by omega, by omega, ?_⟩
        rw [← hlu, hq', lift_G1 m a (a + 1) ha (by omega) (by omega)]
      · right; right
        refine ⟨a + 1, j + 1, by omega, by omega, by omega, ?_⟩
        rw [← hlu, hq', lift_G4 m a j ha haj hjm]
    · have hn2 : 2 ≤ m + 1 := by
        by_contra hc
        have : p.getD 1 0 = 0 := getD_zero_of_ge p 1 (by omega)
        omega
      rcases fam4_second hp h321 h2143 h4123 h1 hn2 with ⟨hk, hpe⟩ | ⟨j, hj3, hjn, hpe⟩
      · right; left
        refine ⟨1, by omega, by omega, ?_⟩
        rw [hpe, G1_one_two (m + 1) (by omega)]
      · right; right
        exact ⟨1, j, by omega, by omega, hjn, hpe⟩

/-! Family 2, case where 1 is in position 1. -/
theorem fam2_second {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (hf : EggeFishburnEq40.isFishburn p)
    (h321 : ¬ EggeFishburnEq40.occurs [3, 2, 1] p)
    (h1423 : ¬ EggeFishburnEq40.occurs [1, 4, 2, 3] p)
    (h2143 : ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] p)
    (h1 : p.getD 1 0 = 1) (hn : 2 ≤ n) :
    p = G1 n 1 2 ∨ ∃ k j, 3 ≤ k ∧ k ≤ j ∧ j ≤ n ∧ p = G2 n k j := by
  have hlen : p.length = n := perm_len hp
  have h0 : 0 < p.length := by omega
  have hbd : ∀ t, t < n → 1 ≤ p.getD t 0 ∧ p.getD t 0 ≤ n := fun t ht => perm_getD_bounds hp t (by omega)
  have hk2 : 2 ≤ p.getD 0 0 := by
    have := hbd 0 (by omega)
    have hne : p.getD 0 0 ≠ 1 := by
      intro e
      have := nd_getD p (perm_nodup hp) 0 1 h0 (by omega) (by rw [e, h1])
      omega
    omega
  have hkn : p.getD 0 0 ≤ n := (hbd 0 (by omega)).2
  set k := p.getD 0 0 with hk
  have hne1 : ∀ t, 2 ≤ t → t < n → p.getD t 0 ≠ 1 := by
    intro t ht1 ht e
    have := nd_getD p (perm_nodup hp) t 1 (by omega) (by omega) (by rw [e, h1])
    omega
  have hnek : ∀ t, 1 ≤ t → t < n → p.getD t 0 ≠ k := by
    intro t ht1 ht e
    have := nd_getD p (perm_nodup hp) t 0 (by omega) h0 (by rw [e])
    omega
  by_cases hk2' : k = 2
  · left
    have hstep : ∀ t, 2 ≤ t → t + 1 < n → p.getD t 0 < p.getD (t + 1) 0 := by
      intro t ht2 htn
      by_contra hcon
      have hne : p.getD t 0 ≠ p.getD (t+1) 0 := by
        intro e; have := nd_getD p (perm_nodup hp) t (t+1) (by omega) (by omega) e; omega
      have hy := hbd (t+1) (by omega)
      have hy1 := hne1 (t+1) (by omega) (by omega)
      have hy2 : p.getD (t+1) 0 ≠ 2 := by
        intro e; have := hnek (t+1) (by omega) (by omega); omega
      apply h2143
      rw [occ2143_iff]
      refine ⟨0, 1, t, t + 1, by omega, by omega, by omega, (by omega : t + 1 < p.length), ?_, ?_, ?_⟩ <;> omega
    have hmono := sorted_of_step 2 n hstep
    have hval : ∀ d, 2 + d < n → p.getD (2 + d) 0 = 3 + d := by
      intro d
      induction d with
      | zero =>
        intro h
        simp only [Nat.add_zero]
        have hb := hbd 2 (by omega)
        have n1 := hne1 2 (by omega) h
        have n2 : p.getD 2 0 ≠ 2 := by intro e; have := hnek 2 (by omega) h; omega
        by_contra hne
        have hge : 4 ≤ p.getD 2 0 := by omega
        obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := 3) (by omega) (by omega)
        have hs2 : 2 ≤ s := by
          rcases Nat.lt_or_ge s 2 with h' | h'
          · exfalso; have : s = 0 ∨ s = 1 := by omega
            rcases this with rfl | rfl <;> omega
          · exact h'
        have hsne : s ≠ 2 := by intro e; rw [e] at hsg; omega
        have := hmono 2 s (by omega) (by omega) hs
        omega
      | succ d ih =>
        intro h
        have hprev := ih (by omega)
        have hstep' := hmono (2 + d) (2 + d + 1) (by omega) (by omega) h
        have heq : p.getD (2 + (d + 1)) 0 = p.getD (2 + d + 1) 0 := by rw [show 2 + (d + 1) = 2 + d + 1 by omega]
        rw [heq]
        have hb := hbd (2 + d + 1) (by omega)
        by_contra hne
        have hge : 3 + d + 2 ≤ p.getD (2 + d + 1) 0 := by omega
        obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := 3 + d + 1) (by omega) (by omega)
        have hs2 : 2 ≤ s := by
          rcases Nat.lt_or_ge s 2 with h' | h'
          · exfalso; have : s = 0 ∨ s = 1 := by omega
            rcases this with rfl | rfl <;> omega
          · exact h'
        have hsgt : 2 + d + 1 < s := by
          rcases Nat.lt_or_ge (2 + d + 1) s with h' | h'
          · exact h'
          · exfalso
            rcases Nat.eq_or_lt_of_le h' with he | hl
            · rw [he] at hsg; omega
            · have hle : p.getD s 0 ≤ 3 + d := by
                rcases Nat.eq_or_lt_of_le (show s ≤ 2 + d by omega) with he2 | hl2
                · rw [he2]; omega
                · have := hmono s (2 + d) hs2 hl2 (by omega); omega
              omega
        have := hmono (2 + d + 1) s (by omega) hsgt hs
        omega
    rw [G1_one_two n (by omega)]
    apply list_ext_getD
    · simp [hlen]; omega
    · intro t ht
      rw [hlen] at ht
      have hrhs : ([2, 1] ++ List.range' 3 (n - 2)).getD t 0 = if t = 0 then 2 else if t = 1 then 1 else t + 1 := by
        rw [getD_eq_getElem?_getD, app_getElem?']
        simp only [List.length_cons, List.length_nil]
        by_cases ht2 : t < 2
        · rw [ite_eq_left ht2]
          have : t = 0 ∨ t = 1 := by omega
          rcases this with rfl | rfl <;> rfl
        · rw [ite_eq_right ht2, rg_getElem?, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          simp; omega
      rw [hrhs]
      by_cases ht0 : t = 0
      · subst ht0; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right ht0]
        by_cases ht1 : t = 1
        · subst ht1; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right ht1]
          have hv := hval (t - 2) (by omega)
          rw [show 2 + (t - 2) = t by omega] at hv
          omega
  · right
    have hk3 : 3 ≤ k := by omega
    have hpre := fam2_prefix hp h321 h1423 h1 k hk.symm hk3
    -- position of k-1
    obtain ⟨r, hr, hrg⟩ := pos_of_value hp (x := k - 1) (by omega) (by omega)
    have hrk : k - 1 ≤ r := by
      by_contra hcon
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h] at hrg; omega
      · have := hpre r (by omega) (by omega); omega
    have hner : ∀ t, t ≠ r → t < n → p.getD t 0 ≠ k - 1 := by
      intro t htr ht e
      have := nd_getD p (perm_nodup hp) t r (by omega) (by omega) (by rw [e, hrg])
      exact htr this
    -- entries strictly between leading block and r are > k
    have hmid : ∀ t, k - 1 ≤ t → t < r → k + 1 ≤ p.getD t 0 := by
      intro t hkt htr
      have hb := hbd t (by omega)
      have hle : k ≤ p.getD t 0 ∨ p.getD t 0 ≤ k - 1 := by omega
      rcases Nat.lt_or_ge (p.getD t 0) k with h | h
      · exfalso
        -- value ≤ k-1; if < k-1 it is in leading block
        rcases Nat.lt_or_ge (p.getD t 0) (k - 1) with h' | h'
        · have := hpre (p.getD t 0) (by omega) (by omega)
          have := nd_getD p (perm_nodup hp) (p.getD t 0) t (by omega) (by omega) this
          omega
        · have : p.getD t 0 = k - 1 := by omega
          have := hner t (by omega) (by omega) this
          omega
      · have := hnek t (by omega) (by omega)
        omega
    -- after r, entries are > k or ... not k-1, not leading values
    have hafter : ∀ t, r < t → t < n → k + 1 ≤ p.getD t 0 := by
      intro t hrt ht
      have hb := hbd t ht
      rcases Nat.lt_or_ge (p.getD t 0) k with h | h
      · exfalso
        rcases Nat.lt_or_ge (p.getD t 0) (k - 1) with h' | h'
        · have hp' := hpre (p.getD t 0) (by omega) (by omega)
          have := nd_getD p (perm_nodup hp) (p.getD t 0) t (by omega) (by omega) hp'
          omega
        · have : p.getD t 0 = k - 1 := by omega
          have := hner t (by omega) ht this
          omega
      · have := hnek t (by omega) ht
        omega
    -- middle increasing
    have hstepm : ∀ t, k - 1 ≤ t → t + 1 < r → p.getD t 0 < p.getD (t + 1) 0 := by
      intro t hkt htr
      by_contra hcon
      have hne : p.getD t 0 ≠ p.getD (t+1) 0 := by
        intro e; have := nd_getD p (perm_nodup hp) t (t+1) (by omega) (by omega) e; omega
      have hm1 := hmid t hkt (by omega)
      have hm2 := hmid (t+1) (by omega) htr
      -- 2143 with positions 0, k-2, t, t+1; position k-2 has value k-2
      have hpk2 : p.getD (k - 2) 0 = k - 2 := hpre (k - 2) (by omega) (by omega)
      apply h2143
      rw [occ2143_iff]
      refine ⟨0, k - 2, t, t + 1, by omega, by omega, by omega, (by omega : t + 1 < p.length), ?_, ?_, ?_⟩ <;> omega
    have hmonom := sorted_of_step (k - 1) r hstepm
    -- after increasing
    have hstepa : ∀ t, r < t → t + 1 < n → p.getD t 0 < p.getD (t + 1) 0 := by
      intro t hrt htn
      by_contra hcon
      have hne : p.getD t 0 ≠ p.getD (t+1) 0 := by
        intro e; have := nd_getD p (perm_nodup hp) t (t+1) (by omega) (by omega) e; omega
      have ha1 := hafter t hrt (by omega)
      have ha2 := hafter (t+1) (by omega) htn
      have hpk2 : p.getD (k - 2) 0 = k - 2 := hpre (k - 2) (by omega) (by omega)
      -- 2143 positions 0, r? use k-2 and r: p[k-2]=k-2, p[r]=k-1
      apply h2143
      rw [occ2143_iff]
      refine ⟨0, k - 2, t, t + 1, by omega, by omega, by omega, (by omega : t + 1 < p.length), ?_, ?_, ?_⟩ <;> omega
    have hmonoa := sorted_of_step (r + 1) n hstepa
    -- values in middle are consecutive starting at k+1
    have hmval : ∀ d, k - 1 + d < r → p.getD (k - 1 + d) 0 = k + 1 + d := by
      intro d
      induction d with
      | zero =>
        intro h
        simp only [Nat.add_zero]
        have hlow := hmid (k - 1) (by omega) h
        by_contra hne
        have hge : k + 2 ≤ p.getD (k - 1) 0 := by omega
        obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := k + 1) (by omega) (by omega)
        have hsk : k - 1 ≤ s := by
          by_contra hcon
          rcases Nat.eq_zero_or_pos s with h' | h'
          · rw [h'] at hsg; omega
          · have := hpre s (by omega) (by omega); omega
        have hsne : s ≠ r := by intro e; rw [e] at hsg; omega
        rcases Nat.lt_or_ge s r with hsr | hsr
        · have hsne2 : s ≠ k - 1 := by intro e; rw [e] at hsg; omega
          have := hmonom (k - 1) s (by omega) (by omega) hsr
          omega
        · -- s > r: 1423? positions k-2, k-1, r, s: values k-2, ≥k+2, k-1, k+1
          -- 1423: p[i] < p[k] < p[l] < p[j]
          -- i=k-2: k-2, j = k-1: big, k=r: k-1, l=s: k+1. k-2 < k-1 < k+1 < big. Yes if s > r.
          have hpk2 : p.getD (k - 2) 0 = k - 2 := hpre (k - 2) (by omega) (by omega)
          apply h1423
          rw [occ1423_iff]
          refine ⟨k - 2, k - 1, r, s, by omega, by omega, by omega, (by omega : s < p.length), ?_, ?_, ?_⟩ <;> omega
      | succ d ih =>
        intro h
        have hprev := ih (by omega)
        have hstep' := hmonom (k - 1 + d) (k - 1 + d + 1) (by omega) (by omega) h
        have heq : p.getD (k - 1 + (d + 1)) 0 = p.getD (k - 1 + d + 1) 0 := by
          rw [show k - 1 + (d + 1) = k - 1 + d + 1 by omega]
        rw [heq]
        have hb := hbd (k - 1 + d + 1) (by omega)
        by_contra hne
        have hge : k + 1 + d + 2 ≤ p.getD (k - 1 + d + 1) 0 := by omega
        obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := k + 1 + d + 1) (by omega) (by omega)
        have hsk : k - 1 ≤ s := by
          by_contra hcon
          rcases Nat.eq_zero_or_pos s with h' | h'
          · rw [h'] at hsg; omega
          · have := hpre s (by omega) (by omega); omega
        have hsne : s ≠ r := by intro e; rw [e] at hsg; omega
        rcases Nat.lt_or_ge s r with hsr | hsr
        · have hsgt : k - 1 + d + 1 < s := by
            rcases Nat.lt_or_ge (k - 1 + d + 1) s with h' | h'
            · exact h'
            · exfalso
              rcases Nat.eq_or_lt_of_le h' with he | hl
              · rw [he] at hsg; omega
              · have hle : p.getD s 0 ≤ k + 1 + d := by
                  rcases Nat.eq_or_lt_of_le (show s ≤ k - 1 + d by omega) with he2 | hl2
                  · rw [he2]; omega
                  · have := hmonom s (k - 1 + d) hsk hl2 (by omega); omega
                omega
          have := hmonom (k - 1 + d + 1) s (by omega) hsgt hsr
          omega
        · have hpk2 : p.getD (k - 2) 0 = k - 2 := hpre (k - 2) (by omega) (by omega)
          apply h1423
          rw [occ1423_iff]
          refine ⟨k - 2, k - 1 + d + 1, r, s, by omega, by omega, by omega, (by omega : s < p.length), ?_, ?_, ?_⟩ <;> omega
    -- positions before r+1 hold values ≤ r+1 (except nothing larger)
    have haval : ∀ d, r + 1 + d < n → p.getD (r + 1 + d) 0 = r + 2 + d := by
      intro d
      induction d with
      | zero =>
        intro h
        simp only [Nat.add_zero]
        have hlow0 := hafter (r + 1) (by omega) h
        have hb := hbd (r + 1) h
        have hlow : r + 2 ≤ p.getD (r + 1) 0 := by
          by_contra hcon
          have hv1 : k + 1 ≤ p.getD (r + 1) 0 := hlow0
          have hv2 : p.getD (r + 1) 0 ≤ r + 1 := by omega
          have hmv := hmval (p.getD (r + 1) 0 - (k + 1)) (by omega)
          have hpos : p.getD (k - 1 + (p.getD (r + 1) 0 - (k + 1))) 0 = p.getD (r + 1) 0 := by omega
          have := nd_getD p (perm_nodup hp) (k - 1 + (p.getD (r + 1) 0 - (k + 1))) (r + 1) (by omega) (by omega) hpos
          omega
        by_contra hne
        have hge : r + 3 ≤ p.getD (r + 1) 0 := by omega
        obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := r + 2) (by omega) (by omega)
        have hsgt : r + 1 < s := by
          rcases Nat.lt_or_ge (r + 1) s with h' | h'
          · exact h'
          · exfalso
            rcases Nat.eq_or_lt_of_le h' with he | hl
            · rw [he] at hsg; omega
            · -- s ≤ r
              by_cases hs0 : s = 0
              · rw [hs0] at hsg; omega
              · by_cases hsp : s ≤ k - 2
                · have := hpre s (by omega) (by omega); omega
                · by_cases hsr : s < r
                  · have := hmval (s - (k - 1)) (by omega)
                    rw [show k - 1 + (s - (k - 1)) = s by omega] at this
                    omega
                  · have : s = r := by omega
                    rw [this] at hsg; omega
        have := hmonoa (r + 1) s (by omega) hsgt hs
        omega
      | succ d ih =>
        intro h
        have hprev := ih (by omega)
        have hstep' := hmonoa (r + 1 + d) (r + 1 + d + 1) (by omega) (by omega) h
        have heq : p.getD (r + 1 + (d + 1)) 0 = p.getD (r + 1 + d + 1) 0 := by
          rw [show r + 1 + (d + 1) = r + 1 + d + 1 by omega]
        rw [heq]
        have hb := hbd (r + 1 + d + 1) (by omega)
        by_contra hne
        have hge : r + 2 + d + 2 ≤ p.getD (r + 1 + d + 1) 0 := by omega
        obtain ⟨s, hs, hsg⟩ := pos_of_value hp (x := r + 2 + d + 1) (by omega) (by omega)
        have hsgt : r + 1 + d + 1 < s := by
          rcases Nat.lt_or_ge (r + 1 + d + 1) s with h' | h'
          · exact h'
          · exfalso
            rcases Nat.eq_or_lt_of_le h' with he | hl
            · rw [he] at hsg; omega
            · rcases Nat.lt_or_ge r s with hrs | hsr
              · have hle : p.getD s 0 ≤ r + 2 + d := by
                  rcases Nat.eq_or_lt_of_le (show s ≤ r + 1 + d by omega) with he2 | hl2
                  · rw [he2]; omega
                  · have := hmonoa s (r + 1 + d) (by omega) hl2 (by omega); omega
                omega
              · by_cases hs0 : s = 0
                · rw [hs0] at hsg; omega
                · by_cases hsp : s ≤ k - 2
                  · have := hpre s (by omega) (by omega); omega
                  · by_cases hsr2 : s < r
                    · have := hmval (s - (k - 1)) (by omega)
                      rw [show k - 1 + (s - (k - 1)) = s by omega] at this
                      omega
                    · have : s = r := by omega
                      rw [this] at hsg; omega
        have := hmonoa (r + 1 + d + 1) s (by omega) hsgt hs
        omega
    refine ⟨k, r + 1, hk3, by omega, by omega, ?_⟩
    apply list_ext_getD
    · rw [hlen, G2_length n k (r + 1) hk3 (by omega) (by omega)]
    · intro t ht
      rw [hlen] at ht
      rw [G2_getD n k (r + 1) t hk3 (by omega) (by omega) ht]
      by_cases ht0 : t = 0
      · subst ht0
        rw [ite_eq_left rfl]
      · rw [ite_eq_right ht0]
        by_cases htp : t + 1 < k
        · rw [ite_eq_left htp]
          have := hpre t (by omega) (by omega)
          omega
        · rw [ite_eq_right htp]
          by_cases htm : t + 2 ≤ r + 1
          · rw [ite_eq_left htm]
            have := hmval (t - (k - 1)) (by omega)
            rw [show k - 1 + (t - (k - 1)) = t by omega] at this
            omega
          · rw [ite_eq_right htm]
            by_cases htr : t + 1 = r + 1
            · rw [ite_eq_left htr]
              have : t = r := by omega
              rw [this]; exact hrg
            · rw [ite_eq_right htr]
              have := haval (t - (r + 1)) (by omega)
              rw [show r + 1 + (t - (r + 1)) = t by omega] at this
              omega

theorem fam2_converse {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (hf : EggeFishburnEq40.isFishburn p)
    (h321 : ¬ EggeFishburnEq40.occurs [3, 2, 1] p)
    (h1423 : ¬ EggeFishburnEq40.occurs [1, 4, 2, 3] p)
    (h2143 : ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] p) :
    p = List.range' 1 n ∨ (∃ a, 1 ≤ a ∧ a + 1 ≤ n ∧ p = G1 n a (a + 1)) ∨
    ∃ k j, 3 ≤ k ∧ k ≤ j ∧ j ≤ n ∧ p = G2 n k j := by
  have hlen : p.length = n := perm_len hp
  by_cases hn : n = 0
  · left
    subst hn
    cases p with
    | nil => rfl
    | cons x xs => simp at hlen
  · have hone := ef_one_pos hp hf h321 (by omega)
    rcases hone with h0 | h1
    · rcases fam2_start1 hp hf h321 h1423 h2143 h0 with h | h
      · left; exact h
      · right; left; exact h
    · have hn2 : 2 ≤ n := by
        by_contra hc
        have : p.getD 1 0 = 0 := getD_zero_of_ge p 1 (by omega)
        omega
      rcases fam2_second hp hf h321 h1423 h2143 h1 hn2 with h | ⟨k, j, hk, hkj, hjn, h⟩
      · right; left
        exact ⟨1, by omega, by omega, h⟩
      · right; right
        exact ⟨k, j, hk, hkj, hjn, h⟩

/-! Identity facts -/
theorem rg_getD' (n t : ℕ) : (List.range' 1 n).getD t 0 = if t < n then t + 1 else 0 := by
  by_cases h : t < n
  · rw [ite_eq_left h, rg_getD 1 n t h]; omega
  · rw [ite_eq_right h]; exact getD_zero_of_ge _ _ (by simp; omega)

theorem id_fish (n : ℕ) : EggeFishburnEq40.isFishburn (List.range' 1 n) := by
  intro i j hij hj h
  simp only [List.length_range'] at hj
  rw [rg_getD' n i, rg_getD' n j, rg_getD' n (i + 1)] at h
  by_cases h1 : i < n <;> by_cases h2 : j < n <;> by_cases h3 : i + 1 < n <;>
    simp only [h1, h2, h3, ite_true, ite_false] at h <;> omega

theorem id_sorted (n : ℕ) (i j : ℕ) (hij : i < j) (hj : j < n) :
    (List.range' 1 n).getD i 0 < (List.range' 1 n).getD j 0 := by
  rw [rg_getD' n i, rg_getD' n j]
  by_cases h1 : i < n <;> by_cases h2 : j < n <;>
    simp only [h1, h2, ite_true, ite_false] <;> omega

theorem id_av321 (n : ℕ) : ¬ EggeFishburnEq40.occurs [3, 2, 1] (List.range' 1 n) := by
  rw [occ321_iff]; rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
  simp only [List.length_range'] at hk
  have := id_sorted n j k hjk hk
  omega

theorem id_av3142 (n : ℕ) : ¬ EggeFishburnEq40.occurs [3, 1, 4, 2] (List.range' 1 n) := by
  rw [occ3142_iff]; rintro ⟨i, j, k, l, hij, hjk, hkl, hl, _, h2, _⟩
  simp only [List.length_range'] at hl
  have := id_sorted n i j hij (by omega)
  omega

theorem id_av2143 (n : ℕ) : ¬ EggeFishburnEq40.occurs [2, 1, 4, 3] (List.range' 1 n) := by
  rw [occ2143_iff]; rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, _, _⟩
  simp only [List.length_range'] at hl
  have := id_sorted n i j hij (by omega)
  omega

theorem id_av1423 (n : ℕ) : ¬ EggeFishburnEq40.occurs [1, 4, 2, 3] (List.range' 1 n) := by
  rw [occ1423_iff]; rintro ⟨i, j, k, l, hij, hjk, hkl, hl, _, _, h3⟩
  simp only [List.length_range'] at hl
  have := id_sorted n j l (by omega) hl
  omega

theorem id_av3124 (n : ℕ) : ¬ EggeFishburnEq40.occurs [3, 1, 2, 4] (List.range' 1 n) := by
  rw [occ3124_iff]; rintro ⟨i, j, k, l, hij, hjk, hkl, hl, _, h2, _⟩
  simp only [List.length_range'] at hl
  have := id_sorted n i k (by omega) (by omega)
  omega

theorem id_av4123 (n : ℕ) : ¬ EggeFishburnEq40.occurs [4, 1, 2, 3] (List.range' 1 n) := by
  rw [occ4123_iff]; rintro ⟨i, j, k, l, hij, hjk, hkl, hl, _, _, h3⟩
  simp only [List.length_range'] at hl
  have := id_sorted n i l (by omega) hl
  omega

/-! Adjacent transposition avoidance for 1423 and 4123 -/
theorem G1_adj_av1423 (n a : ℕ) (ha : 1 ≤ a) (han : a + 1 ≤ n) :
    ¬ EggeFishburnEq40.occurs [1, 4, 2, 3] (G1 n a (a + 1)) := by
  rw [occ1423_iff]; rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  rw [G1_length n a (a + 1) ha (by omega) han] at hl
  have hi := G1_getD n a (a + 1) i ha (by omega) han (by omega)
  have hj := G1_getD n a (a + 1) j ha (by omega) han (by omega)
  have hk := G1_getD n a (a + 1) k ha (by omega) han (by omega)
  have hl' := G1_getD n a (a + 1) l ha (by omega) han hl
  rw [hi, hk] at h1
  rw [hk, hl'] at h2
  rw [hl', hj] at h3
  split_ifs at h1 h2 h3 <;> omega

theorem G1_adj_av4123 (n a : ℕ) (ha : 1 ≤ a) (han : a + 1 ≤ n) :
    ¬ EggeFishburnEq40.occurs [4, 1, 2, 3] (G1 n a (a + 1)) := by
  rw [occ4123_iff]; rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
  rw [G1_length n a (a + 1) ha (by omega) han] at hl
  have hi := G1_getD n a (a + 1) i ha (by omega) han (by omega)
  have hj := G1_getD n a (a + 1) j ha (by omega) han (by omega)
  have hk := G1_getD n a (a + 1) k ha (by omega) han (by omega)
  have hl' := G1_getD n a (a + 1) l ha (by omega) han hl
  rw [hj, hk] at h1
  rw [hk, hl'] at h2
  rw [hl', hi] at h3
  split_ifs at h1 h2 h3 <;> omega

/-! Pair finset of size n.choose 2 -/
def pairFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun ab => ab.1 < ab.2)

theorem mem_pairFinset {n a b : ℕ} :
    (a, b) ∈ pairFinset n ↔ 1 ≤ a ∧ a < b ∧ b ≤ n := by
  simp only [pairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

theorem pairFinset_card (n : ℕ) : (pairFinset n).card = n.choose 2 := by
  induction n with
  | zero =>
    have h0 : pairFinset 0 = ∅ := by
      ext ⟨a, b⟩
      simp only [mem_pairFinset, Finset.notMem_empty, iff_false]
      omega
    rw [h0]; rfl
  | succ m ih =>
    have hEq : pairFinset (m + 1) =
        pairFinset m ∪ (Finset.Icc 1 m).image (fun a => (a, m + 1)) := by
      ext ⟨a, b⟩
      simp only [mem_pairFinset, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases hb : b = m + 1
        · right; exact ⟨a, ⟨h1, by omega⟩, rfl, hb.symm⟩
        · left; exact ⟨h1, h2, by omega⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨a', ⟨h1, h2⟩, rfl, rfl⟩)
        · exact ⟨h1, h2, by omega⟩
        · exact ⟨h1, by omega, le_rfl⟩
    have hdisj : Disjoint (pairFinset m) ((Finset.Icc 1 m).image (fun a => (a, m + 1))) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rw [mem_pairFinset] at h1
      simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq] at h2
      rcases h2 with ⟨_, _, _, hb⟩
      omega
    rw [hEq, Finset.card_union_of_disjoint hdisj, ih]
    have himg : ((Finset.Icc 1 m).image (fun a => (a, m + 1))).card = m := by
      rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
      simp
    rw [himg, show (m + 1).choose 2 = m.choose 1 + m.choose 2 from Nat.choose_succ_succ m 1,
        Nat.choose_one_right]
    omega

/-! Generic counting helper from a bijection with {id} ∪ pairFinset n -/
theorem card_avoiders_of_bij (n : ℕ) (pats : List (List ℕ)) (f : ℕ → ℕ → List ℕ)
    (hid : List.range' 1 n ∈ EggeFishburnEq40.avoiders n pats)
    (hf : ∀ a b, 1 ≤ a → a < b → b ≤ n → f a b ∈ EggeFishburnEq40.avoiders n pats)
    (hconv : ∀ p ∈ EggeFishburnEq40.avoiders n pats,
      p = List.range' 1 n ∨ ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ p = f a b)
    (hne : ∀ a b, 1 ≤ a → a < b → b ≤ n → f a b ≠ List.range' 1 n)
    (hinj : ∀ a₁ b₁ a₂ b₂, 1 ≤ a₁ → a₁ < b₁ → b₁ ≤ n → 1 ≤ a₂ → a₂ < b₂ → b₂ ≤ n →
      f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    (EggeFishburnEq40.avoiders n pats).ncard = n.choose 2 + 1 := by
  let S : Finset (List ℕ) := (pairFinset n).image (fun ab => f ab.1 ab.2)
  let T : Finset (List ℕ) := insert (List.range' 1 n) S
  have hSet : EggeFishburnEq40.avoiders n pats = (T : Set (List ℕ)) := by
    ext p
    simp only [T, S, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe, Prod.exists, mem_pairFinset]
    constructor
    · intro hp
      rcases hconv p hp with rfl | ⟨a, b, ha, hab, hbn, rfl⟩
      · left; rfl
      · right; exact ⟨a, b, ⟨ha, hab, hbn⟩, rfl⟩
    · rintro (rfl | ⟨a, b, ⟨ha, hab, hbn⟩, rfl⟩)
      · exact hid
      · exact hf a b ha hab hbn
  rw [hSet, Set.ncard_coe_finset]
  have hnotmem : List.range' 1 n ∉ S := by
    simp only [S, Finset.mem_image, Prod.exists, mem_pairFinset, not_exists, not_and]
    intro a b ⟨ha, hab, hbn⟩ h
    exact hne a b ha hab hbn h
  rw [Finset.card_insert_of_notMem hnotmem]
  have hS : S.card = (pairFinset n).card := by
    apply Finset.card_image_of_injOn
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    rw [Finset.mem_coe, mem_pairFinset] at h1 h2
    have ⟨ha, hb⟩ := hinj a₁ b₁ a₂ b₂ h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 heq
    exact Prod.ext ha hb
  rw [hS, pairFinset_card]

/-! Distinctness and injectivity for G1 -/
theorem G1_ne_id (n a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbn : b ≤ n) :
    G1 n a b ≠ List.range' 1 n := by
  intro h
  have hg := congrArg (fun l => l.getD (a - 1) 0) h
  rw [G1_getD n a b (a - 1) ha (by omega) hbn (by omega), rg_getD' n (a - 1)] at hg
  split_ifs at hg <;> omega

theorem G1_inj (n a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ n)
    (ha₂ : 1 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ n)
    (h : G1 n a₁ b₁ = G1 n a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have haeq : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · have hg := congrArg (fun l => l.getD (a₁ - 1) 0) h
      rw [G1_getD n a₁ b₁ (a₁ - 1) ha₁ (by omega) hb₁ (by omega),
          G1_getD n a₂ b₂ (a₁ - 1) ha₂ (by omega) hb₂ (by omega)] at hg
      split_ifs at hg <;> omega
    · exact heq
    · have hg := congrArg (fun l => l.getD (a₂ - 1) 0) h
      rw [G1_getD n a₁ b₁ (a₂ - 1) ha₁ (by omega) hb₁ (by omega),
          G1_getD n a₂ b₂ (a₂ - 1) ha₂ (by omega) hb₂ (by omega)] at hg
      split_ifs at hg <;> omega
  subst haeq
  have hg := congrArg (fun l => l.getD (a₁ - 1) 0) h
  rw [G1_getD n a₁ b₁ (a₁ - 1) ha₁ (by omega) hb₁ (by omega),
      G1_getD n a₁ b₂ (a₁ - 1) ha₁ (by omega) hb₂ (by omega)] at hg
  split_ifs at hg <;> exact ⟨rfl, by omega⟩

/-! Distinctness and injectivity for G3 -/
theorem G3_ne_id (n a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbn : b ≤ n) :
    G3 n a b ≠ List.range' 1 n := by
  intro h
  have hg := congrArg (fun l => l.getD (a - 1) 0) h
  rw [G3_getD n a b (a - 1) ha (by omega) hbn (by omega), rg_getD' n (a - 1)] at hg
  split_ifs at hg <;> omega

theorem G3_inj (n a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ n)
    (ha₂ : 1 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ n)
    (h : G3 n a₁ b₁ = G3 n a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have haeq : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · have hg := congrArg (fun l => l.getD (a₁ - 1) 0) h
      rw [G3_getD n a₁ b₁ (a₁ - 1) ha₁ (by omega) hb₁ (by omega),
          G3_getD n a₂ b₂ (a₁ - 1) ha₂ (by omega) hb₂ (by omega)] at hg
      split_ifs at hg <;> omega
    · exact heq
    · have hg := congrArg (fun l => l.getD (a₂ - 1) 0) h
      rw [G3_getD n a₁ b₁ (a₂ - 1) ha₁ (by omega) hb₁ (by omega),
          G3_getD n a₂ b₂ (a₂ - 1) ha₂ (by omega) hb₂ (by omega)] at hg
      split_ifs at hg <;> omega
  subst haeq
  have hg := congrArg (fun l => l.getD (a₁ - 1) 0) h
  rw [G3_getD n a₁ b₁ (a₁ - 1) ha₁ (by omega) hb₁ (by omega),
      G3_getD n a₁ b₂ (a₁ - 1) ha₁ (by omega) hb₂ (by omega)] at hg
  split_ifs at hg <;> exact ⟨rfl, by omega⟩

/-! Distinctness and injectivity for Family 2 map -/
def fam2Map (n a b : ℕ) : List ℕ :=
  if b = a + 1 then G1 n a (a + 1) else G2 n (a + 2) b

theorem G2_ne_id (n k j : ℕ) (hk : 3 ≤ k) (hkj : k ≤ j) (hjn : j ≤ n) :
    G2 n k j ≠ List.range' 1 n := by
  intro h
  have hg := congrArg (fun l => l.getD 0 0) h
  rw [G2_getD n k j 0 hk hkj hjn (by omega), rg_getD' n 0] at hg
  split_ifs at hg <;> omega

theorem G1_adj_ne_G2 (n a k j : ℕ) (ha : 1 ≤ a) (han : a + 1 ≤ n)
    (hk : 3 ≤ k) (hkj : k ≤ j) (hjn : j ≤ n) :
    G1 n a (a + 1) ≠ G2 n k j := by
  intro h
  have hg := congrArg (fun l => l.getD 0 0) h
  rw [G1_getD n a (a + 1) 0 ha (by omega) han (by omega),
      G2_getD n k j 0 hk hkj hjn (by omega)] at hg
  split_ifs at hg <;> omega

theorem G2_inj (n k₁ j₁ k₂ j₂ : ℕ)
    (hk₁ : 3 ≤ k₁) (hkj₁ : k₁ ≤ j₁) (hj₁ : j₁ ≤ n)
    (hk₂ : 3 ≤ k₂) (hkj₂ : k₂ ≤ j₂) (hj₂ : j₂ ≤ n)
    (h : G2 n k₁ j₁ = G2 n k₂ j₂) : k₁ = k₂ ∧ j₁ = j₂ := by
  have hkeq : k₁ = k₂ := by
    have hg := congrArg (fun l => l.getD 0 0) h
    rw [G2_getD n k₁ j₁ 0 hk₁ hkj₁ hj₁ (by omega),
        G2_getD n k₂ j₂ 0 hk₂ hkj₂ hj₂ (by omega)] at hg
    simpa using hg
  subst hkeq
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · have hg := congrArg (fun l => l.getD (j₁ - 1) 0) h
    rw [G2_getD n k₁ j₁ (j₁ - 1) hk₁ hkj₁ hj₁ (by omega),
        G2_getD n k₁ j₂ (j₁ - 1) hk₁ hkj₂ hj₂ (by omega)] at hg
    split_ifs at hg <;> omega
  · exact heq
  · have hg := congrArg (fun l => l.getD (j₂ - 1) 0) h
    rw [G2_getD n k₁ j₁ (j₂ - 1) hk₁ hkj₁ hj₁ (by omega),
        G2_getD n k₁ j₂ (j₂ - 1) hk₁ hkj₂ hj₂ (by omega)] at hg
    split_ifs at hg <;> omega

theorem fam2Map_inj (n a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ n)
    (ha₂ : 1 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ n)
    (h : fam2Map n a₁ b₁ = fam2Map n a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  unfold fam2Map at h
  by_cases h1 : b₁ = a₁ + 1 <;> by_cases h2 : b₂ = a₂ + 1
  · rw [ite_eq_left h1, ite_eq_left h2] at h
    have ⟨ha, _⟩ := G1_inj n a₁ (a₁ + 1) a₂ (a₂ + 1) ha₁ (by omega) (by omega) ha₂ (by omega) (by omega) h
    exact ⟨ha, by omega⟩
  · rw [ite_eq_left h1, ite_eq_right h2] at h
    exact False.elim (G1_adj_ne_G2 n a₁ (a₂ + 2) b₂ ha₁ (by omega) (by omega) (by omega) hb₂ h)
  · rw [ite_eq_right h1, ite_eq_left h2] at h
    exact False.elim (G1_adj_ne_G2 n a₂ (a₁ + 2) b₁ ha₂ (by omega) (by omega) (by omega) hb₁ h.symm)
  · rw [ite_eq_right h1, ite_eq_right h2] at h
    have ⟨hk, hj⟩ := G2_inj n (a₁ + 2) b₁ (a₂ + 2) b₂ (by omega) (by omega) hb₁ (by omega) (by omega) hb₂ h
    exact ⟨by omega, hj⟩

/-! Distinctness and injectivity for Family 4 map -/
def fam4Map (n a b : ℕ) : List ℕ :=
  if b = a + 1 then G1 n a (a + 1) else G4 n a b

theorem G4_ne_id (n a j : ℕ) (ha : 1 ≤ a) (haj : a + 2 ≤ j) (hjn : j ≤ n) :
    G4 n a j ≠ List.range' 1 n := by
  intro h
  have hg := congrArg (fun l => l.getD (a - 1) 0) h
  rw [G4_getD n a j (a - 1) ha haj hjn (by omega), rg_getD' n (a - 1)] at hg
  split_ifs at hg <;> omega

theorem G1_adj_ne_G4 (n a₁ a₂ j : ℕ) (ha₁ : 1 ≤ a₁) (han₁ : a₁ + 1 ≤ n)
    (ha₂ : 1 ≤ a₂) (haj : a₂ + 2 ≤ j) (hjn : j ≤ n) :
    G1 n a₁ (a₁ + 1) ≠ G4 n a₂ j := by
  intro h
  rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
  · have hg := congrArg (fun l => l.getD (a₁ - 1) 0) h
    rw [G1_getD n a₁ (a₁ + 1) (a₁ - 1) ha₁ (by omega) han₁ (by omega),
        G4_getD n a₂ j (a₁ - 1) ha₂ haj hjn (by omega)] at hg
    split_ifs at hg <;> omega
  · subst heq
    have hg := congrArg (fun l => l.getD (a₁ - 1) 0) h
    rw [G1_getD n a₁ (a₁ + 1) (a₁ - 1) ha₁ (by omega) han₁ (by omega),
        G4_getD n a₁ j (a₁ - 1) ha₁ haj hjn (by omega)] at hg
    split_ifs at hg <;> omega
  · have hg := congrArg (fun l => l.getD (a₂ - 1) 0) h
    rw [G1_getD n a₁ (a₁ + 1) (a₂ - 1) ha₁ (by omega) han₁ (by omega),
        G4_getD n a₂ j (a₂ - 1) ha₂ haj hjn (by omega)] at hg
    split_ifs at hg <;> omega

theorem G4_inj (n a₁ j₁ a₂ j₂ : ℕ)
    (ha₁ : 1 ≤ a₁) (haj₁ : a₁ + 2 ≤ j₁) (hj₁ : j₁ ≤ n)
    (ha₂ : 1 ≤ a₂) (haj₂ : a₂ + 2 ≤ j₂) (hj₂ : j₂ ≤ n)
    (h : G4 n a₁ j₁ = G4 n a₂ j₂) : a₁ = a₂ ∧ j₁ = j₂ := by
  have haeq : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · have hg := congrArg (fun l => l.getD (a₁ - 1) 0) h
      rw [G4_getD n a₁ j₁ (a₁ - 1) ha₁ haj₁ hj₁ (by omega),
          G4_getD n a₂ j₂ (a₁ - 1) ha₂ haj₂ hj₂ (by omega)] at hg
      split_ifs at hg <;> omega
    · exact heq
    · have hg := congrArg (fun l => l.getD (a₂ - 1) 0) h
      rw [G4_getD n a₁ j₁ (a₂ - 1) ha₁ haj₁ hj₁ (by omega),
          G4_getD n a₂ j₂ (a₂ - 1) ha₂ haj₂ hj₂ (by omega)] at hg
      split_ifs at hg <;> omega
  subst haeq
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · have hg := congrArg (fun l => l.getD (j₁ - 1) 0) h
    rw [G4_getD n a₁ j₁ (j₁ - 1) ha₁ haj₁ hj₁ (by omega),
        G4_getD n a₁ j₂ (j₁ - 1) ha₁ haj₂ hj₂ (by omega)] at hg
    split_ifs at hg <;> omega
  · exact heq
  · have hg := congrArg (fun l => l.getD (j₂ - 1) 0) h
    rw [G4_getD n a₁ j₁ (j₂ - 1) ha₁ haj₁ hj₁ (by omega),
        G4_getD n a₁ j₂ (j₂ - 1) ha₁ haj₂ hj₂ (by omega)] at hg
    split_ifs at hg <;> omega

theorem fam4Map_inj (n a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ n)
    (ha₂ : 1 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ n)
    (h : fam4Map n a₁ b₁ = fam4Map n a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  unfold fam4Map at h
  by_cases h1 : b₁ = a₁ + 1 <;> by_cases h2 : b₂ = a₂ + 1
  · rw [ite_eq_left h1, ite_eq_left h2] at h
    have ⟨ha, _⟩ := G1_inj n a₁ (a₁ + 1) a₂ (a₂ + 1) ha₁ (by omega) (by omega) ha₂ (by omega) (by omega) h
    exact ⟨ha, by omega⟩
  · rw [ite_eq_left h1, ite_eq_right h2] at h
    exact False.elim (G1_adj_ne_G4 n a₁ a₂ b₂ ha₁ (by omega) ha₂ (by omega) hb₂ h)
  · rw [ite_eq_right h1, ite_eq_left h2] at h
    exact False.elim (G1_adj_ne_G4 n a₂ a₁ b₁ ha₂ (by omega) ha₁ (by omega) hb₁ h.symm)
  · rw [ite_eq_right h1, ite_eq_right h2] at h
    exact G4_inj n a₁ b₁ a₂ b₂ ha₁ (by omega) hb₁ ha₂ (by omega) hb₂ h

/-! Final cardinality theorems for the four families -/
theorem fam1_count (n : ℕ) :
    (EggeFishburnEq40.avoiders n [[3, 2, 1], [3, 1, 4, 2], [2, 1, 4, 3]]).ncard = n.choose 2 + 1 := by
  apply card_avoiders_of_bij n [[3, 2, 1], [3, 1, 4, 2], [2, 1, 4, 3]] (G1 n)
  · refine ⟨List.Perm.refl _, id_fish n, ?_⟩
    intro pat hpat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl
    · exact id_av321 n
    · exact id_av3142 n
    · exact id_av2143 n
  · intro a b ha hab hbn
    refine ⟨G1_perm n a b ha (by omega) hbn, G1_fish n a b ha (by omega) hbn, ?_⟩
    intro pat hpat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl
    · exact G1_av321 n a b ha (by omega) hbn
    · exact G1_av3142 n a b ha (by omega) hbn
    · exact G1_av2143 n a b ha (by omega) hbn
  · rintro p ⟨hp, hf, hav⟩
    exact fam1_converse n p hp hf
      (hav [3, 2, 1] (by simp)) (hav [3, 1, 4, 2] (by simp)) (hav [2, 1, 4, 3] (by simp))
  · exact G1_ne_id n
  · exact G1_inj n

theorem fam2_count (n : ℕ) :
    (EggeFishburnEq40.avoiders n [[3, 2, 1], [1, 4, 2, 3], [2, 1, 4, 3]]).ncard = n.choose 2 + 1 := by
  apply card_avoiders_of_bij n [[3, 2, 1], [1, 4, 2, 3], [2, 1, 4, 3]] (fam2Map n)
  · refine ⟨List.Perm.refl _, id_fish n, ?_⟩
    intro pat hpat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl
    · exact id_av321 n
    · exact id_av1423 n
    · exact id_av2143 n
  · intro a b ha hab hbn
    unfold fam2Map
    by_cases h : b = a + 1
    · rw [ite_eq_left h]
      refine ⟨G1_perm n a (a + 1) ha (by omega) (by omega),
              G1_fish n a (a + 1) ha (by omega) (by omega), ?_⟩
      intro pat hpat
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat
      rcases hpat with rfl | rfl | rfl
      · exact G1_av321 n a (a + 1) ha (by omega) (by omega)
      · exact G1_adj_av1423 n a ha (by omega)
      · exact G1_av2143 n a (a + 1) ha (by omega) (by omega)
    · rw [ite_eq_right h]
      refine ⟨G2_perm n (a + 2) b (by omega) (by omega) hbn,
              G2_fish n (a + 2) b (by omega) (by omega) hbn, ?_⟩
      intro pat hpat
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat
      rcases hpat with rfl | rfl | rfl
      · exact G2_av321 n (a + 2) b (by omega) (by omega) hbn
      · exact G2_av1423 n (a + 2) b (by omega) (by omega) hbn
      · exact G2_av2143 n (a + 2) b (by omega) (by omega) hbn
  · rintro p ⟨hp, hf, hav⟩
    rcases fam2_converse hp hf
      (hav [3, 2, 1] (by simp)) (hav [1, 4, 2, 3] (by simp)) (hav [2, 1, 4, 3] (by simp)) with
      rfl | ⟨a, ha, han, rfl⟩ | ⟨k, j, hk, hkj, hjn, rfl⟩
    · left; rfl
    · right; exact ⟨a, a + 1, ha, by omega, han, by simp [fam2Map]⟩
    · right
      refine ⟨k - 2, j, by omega, by omega, hjn, ?_⟩
      unfold fam2Map
      rw [ite_eq_right (by omega)]
      have hk2 : k - 2 + 2 = k := by omega
      rw [hk2]
  · intro a b ha hab hbn
    unfold fam2Map
    by_cases h : b = a + 1
    · rw [ite_eq_left h]; exact G1_ne_id n a (a + 1) ha (by omega) (by omega)
    · rw [ite_eq_right h]; exact G2_ne_id n (a + 2) b (by omega) (by omega) hbn
  · exact fam2Map_inj n

theorem fam3_count (n : ℕ) :
    (EggeFishburnEq40.avoiders n [[3, 2, 1], [2, 1, 4, 3], [3, 1, 2, 4]]).ncard = n.choose 2 + 1 := by
  apply card_avoiders_of_bij n [[3, 2, 1], [2, 1, 4, 3], [3, 1, 2, 4]] (G3 n)
  · refine ⟨List.Perm.refl _, id_fish n, ?_⟩
    intro pat hpat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl
    · exact id_av321 n
    · exact id_av2143 n
    · exact id_av3124 n
  · intro a b ha hab hbn
    refine ⟨G3_perm n a b ha (by omega) hbn, G3_fish n a b ha (by omega) hbn, ?_⟩
    intro pat hpat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl
    · exact G3_av321 n a b ha (by omega) hbn
    · exact G3_av2143 n a b ha (by omega) hbn
    · exact G3_av3124 n a b ha (by omega) hbn
  · rintro p ⟨hp, hf, hav⟩
    exact fam3_converse n p hp hf
      (hav [3, 2, 1] (by simp)) (hav [2, 1, 4, 3] (by simp)) (hav [3, 1, 2, 4] (by simp))
  · exact G3_ne_id n
  · exact G3_inj n

theorem fam4_count (n : ℕ) :
    (EggeFishburnEq40.avoiders n [[3, 2, 1], [2, 1, 4, 3], [4, 1, 2, 3]]).ncard = n.choose 2 + 1 := by
  apply card_avoiders_of_bij n [[3, 2, 1], [2, 1, 4, 3], [4, 1, 2, 3]] (fam4Map n)
  · refine ⟨List.Perm.refl _, id_fish n, ?_⟩
    intro pat hpat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl
    · exact id_av321 n
    · exact id_av2143 n
    · exact id_av4123 n
  · intro a b ha hab hbn
    unfold fam4Map
    by_cases h : b = a + 1
    · rw [ite_eq_left h]
      refine ⟨G1_perm n a (a + 1) ha (by omega) (by omega),
              G1_fish n a (a + 1) ha (by omega) (by omega), ?_⟩
      intro pat hpat
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat
      rcases hpat with rfl | rfl | rfl
      · exact G1_av321 n a (a + 1) ha (by omega) (by omega)
      · exact G1_av2143 n a (a + 1) ha (by omega) (by omega)
      · exact G1_adj_av4123 n a ha (by omega)
    · rw [ite_eq_right h]
      refine ⟨G4_perm n a b ha (by omega) hbn,
              G4_fish n a b ha (by omega) hbn, ?_⟩
      intro pat hpat
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat
      rcases hpat with rfl | rfl | rfl
      · exact G4_av321 n a b ha (by omega) hbn
      · exact G4_av2143 n a b ha (by omega) hbn
      · exact G4_av4123 n a b ha (by omega) hbn
  · rintro p ⟨hp, hf, hav⟩
    rcases fam4_converse n p hp hf
      (hav [3, 2, 1] (by simp)) (hav [2, 1, 4, 3] (by simp)) (hav [4, 1, 2, 3] (by simp)) with
      rfl | ⟨a, ha, han, rfl⟩ | ⟨a, j, ha, haj, hjn, rfl⟩
    · left; rfl
    · right; exact ⟨a, a + 1, ha, by omega, han, by simp [fam4Map]⟩
    · right; exact ⟨a, j, ha, by omega, hjn, by unfold fam4Map; rw [ite_eq_right (by omega)]⟩
  · intro a b ha hab hbn
    unfold fam4Map
    by_cases h : b = a + 1
    · rw [ite_eq_left h]; exact G1_ne_id n a (a + 1) ha (by omega) (by omega)
    · rw [ite_eq_right h]; exact G4_ne_id n a b ha (by omega) hbn
  · exact fam4Map_inj n

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  exact ⟨fam1_count n, fam2_count n, fam3_count n, fam4_count n⟩
