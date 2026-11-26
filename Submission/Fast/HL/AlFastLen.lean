import Submission.Fast.HL.AlFastLoop

/-!
# Fast alias output: sizes and sets of the split lists

* `lsA_len_sub`: `|lsA Mm a1 b1 N| ≤ b1 - a1` (the non-`M` indices have distinct counts `nmC`).
* `lsB_len_sub`: `|lsB (M) b1 b2 n| ≤ |M| + (b2 - b1)`.
* `setL`, `setR`: the two halves of each side together give `balSel` and `Rset`.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

theorem nmC_mono (Mm : ℕ) {i j : ℕ} (h : i ≤ j) : nmC Mm i ≤ nmC Mm j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_refl _
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := ih (by omega); rw [nmC_succ]; split_ifs <;> omega
    · have : i = j + 1 := by omega
      subst this; exact le_refl _

theorem nmC_lt (Mm : ℕ) {i j : ℕ} (h : i < j) (hi : Mm.testBit i = false) : nmC Mm i < nmC Mm j := by
  have e := nmC_succ Mm i
  rw [hi] at e; simp at e
  have := nmC_mono Mm (show i + 1 ≤ j by omega)
  omega

theorem lsA_len_sub (Mm a1 b1 N : ℕ) : (lsA Mm a1 b1 N).length ≤ b1 - a1 := by
  have hnd : ((lsA Mm a1 b1 N).map (nmC Mm)).Nodup := by
    refine (lsA_nodup Mm a1 b1 N).map_on ?_
    intro x hx y hy hxy
    rw [mem_lsA] at hx hy
    rcases Nat.lt_trichotomy x y with h | h | h
    · have := nmC_lt Mm h hx.2.1; omega
    · exact h
    · have := nmC_lt Mm h hy.2.1; omega
  have hsub : (lsA Mm a1 b1 N).map (nmC Mm) ⊆ List.range' a1 (b1 - a1) := by
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    rw [mem_lsA] at hx
    rw [List.mem_range']; refine ⟨nmC Mm x - a1, by omega, by omega⟩
  have := (hnd.subperm hsub).length_le
  simpa using this

theorem length_filter_or_le (l : List ℕ) (p q : ℕ → Bool) :
    (l.filter fun x => p x || q x).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp <;> omega

theorem cnt_M {n : ℕ} (M : Finset (Fin n)) :
    ((List.range n).filter fun j => (finsetToMask M).testBit j).length = M.card := by
  rw [← card_gset n _ (fun g hg => List.mem_range.mp (List.mem_of_mem_filter hg)) (List.nodup_range.filter _)]
  congr 1; ext i
  simp only [gset, mem_filter, mem_univ, true_and, List.mem_filter, List.mem_range, i.isLt]
  rw [tb_mask]

theorem lsB_len_sub {n : ℕ} (M : Finset (Fin n)) (b1 b2 : ℕ) :
    (lsB (finsetToMask M) b1 b2 n).length ≤ M.card + (b2 - b1) := by
  have e : lsB (finsetToMask M) b1 b2 n = (List.range n).filter fun j =>
      (finsetToMask M).testBit j || ((!(finsetToMask M).testBit j) && decide (b1 ≤ nmC (finsetToMask M) j) &&
        decide (nmC (finsetToMask M) j < b2)) := by
    unfold lsB; apply List.filter_congr; intro x _
    cases (finsetToMask M).testBit x <;> simp
  rw [e]
  refine (length_filter_or_le _ _ _).trans ?_
  rw [cnt_M]
  have := lsA_len_sub (finsetToMask M) b1 b2 n
  unfold lsA at this
  omega

theorem mem_gset_lsA {n : ℕ} (M : Finset (Fin n)) (a1 b1 : ℕ) (i : Fin n) :
    i ∈ gset n (lsA (finsetToMask M) a1 b1 n) ↔ i ∉ M ∧ a1 ≤ nmC (finsetToMask M) i ∧ nmC (finsetToMask M) i < b1 := by
  simp only [gset, mem_filter, mem_univ, true_and, mem_lsA, i.isLt]
  have := tb_mask M i
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun h => by rw [this.mpr h] at h1; exact absurd h1 (by decide), h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by cases h : (finsetToMask M).testBit i; rfl; exact absurd (this.mp h) h1, h2, h3⟩

theorem mem_gset_lsB {n : ℕ} (M : Finset (Fin n)) (b1 b2 : ℕ) (i : Fin n) :
    i ∈ gset n (lsB (finsetToMask M) b1 b2 n) ↔ i ∈ M ∨ (b1 ≤ nmC (finsetToMask M) i ∧ nmC (finsetToMask M) i < b2) := by
  simp only [gset, mem_filter, mem_univ, true_and, mem_lsB, i.isLt, true_and, tb_mask]

theorem setL {n : ℕ} (m h : ℕ) (M : Finset (Fin n)) (k b1 : ℕ) (hb : b1 ≤ bal n m h k) :
    gset n (lsA (finsetToMask M) 0 b1 n) ∪ (gset n (lsB (finsetToMask M) b1 (bal n m h k) n) \ M) =
      balSel n m h M k := by
  ext i
  simp only [mem_union, mem_sdiff, mem_gset_lsA, mem_gset_lsB, balSel, mem_firstL_iff]
  constructor
  · rintro (⟨h1, -, h3⟩ | ⟨h1 | h1, h2⟩)
    · exact ⟨h1, by omega⟩
    · exact absurd h1 h2
    · exact ⟨h2, h1.2⟩
  · rintro ⟨h1, h2⟩
    by_cases h3 : nmC (finsetToMask M) i < b1
    · exact Or.inl ⟨h1, Nat.zero_le _, h3⟩
    · exact Or.inr ⟨Or.inr ⟨by omega, h2⟩, h1⟩

theorem setR {n : ℕ} (m h : ℕ) (M : Finset (Fin n)) (k b1 : ℕ) (hb : bal n m h k ≤ b1) :
    gset n (lsA (finsetToMask M) (bal n m h k) b1 n) ∪ (gset n (lsB (finsetToMask M) b1 n n) \ M) =
      Rset (balSel n m h) M k := by
  ext i
  have hi : nmC (finsetToMask M) i < n := lt_of_le_of_lt (nmC_le _ _) i.isLt
  simp only [mem_union, mem_sdiff, mem_gset_lsA, mem_gset_lsB, Rset, balSel, mem_firstL_iff, mem_compl]
  constructor
  · rintro (⟨h1, h2, -⟩ | ⟨h1 | h1, h2⟩)
    · exact ⟨h1, fun h' => by omega⟩
    · exact absurd h1 h2
    · exact ⟨h2, fun h' => by omega⟩
  · rintro ⟨h1, h2⟩
    have h2' : bal n m h k ≤ nmC (finsetToMask M) i := by
      by_contra h3; exact h2 ⟨h1, by omega⟩
    by_cases h3 : nmC (finsetToMask M) i < b1
    · exact Or.inl ⟨h1, h2', h3⟩
    · exact Or.inr ⟨Or.inr ⟨by omega, hi⟩, h1⟩

end SS.Fast.Impl.HL
