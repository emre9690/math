import Submission.Fast.Prob.Subset

/-!
# Facts for the subset picker on the machine: `bitsFor` by doubling, `nth` by a counting scan
-/

open Finset

namespace SS.Fast

theorem bitsFor_eq (c L : ℕ) (hL : 1 ≤ L) (hc : c ≤ 2 ^ L) (hlo : L = 1 ∨ 2 ^ (L - 1) < c) : bitsFor c = L := by
  unfold bitsFor
  by_cases h1 : c ≤ 2
  · have : (c - 1).log2 = 0 := by
      rcases Nat.lt_or_ge (c - 1) 1 with h | h
      · rw [show c - 1 = 0 by omega]; rfl
      · rw [show c - 1 = 1 by omega]; rfl
    rw [this]
    rcases hlo with h | h
    · omega
    · by_cases hL1 : L = 1
      · omega
      · have : 2 ≤ 2 ^ (L - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  · have hc1 : c - 1 ≠ 0 := by omega
    have : (c - 1).log2 = L - 1 := by
      rw [Nat.log2_eq_iff hc1]
      rcases hlo with h | h
      · subst h; simp at hc ⊢; omega
      · rw [show L - 1 + 1 = L by omega]; omega
    omega

theorem filter_range_add (p : ℕ → Bool) (a b : ℕ) :
    (List.range (a + b)).filter p = (List.range a).filter p ++ ((List.range b).map (a + ·)).filter p := by
  rw [List.range_add, List.filter_append]

theorem elems_eq_filter (G : Finset ℕ) (n : ℕ) (hG : ∀ x ∈ G, x < n) :
    elems G = (List.range n).filter fun x => decide (x ∈ G) := by
  unfold elems
  by_cases hne : G.Nonempty
  · have hs : G.sup id < n := by
      obtain ⟨y, hy, hye⟩ := Finset.exists_mem_eq_sup G hne id
      rw [hye]; exact hG y hy
    conv_rhs => rw [show n = (G.sup id + 1) + (n - (G.sup id + 1)) by omega,
      filter_range_add _ (G.sup id + 1) (n - (G.sup id + 1))]
    have : ((List.range (n - (G.sup id + 1))).map ((G.sup id + 1) + ·)).filter (fun x => decide (x ∈ G)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨y, _, rfl⟩ := hx
      simp only [decide_eq_true_eq]
      intro hm
      have : G.sup id + 1 + y ≤ G.sup id := le_sup (f := id) hm
      omega
    rw [this, List.append_nil]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

theorem getD_filter_range (p : ℕ → Bool) (n x : ℕ) (hx : x < n) (hp : p x = true) :
    ((List.range n).filter p).getD ((List.range x).filter p).length 0 = x := by
  rw [show n = x + (1 + (n - x - 1)) by omega, filter_range_add, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_refl _), Nat.sub_self, List.range_add]
  simp [hp]

theorem length_filter_range_succ (p : ℕ → Bool) (x : ℕ) :
    ((List.range (x + 1)).filter p).length = ((List.range x).filter p).length + if p x then 1 else 0 := by
  rw [List.range_succ, List.filter_append]
  by_cases h : p x <;> simp [h]

theorem length_filter_range_mem (G : Finset ℕ) (n : ℕ) (hG : ∀ x ∈ G, x < n) :
    ((List.range n).filter fun x => decide (x ∈ G)).length = G.card := by
  rw [← elems_eq_filter G n hG, length_elems]

/-- The scan's answer is `nth G d`. -/
theorem nth_eq_scan (G : Finset ℕ) (n x : ℕ) (hG : ∀ y ∈ G, y < n) (hx : x ∈ G) :
    nth G ((List.range x).filter fun y => decide (y ∈ G)).length = x := by
  unfold nth
  rw [elems_eq_filter G n hG]
  exact getD_filter_range _ n x (hG x hx) (by simpa using hx)

end SS.Fast
