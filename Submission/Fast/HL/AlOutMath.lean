import Submission.Fast.HL.AlMathGen

/-!
# List models for the alias trial's output routine

* `glL Mm b N` / `grL Mm b N`: the index lists (in increasing order) of `M ∪ L` and `M ∪ R`, where `L` holds the
  first `b` indices outside `M` and `R` the rest. `gset_glL`, `gset_grL`: they list `balSel ∪ M` and `Rset ∪ M`.
* `enP`: the machine's test on an enumerated mask; `mem_enum`: the filtered enumeration is `maskL`.
* `abs_wM_le`: `|wM F f x| ≤ Σ |f i|`.
-/

open Finset

namespace SS.Fast

/-- The number of indices below `j` outside the mask `Mm`. -/
def nmC (Mm j : ℕ) : ℕ := ((List.range j).filter fun i => !Mm.testBit i).length

def glL (Mm b N : ℕ) : List ℕ := (List.range N).filter fun j => Mm.testBit j || decide (nmC Mm j < b)
def grL (Mm b N : ℕ) : List ℕ := (List.range N).filter fun j => Mm.testBit j || decide (b ≤ nmC Mm j)

theorem nmC_succ (Mm j : ℕ) : nmC Mm (j + 1) = nmC Mm j + (if Mm.testBit j then 0 else 1) := by
  unfold nmC; rw [List.range_succ, List.filter_append]; cases h : Mm.testBit j <;> simp [h]

theorem glL_succ (Mm b N : ℕ) : glL Mm b (N + 1) =
    glL Mm b N ++ (if Mm.testBit N || decide (nmC Mm N < b) then [N] else []) := by
  unfold glL; rw [List.range_succ, List.filter_append]; split_ifs with h <;> simp [h]

theorem grL_succ (Mm b N : ℕ) : grL Mm b (N + 1) =
    grL Mm b N ++ (if Mm.testBit N || decide (b ≤ nmC Mm N) then [N] else []) := by
  unfold grL; rw [List.range_succ, List.filter_append]; split_ifs with h <;> simp [h]

theorem mem_take_filter_range (p : ℕ → Bool) (b : ℕ) : ∀ (N j : ℕ),
    j ∈ ((List.range N).filter p).take b ↔ j < N ∧ p j = true ∧ ((List.range j).filter p).length < b
  | 0, j => by simp
  | N + 1, j => by
    rw [List.range_succ, List.filter_append, List.take_append, List.mem_append, mem_take_filter_range p b N j]
    constructor
    · rintro (⟨h1, h2, h3⟩ | h)
      · exact ⟨by omega, h2, h3⟩
      · by_cases hp : p N = true
        · simp only [List.filter_cons, hp, if_true, List.filter_nil] at h
          rcases Nat.lt_or_ge (((List.range N).filter p).length) b with hb | hb
          · rw [show b - ((List.range N).filter p).length = (b - ((List.range N).filter p).length - 1) + 1 by omega,
              List.take_succ_cons] at h
            simp at h; subst h; exact ⟨by omega, hp, hb⟩
          · rw [show b - ((List.range N).filter p).length = 0 by omega] at h; simp at h
        · simp [hp] at h
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.lt_or_ge j N with hj | hj
      · exact Or.inl ⟨hj, h2, h3⟩
      · have : j = N := by omega
        subst this
        right
        simp only [List.filter_cons, h2, if_true, List.filter_nil]
        rw [show b - ((List.range j).filter p).length = (b - ((List.range j).filter p).length - 1) + 1 by omega,
          List.take_succ_cons]
        simp

theorem map_val_filter_finRange (n : ℕ) (q : ℕ → Bool) :
    ((List.finRange n).filter fun i : Fin n => q i.val).map Fin.val = (List.range n).filter q := by
  rw [show ((List.finRange n).filter fun i : Fin n => q i.val) = (List.finRange n).filter (q ∘ Fin.val) from rfl,
    ← List.filter_map, List.map_coe_finRange_eq_range]

theorem tb_mask {n : ℕ} (M : Finset (Fin n)) (i : Fin n) : (finsetToMask M).testBit i = true ↔ i ∈ M := by
  rw [testBit_finsetToMask]; simp only [mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨a, ha, e⟩; rwa [Fin.ext e] at ha
  · intro h; exact ⟨i, h, rfl⟩

theorem mem_firstL_iff {n : ℕ} (M : Finset (Fin n)) (b : ℕ) (i : Fin n) :
    i ∈ firstL Mᶜ b ↔ i ∉ M ∧ nmC (finsetToMask M) i < b := by
  unfold firstL
  rw [List.mem_toFinset]
  have hinj : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
  rw [← List.mem_map_of_injective hinj, List.map_take]
  have e : ((List.finRange n).filter fun i => decide (i ∈ Mᶜ)).map Fin.val =
      (List.range n).filter fun j => !(finsetToMask M).testBit j := by
    rw [← map_val_filter_finRange n (fun j => !(finsetToMask M).testBit j)]
    congr 1; apply List.filter_congr; intro x _
    have := tb_mask M x
    cases h : (finsetToMask M).testBit x
    · simp only [Bool.not_false, decide_eq_true_eq, mem_compl]; intro h'; rw [this.mpr h'] at h; exact absurd h (by decide)
    · simp only [Bool.not_true, decide_eq_false_iff_not, mem_compl, not_not]; exact this.mp h
  rw [e, mem_take_filter_range]
  have := tb_mask M i
  simp only [i.isLt, true_and, nmC, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h => by rw [this.mpr h] at h1; exact absurd h1 (by decide), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by cases h : (finsetToMask M).testBit i; rfl; exact absurd (this.mp h) h1, h2⟩

theorem mem_glL (Mm b N j : ℕ) : j ∈ glL Mm b N ↔ j < N ∧ (Mm.testBit j = true ∨ nmC Mm j < b) := by
  simp [glL]

theorem mem_grL (Mm b N j : ℕ) : j ∈ grL Mm b N ↔ j < N ∧ (Mm.testBit j = true ∨ b ≤ nmC Mm j) := by
  simp [grL]

theorem gset_glL {n : ℕ} (m h : ℕ) (M : Finset (Fin n)) (k : ℕ) :
    gset n (glL (finsetToMask M) (bal n m h k) n) = balSel n m h M k ∪ M := by
  ext i
  simp only [gset, mem_filter, mem_univ, true_and, mem_glL, mem_union, balSel, mem_firstL_iff, tb_mask]
  simp only [i.isLt, true_and]
  tauto

theorem gset_grL {n : ℕ} (m h : ℕ) (M : Finset (Fin n)) (k : ℕ) :
    gset n (grL (finsetToMask M) (bal n m h k) n) = Rset (balSel n m h) M k ∪ M := by
  ext i
  simp only [gset, mem_filter, mem_univ, true_and, mem_grL, mem_union, Rset, balSel, mem_sdiff, mem_compl,
    mem_firstL_iff, tb_mask]
  simp only [i.isLt, true_and]
  constructor
  · rintro (h1 | h1)
    · exact Or.inr h1
    · by_cases hi : i ∈ M
      · exact Or.inr hi
      · exact Or.inl ⟨hi, fun h2 => by omega⟩
  · rintro (⟨h1, h2⟩ | h1)
    · exact Or.inr (by by_contra h3; exact h2 ⟨h1, by omega⟩)
    · exact Or.inl h1

theorem glL_lt (Mm b N : ℕ) : ∀ g ∈ glL Mm b N, g < N := fun g hg => ((mem_glL _ _ _ _).mp hg).1
theorem grL_lt (Mm b N : ℕ) : ∀ g ∈ grL Mm b N, g < N := fun g hg => ((mem_grL _ _ _ _).mp hg).1
theorem glL_nodup (Mm b N : ℕ) : (glL Mm b N).Nodup := List.nodup_range.filter _
theorem grL_nodup (Mm b N : ℕ) : (grL Mm b N).Nodup := List.nodup_range.filter _

theorem card_gset (n : ℕ) (G : List ℕ) (hG : ∀ g ∈ G, g < n) (hnd : G.Nodup) : (gset n G).card = G.length := by
  rw [← List.toFinset_card_of_nodup hnd, ← card_map Fin.valEmbedding]
  congr 1; ext j
  simp only [gset, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hj; exact ⟨⟨j, hG j hj⟩, hj, rfl⟩

theorem length_glL {n : ℕ} (m h : ℕ) (M : Finset (Fin n)) (hM : M.card = m) (k : ℕ) :
    (glL (finsetToMask M) (bal n m h k) n).length = bal n m h k + m := by
  rw [← card_gset n _ (glL_lt _ _ _) (glL_nodup _ _ _), gset_glL, card_union_of_disjoint
    (disjoint_of_subset_left (balSel_sub n m h M k) disjoint_compl_left), card_balSel n m h M hM, hM]

theorem length_grL {n : ℕ} (m h : ℕ) (M : Finset (Fin n)) (hM : M.card = m) (k : ℕ) :
    (grL (finsetToMask M) (bal n m h k) n).length = n - m - bal n m h k + m := by
  rw [← card_gset n _ (grL_lt _ _ _) (grL_nodup _ _ _), gset_grL, card_union_of_disjoint
    (disjoint_of_subset_left (show Rset (balSel n m h) M k ⊆ Mᶜ from sdiff_subset) disjoint_compl_left), card_balR n m h M hM, hM]

/-- The machine's test on an enumerated mask: level and residue. -/
def enP (gb : ℕ → ℤ) (Fm Mm N lev p : ℕ) (ρ : ℤ) (x : ℕ) : Bool :=
  decide (cR Mm x N = lev) && decide (wR gb Fm x N % (p : ℤ) = ρ)

theorem mem_enum {n : ℕ} (c : Fin n → ℤ) (P : ℤ) (F M Gs : Finset (Fin n)) (hGM : Disjoint Gs M) (G : List ℕ)
    (hG : ∀ g ∈ G, g < n) (hgs : gset n G = Gs ∪ M) (k p' : ℕ) (ρ : ℤ) (x : ℕ) :
    x ∈ (subsL G).filter (enP (extF (bred c P)) (finsetToMask F) (finsetToMask M) n k p' ρ) ↔
      x ∈ maskL c P F Gs M k p' ρ := by
  rw [List.mem_filter, mem_subsL G hG, mem_maskL c P F hGM, hgs, enP, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, ← card_inter_eq_cR, ← wM_eq_wR]
  tauto

theorem enum_nodup (G : List ℕ) {n : ℕ} (hG : ∀ g ∈ G, g < n) (hnd : G.Nodup) (q : ℕ → Bool) :
    ((subsL G).filter q).Nodup := (nodup_subsL (n := n) G hG hnd).filter _

theorem abs_wM_le {n : ℕ} (F : Finset (Fin n)) (f : Fin n → ℤ) (x : ℕ) : |wM F f x| ≤ ∑ i, |f i| := by
  unfold wM
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h3 : ∀ i, |sgn F f i| = |f i| := by intro i; unfold sgn; split_ifs <;> simp
  simp only [h3]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _

theorem abs_sumF_le {n : ℕ} (F : Finset (Fin n)) (f : Fin n → ℤ) : |∑ i ∈ F, f i| ≤ ∑ i, |f i| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ => abs_nonneg _)

/-- `wM` over `F` itself is minus the sum over `F`. -/
theorem wM_self {n : ℕ} (F : Finset (Fin n)) (f : Fin n → ℤ) : wM F f (finsetToMask F) = -∑ i ∈ F, f i := by
  unfold wM; rw [maskToFinset_finsetToMask, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_; simp [sgn, hi]

/-- Prefixes of a list by positions. -/
theorem take_succ_eq (l : List ℕ) (a : ℕ) (ha : a < l.length) : l.take (a + 1) = l.take a ++ [l[a]] := by
  rw [List.take_succ, List.getElem?_eq_getElem ha]; rfl

theorem filter_range_map_succ (g : ℕ → ℕ) (q : ℕ → Bool) (z : ℕ) :
    ((List.range (z + 1)).map g).filter q = ((List.range z).map g).filter q ++ (if q (g z) then [g z] else []) := by
  rw [List.range_succ, List.map_append, List.filter_append]; split_ifs with h <;> simp [h]

end SS.Fast
