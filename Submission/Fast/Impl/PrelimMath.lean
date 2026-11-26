import Submission.Fast.Impl.Merge
import Submission.Fast.Prelim.Stage

/-!
# The preliminary search's deterministic part, as lists

`enumL a sel i`: the increasing list of distinct subset sums of `{j < i | sel j}`, built by repeated `mergeD`.
`prelimOut`: give up when either side has more than `cap` distinct sums, else answer whether a sum of one side
and a sum of the other make `t`. `prelimOut_spec`: it meets `PrelimSpec`.
-/

open Finset

namespace SS.Fast.Impl

def enumL (a : ℕ → ℕ) (sel : ℕ → Bool) : ℕ → List ℕ
  | 0 => [0]
  | i + 1 => if sel i then mergeD (enumL a sel i) ((enumL a sel i).map (· + a i)) else enumL a sel i

theorem sorted_map_add (xs : List ℕ) (c : ℕ) (h : xs.Pairwise (· < ·)) : (xs.map (· + c)).Pairwise (· < ·) := by
  rw [List.pairwise_map]; exact h.imp fun h => by omega

theorem enumL_sorted (a : ℕ → ℕ) (sel : ℕ → Bool) (i : ℕ) : (enumL a sel i).Pairwise (· < ·) := by
  induction i with
  | zero => simp [enumL]
  | succ i ih =>
    unfold enumL
    split_ifs
    · exact sorted_mergeD _ _ ih (sorted_map_add _ _ ih)
    · exact ih

theorem enumL_nodup (a : ℕ → ℕ) (sel : ℕ → Bool) (i : ℕ) : (enumL a sel i).Nodup :=
  (enumL_sorted a sel i).imp (fun h => Nat.ne_of_lt h)

/-- The selected indices below `i`. -/
def selSet (sel : ℕ → Bool) (i : ℕ) : Finset ℕ := (range i).filter fun j => sel j

theorem mem_enumL (a : ℕ → ℕ) (sel : ℕ → Bool) (i z : ℕ) :
    z ∈ enumL a sel i ↔ ∃ I ⊆ selSet sel i, ∑ j ∈ I, a j = z := by
  induction i generalizing z with
  | zero =>
    simp only [enumL, List.mem_singleton, selSet, range_zero, filter_empty, subset_empty]
    constructor
    · rintro rfl; exact ⟨∅, rfl, by simp⟩
    · rintro ⟨I, rfl, h⟩; simp at h; omega
  | succ i ih =>
    unfold enumL
    by_cases hs : sel i = true
    · rw [if_pos hs, mem_mergeD, List.mem_map]
      have hS : selSet sel (i + 1) = insert i (selSet sel i) := by
        ext j; simp only [selSet, mem_insert, mem_filter, mem_range]; constructor
        · rintro ⟨h1, h2⟩
          by_cases hj : j = i
          · exact Or.inl hj
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨by omega, hs⟩
          · exact ⟨by omega, h2⟩
      have hni : i ∉ selSet sel i := by simp [selSet]
      rw [hS]
      constructor
      · rintro (h | ⟨y, hy, rfl⟩)
        · obtain ⟨I, hI, rfl⟩ := (ih z).1 h
          exact ⟨I, hI.trans (subset_insert _ _), rfl⟩
        · obtain ⟨I, hI, rfl⟩ := (ih y).1 hy
          refine ⟨insert i I, insert_subset_insert _ hI, ?_⟩
          rw [sum_insert (fun h => hni (hI h))]; omega
      · rintro ⟨I, hI, rfl⟩
        by_cases hiI : i ∈ I
        · right
          refine ⟨∑ j ∈ I.erase i, a j, (ih _).2 ⟨I.erase i, ?_, rfl⟩, ?_⟩
          · intro j hj
            have := hI (mem_of_mem_erase hj)
            rcases mem_insert.mp this with rfl | h
            · exact absurd rfl (ne_of_mem_erase hj)
            · exact h
          · rw [← sum_erase_add _ _ hiI]
        · left
          refine (ih _).2 ⟨I, ?_, rfl⟩
          intro j hj
          rcases mem_insert.mp (hI hj) with rfl | h
          · exact absurd hj hiI
          · exact h
    · rw [if_neg hs, ih]
      have hS : selSet sel (i + 1) = selSet sel i := by
        ext j; simp only [selSet, mem_filter, mem_range]; constructor
        · rintro ⟨h1, h2⟩
          by_cases hj : j = i
          · subst hj; exact absurd h2 hs
          · exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      rw [hS]

theorem selSet_mono (sel : ℕ → Bool) {i k : ℕ} (h : i ≤ k) : selSet sel i ⊆ selSet sel k := by
  intro j; simp [selSet]; intro h1 h2; exact ⟨by omega, h2⟩

theorem enumL_subset (a : ℕ → ℕ) (sel : ℕ → Bool) {i k : ℕ} (h : i ≤ k) : enumL a sel i ⊆ enumL a sel k := by
  intro z hz
  obtain ⟨I, hI, rfl⟩ := (mem_enumL a sel i z).1 hz
  exact (mem_enumL a sel k _).2 ⟨I, hI.trans (selSet_mono sel h), rfl⟩

theorem enumL_length_mono (a : ℕ → ℕ) (sel : ℕ → Bool) {i k : ℕ} (h : i ≤ k) :
    (enumL a sel i).length ≤ (enumL a sel k).length := by
  rw [← List.toFinset_card_of_nodup (enumL_nodup a sel i), ← List.toFinset_card_of_nodup (enumL_nodup a sel k)]
  exact card_le_card fun z hz => by
    rw [List.mem_toFinset] at hz ⊢; exact enumL_subset a sel h hz

/-- The sums as a finset of integers. -/
theorem enumL_supp {n : ℕ} (a : ℕ → ℕ) (V : Finset (Fin n)) :
    (enumL a (fun j => decide (∃ h : j < n, (⟨j, h⟩ : Fin n) ∈ V)) n).toFinset.image (fun z : ℕ => (z : ℤ)) =
      supp (fun i : Fin n => (a i : ℤ)) V := by
  set sel : ℕ → Bool := fun j => decide (∃ h : j < n, (⟨j, h⟩ : Fin n) ∈ V)
  have hS : selSet sel n = V.map Fin.valEmbedding := by
    ext j; simp only [selSet, sel, mem_filter, mem_range, decide_eq_true_eq, mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨_, h3, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, x.2, hx⟩
  ext z
  simp only [mem_image, List.mem_toFinset, mem_enumL, hS, supp, mem_powerset]
  constructor
  · rintro ⟨y, ⟨I, hI, rfl⟩, rfl⟩
    refine ⟨V.filter fun x => x.val ∈ I, filter_subset _ _, ?_⟩
    push_cast
    have hIe : I = (V.filter fun x => x.val ∈ I).map Fin.valEmbedding := by
      ext j; simp only [mem_map, mem_filter, Fin.valEmbedding_apply]
      constructor
      · intro hj
        obtain ⟨x, hx, rfl⟩ := mem_map.mp (hI hj)
        exact ⟨x, ⟨hx, hj⟩, rfl⟩
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    conv_rhs => rw [hIe]
    rw [sum_map]; rfl
  · rintro ⟨I, hI, rfl⟩
    refine ⟨∑ j ∈ I.map Fin.valEmbedding, a j, ⟨I.map Fin.valEmbedding, map_subset_map.mpr hI, rfl⟩, ?_⟩
    rw [sum_map]; push_cast; rfl

theorem enumL_card {n : ℕ} (a : ℕ → ℕ) (V : Finset (Fin n)) :
    (enumL a (fun j => decide (∃ h : j < n, (⟨j, h⟩ : Fin n) ∈ V)) n).length =
      (supp (fun i : Fin n => (a i : ℤ)) V).card := by
  rw [← enumL_supp, card_image_of_injective _ (fun x y h => by exact_mod_cast h),
    List.toFinset_card_of_nodup (enumL_nodup _ _ _)]

/-- The indicator of `V` on indices. -/
def selV {n : ℕ} (V : Finset (Fin n)) (j : ℕ) : Bool := decide (∃ h : j < n, (⟨j, h⟩ : Fin n) ∈ V)

/-- The deterministic part. -/
def prelimOut (n : ℕ) (a : ℕ → ℕ) (t cap : ℕ) (V : Finset (Fin n)) : Option Bool :=
  if cap < (enumL a (selV V) n).length ∨ cap < (enumL a (selV Vᶜ) n).length then none
  else some (decide (∃ x ∈ enumL a (selV V) n, ∃ y ∈ enumL a (selV Vᶜ) n, x + y = t))

theorem mem_enumL_supp {n : ℕ} (a : ℕ → ℕ) (V : Finset (Fin n)) (x : ℕ) :
    x ∈ enumL a (selV V) n ↔ (x : ℤ) ∈ supp (fun i : Fin n => (a i : ℤ)) V := by
  rw [← enumL_supp, mem_image]
  constructor
  · intro h; exact ⟨x, List.mem_toFinset.mpr h, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    have : y = x := by exact_mod_cast hxy
    subst this; exact List.mem_toFinset.mp hy

theorem supp_nat {n : ℕ} (a : ℕ → ℕ) (V : Finset (Fin n)) (z : ℤ)
    (hz : z ∈ supp (fun i : Fin n => (a i : ℤ)) V) : ∃ x : ℕ, (x : ℤ) = z := by
  obtain ⟨I, _, rfl⟩ := mem_image.mp hz
  exact ⟨∑ i ∈ I, a i, by push_cast; rfl⟩

theorem split_sum_iff {n : ℕ} (a : ℕ → ℕ) (t : ℕ) (V : Finset (Fin n)) :
    (∃ x ∈ enumL a (selV V) n, ∃ y ∈ enumL a (selV Vᶜ) n, x + y = t) ↔
      ∃ I : Finset (Fin n), ∑ i ∈ I, (a i : ℤ) = t := by
  simp only [mem_enumL_supp]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    obtain ⟨I, hI, hIx⟩ := mem_image.mp hx
    obtain ⟨J, hJ, hJy⟩ := mem_image.mp hy
    rw [mem_powerset] at hI hJ
    refine ⟨I ∪ J, ?_⟩
    rw [sum_union, hIx, hJy]
    · exact_mod_cast hxy
    · rw [disjoint_left]; intro i h1 h2
      have := hJ h2; rw [mem_compl] at this; exact this (hI h1)
  · rintro ⟨I, hI⟩
    have h1 : (∑ i ∈ I.filter (· ∈ V), (a i : ℤ)) ∈ supp (fun i : Fin n => (a i : ℤ)) V :=
      mem_image.mpr ⟨_, mem_powerset.mpr (fun i hi => (mem_filter.mp hi).2), rfl⟩
    have h2 : (∑ i ∈ I.filter (· ∉ V), (a i : ℤ)) ∈ supp (fun i : Fin n => (a i : ℤ)) Vᶜ :=
      mem_image.mpr ⟨_, mem_powerset.mpr (fun i hi => mem_compl.mpr (mem_filter.mp hi).2), rfl⟩
    obtain ⟨x, hx⟩ := supp_nat a V _ h1
    obtain ⟨y, hy⟩ := supp_nat a Vᶜ _ h2
    refine ⟨x, hx ▸ h1, y, hy ▸ h2, ?_⟩
    have := sum_filter_add_sum_filter_not I (· ∈ V) (fun i => (a i : ℤ))
    rw [← hx, ← hy, hI] at this
    exact_mod_cast this

theorem prelimOut_spec (n : ℕ) (a : ℕ → ℕ) (t cap : ℕ) :
    PrelimSpec (fun i : Fin n => (a i : ℤ)) (t : ℤ) cap (prelimOut n a t cap) := by
  intro V
  refine ⟨fun r hr => ?_, fun hr => ?_⟩
  · unfold prelimOut at hr
    split_ifs at hr with h
    cases hr
    rw [decide_eq_true_iff, split_sum_iff]
  · unfold prelimOut at hr
    split_ifs at hr with h
    rw [← enumL_card, ← enumL_card]
    exact h

end SS.Fast.Impl
