import Submission.Fast.HL.ProdList
import Submission.Fast.Det.SampK

/-!
# The key lists of a pattern, as lists

`hiL h j`: the ascending tables `r < Rz j` passing the high test of block `j` at digit `h`; `loL l j` likewise for
the low test. `HKl`: for `h < Hc` ascending, the keys `h Rq + rcode r` of the product of the `hiL h j`; `LKl`: for
`l < Bz`, the keys `l + Bz · rcode r`. `HKl` is strictly sorted, both have the memberships of `Det.KeysOK`, and
their lengths are `nHi`, `nLo`.
-/

open Finset SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL.KeysM

open ProdM

set_option linter.unusedSectionVars false

variable {P : ℕ} [NeZero P] {q d s : ℕ}

/-- Length of a filtered range as a sum. -/
theorem length_filter_range (p : ℕ → Bool) : ∀ n, ((List.range n).filter p).length = ∑ i ∈ range n, if p i then 1 else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, length_filter_range p n, sum_range_succ]
    by_cases h : p n <;> simp [h]

theorem sum_range_le_ind (g : ℕ → ℕ) (m n : ℕ) (h : m ≤ n) :
    ∑ i ∈ range m, g i = ∑ i ∈ range n, if i < m then g i else 0 := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]; simp
  | succ n ih =>
    rcases Nat.lt_or_ge n m with hn | hn
    · have : m = n + 1 := by omega
      subst this
      rw [sum_range_succ, sum_range_succ, if_pos (by omega)]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [if_pos (by simp at hi; omega)]
    · rw [ih hn, sum_range_succ, if_neg (by omega), add_zero]

section
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)

open Classical in
/-- Passing tables of block `j` at high digit `h`. -/
noncomputable def hiL (h j : ℕ) : List ℕ :=
  if hj : j < q then (List.range (Rz s pt ⟨j, hj⟩)).filter
    (fun r => decide (∃ hr : r < Rmax d, hiPass b φ ω pt ⟨j, hj⟩ ⟨r, hr⟩ h)) else []

open Classical in
/-- Passing tables of block `j` at low digit `l`. -/
noncomputable def loL (l j : ℕ) : List ℕ :=
  if hj : j < q then (List.range (Rz s pt ⟨j, hj⟩)).filter
    (fun r => decide (∃ hr : r < Rmax d, loPass b ω pt ⟨j, hj⟩ ⟨r, hr⟩ l)) else []

/-- One block of keys. -/
def blk (q R K0 W0 : ℕ) (L : ℕ → List ℕ) : List ℕ := (pk R q L).map fun x => K0 + W0 * x

noncomputable def HKl : List ℕ :=
  (List.range (Hc P (Bz s pt))).flatMap fun h => blk q (Rmax d) (h * Rmax d ^ q) 1 (hiL b φ ω pt h)

noncomputable def LKl : List ℕ :=
  (List.range (Bz s pt)).flatMap fun l => blk q (Rmax d) l (Bz s pt) (loL b ω pt l)

theorem Rz_le' (j : Fin q) : Rz s pt j ≤ Rmax d := by
  unfold Rz Rmax; exact Nat.pow_le_pow_right (by norm_num) (by unfold eR; exact min_le_right _ _)

theorem mem_hiL (h j : ℕ) (hj : j < q) (r : ℕ) :
    r ∈ hiL b φ ω pt h j ↔ r < Rz s pt ⟨j, hj⟩ ∧ ∃ hr : r < Rmax d, hiPass b φ ω pt ⟨j, hj⟩ ⟨r, hr⟩ h := by
  simp [hiL, hj]

theorem mem_loL (l j : ℕ) (hj : j < q) (r : ℕ) :
    r ∈ loL b ω pt l j ↔ r < Rz s pt ⟨j, hj⟩ ∧ ∃ hr : r < Rmax d, loPass b ω pt ⟨j, hj⟩ ⟨r, hr⟩ l := by
  simp [loL, hj]

theorem hiL_ok (h : ℕ) : ∀ j < q, (hiL b φ ω pt h j).Pairwise (· < ·) ∧ ∀ x ∈ hiL b φ ω pt h j, x < Rmax d := by
  intro j hj
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [hiL, hj, dif_pos]; exact (List.pairwise_lt_range).filter _
  · rw [mem_hiL b φ ω pt h j hj] at hx; exact lt_of_lt_of_le hx.1 (Rz_le' pt _)

theorem loL_ok (l : ℕ) : ∀ j < q, (loL b ω pt l j).Pairwise (· < ·) ∧ ∀ x ∈ loL b ω pt l j, x < Rmax d := by
  intro j hj
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [loL, hj, dif_pos]; exact (List.pairwise_lt_range).filter _
  · rw [mem_loL b ω pt l j hj] at hx; exact lt_of_lt_of_le hx.1 (Rz_le' pt _)

open Classical in
theorem length_hiL (h : ℕ) (j : Fin q) : (hiL b φ ω pt h j).length = cntHi b φ ω pt j h := by
  simp only [hiL, j.isLt, dif_pos, Fin.eta]
  rw [length_filter_range, sum_range_le_ind _ _ _ (Rz_le' pt j), cntHi, card_filter,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun r _ => ?_
  by_cases h1 : r.val < Rz s pt j
  · simp [h1]
  · simp [h1]

open Classical in
theorem length_loL (l : ℕ) (j : Fin q) : (loL b ω pt l j).length = cntLo b ω pt j l := by
  simp only [loL, j.isLt, dif_pos, Fin.eta]
  rw [length_filter_range, sum_range_le_ind _ _ _ (Rz_le' pt j), cntLo, card_filter,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun r _ => ?_
  by_cases h1 : r.val < Rz s pt j
  · simp [h1]
  · simp [h1]

theorem pk_lt (L : ℕ → List ℕ) (hL : ∀ j < q, ∀ x ∈ L j, x < Rmax d) (x : ℕ) (hx : x ∈ pk (Rmax d) q L) :
    x < Rmax d ^ q := by
  obtain ⟨r, -, rfl⟩ := (mem_pk_rcode (d := d) L hL x).1 hx
  exact rcode_lt r

theorem pre_eq_prod (L : ℕ → List ℕ) : pre L q = ∏ j : Fin q, (L j).length := by
  rw [pre, ← Fin.prod_univ_eq_prod_range]

theorem length_blk (R K0 W0 : ℕ) (L : ℕ → List ℕ) : (blk q R K0 W0 L).length = pre L q := by
  simp [blk, length_pk]

theorem length_flatMap_range (n : ℕ) (f : ℕ → List ℕ) :
    ((List.range n).flatMap f).length = ∑ i ∈ range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, sum_range_succ]; simp

theorem length_HKl : (HKl b φ ω pt).length = nHi b φ ω pt := by
  rw [HKl, length_flatMap_range, nHi]
  refine sum_congr rfl fun h _ => ?_
  rw [length_blk, pre_eq_prod]
  exact prod_congr rfl fun j _ => length_hiL b φ ω pt h j

theorem length_LKl : (LKl b ω pt).length = nLo b ω pt := by
  rw [LKl, length_flatMap_range, nLo]
  refine sum_congr rfl fun l _ => ?_
  rw [length_blk, pre_eq_prod]
  exact prod_congr rfl fun j _ => length_loL b ω pt l j

theorem HKl_sorted : SSorted (HKl b φ ω pt) := by
  unfold SSorted HKl
  rw [List.pairwise_flatMap]
  refine ⟨fun h _ => ?_, ?_⟩
  · unfold blk; rw [List.pairwise_map]
    exact (pk_sorted _ q _ (hiL_ok b φ ω pt h)).imp fun hab => by omega
  · refine (List.pairwise_lt_range).imp fun {h h'} hhh => ?_
    intro x hx y hy
    simp only [blk, List.mem_map] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    have h1 := pk_lt _ (fun j hj => (hiL_ok b φ ω pt h j hj).2) x' hx'
    have : (h + 1) * Rmax d ^ q ≤ h' * Rmax d ^ q := Nat.mul_le_mul_right _ hhh
    nlinarith

theorem mem_HKl (x : ℕ) : x ∈ HKl b φ ω pt ↔ ∃ h r, HiOK b φ ω pt h r ∧ x = h * Rmax d ^ q + rcode r := by
  unfold HKl
  simp only [List.mem_flatMap, List.mem_range, blk, List.mem_map, one_mul]
  constructor
  · rintro ⟨h, hh, y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (mem_pk_rcode (d := d) _ (fun j hj => (hiL_ok b φ ω pt h j hj).2) y).1 hy
    refine ⟨h, r, ⟨hh, fun j => ?_⟩, rfl⟩
    have := (mem_hiL b φ ω pt h j j.isLt _).1 (hr j)
    obtain ⟨h1, _, h2⟩ := this
    exact ⟨h1, h2⟩
  · rintro ⟨h, r, ⟨hh, hr⟩, rfl⟩
    refine ⟨h, hh, rcode r, (mem_pk_rcode (d := d) _ (fun j hj => (hiL_ok b φ ω pt h j hj).2) _).2
      ⟨r, fun j => (mem_hiL b φ ω pt h j j.isLt _).2 ⟨(hr j).1, (r j).isLt, (hr j).2⟩, rfl⟩, rfl⟩

theorem mem_LKl (x : ℕ) : x ∈ LKl b ω pt ↔ ∃ r l, LoOK b ω pt r l ∧ x = rcode r * Bz s pt + l := by
  unfold LKl
  simp only [List.mem_flatMap, List.mem_range, blk, List.mem_map]
  constructor
  · rintro ⟨l, hl, y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (mem_pk_rcode (d := d) _ (fun j hj => (loL_ok b ω pt l j hj).2) y).1 hy
    refine ⟨r, l, ⟨hl, fun j => ?_⟩, by ring⟩
    obtain ⟨h1, _, h2⟩ := (mem_loL b ω pt l j j.isLt _).1 (hr j)
    exact ⟨h1, h2⟩
  · rintro ⟨r, l, ⟨hl, hr⟩, rfl⟩
    refine ⟨l, hl, rcode r, (mem_pk_rcode (d := d) _ (fun j hj => (loL_ok b ω pt l j hj).2) _).2
      ⟨r, fun j => (mem_loL b ω pt l j j.isLt _).2 ⟨(hr j).1, (r j).isLt, (hr j).2⟩, rfl⟩, by ring⟩

/-- `KeysOK` from `HKl` and any sorted list with the members of `LKl`. -/
theorem keysOK (LK : List ℕ) (hs : LK.Pairwise (· < ·)) (hm : ∀ x, x ∈ LK ↔ x ∈ LKl b ω pt) :
    KeysOK b φ ω pt (HKl b φ ω pt) LK where
  hs := HKl_sorted b φ ω pt
  ls := hs
  hm := mem_HKl b φ ω pt
  lm := fun x => (hm x).trans (mem_LKl b ω pt x)

end

end SS.Fast.Impl.HL.KeysM
