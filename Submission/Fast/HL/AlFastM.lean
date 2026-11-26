import Submission.Fast.HL.AlFastA

/-!
# Fast alias output: the list model of the sorted joins

* `keyL Q kv N`: the packed keys `kv j · Q + j` for `j < N`; `blkI S Q a b`: the indices of the keys of a sorted
  list `S` in `[a·Q, b·Q)`.  `blkI_perm`: they are the indices `j` with `a ≤ kv j < b`, up to order.
* `sideL`: the join of the half lists `U`, `V` on the residue, as the machine emits it; `sideL_perm`: it is
  `joinL U V` up to order.
* `visI`, `emL`: the visited indices of the right list for one left mask (two blocks of a sorted key list), and
  the masks emitted for it; `visL_perm`, `emL_perm`: they are `RL.filter (qP …)` and `inn …` up to order.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

def keyL (Q : ℕ) (kv : ℕ → ℕ) (N : ℕ) : List ℕ := (List.range N).map fun j => kv j * Q + j

def blkI (S : List ℕ) (Q a b : ℕ) : List ℕ := (S.filter fun x => decide (a * Q ≤ x) && decide (x < b * Q)).map (· % Q)

theorem key_mod (Q kv j : ℕ) (hj : j < Q) : (kv * Q + j) % Q = j := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem key_iff (Q kv j a b : ℕ) (hj : j < Q) :
    (a * Q ≤ kv * Q + j ∧ kv * Q + j < b * Q) ↔ (a ≤ kv ∧ kv < b) := by
  have hQ : 0 < Q := by omega
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra h; push Not at h
      have : (kv + 1) * Q ≤ a * Q := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, one_mul] at this; omega
    · by_contra h; push Not at h
      have : b * Q ≤ kv * Q := Nat.mul_le_mul_right _ h
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨le_trans (Nat.mul_le_mul_right _ h1) (by omega), ?_⟩
    have : (kv + 1) * Q ≤ b * Q := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at this; omega

theorem keyL_nodup (Q : ℕ) (kv : ℕ → ℕ) (N : ℕ) (hNQ : N ≤ Q) : (keyL Q kv N).Nodup := by
  unfold keyL
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj h
  rw [List.mem_range] at hi hj
  have := congrArg (· % Q) h
  rwa [key_mod Q _ i (by omega), key_mod Q _ j (by omega)] at this

theorem mem_keyL_lt (Q : ℕ) (kv : ℕ → ℕ) (N : ℕ) (x : ℕ) (hx : x ∈ keyL Q kv N) :
    ∃ j < N, x = kv j * Q + j := by
  unfold keyL at hx; rw [List.mem_map] at hx
  obtain ⟨j, hj, rfl⟩ := hx; exact ⟨j, List.mem_range.mp hj, rfl⟩

theorem blkI_perm (S : List ℕ) (Q : ℕ) (kv : ℕ → ℕ) (N : ℕ) (hS : S.Nodup) (hm : ∀ x, x ∈ S ↔ x ∈ keyL Q kv N)
    (hNQ : N ≤ Q) (a b : ℕ) :
    (blkI S Q a b).Perm ((List.range N).filter fun j => decide (a ≤ kv j) && decide (kv j < b)) := by
  have hp : S.Perm (keyL Q kv N) := (List.perm_ext_iff_of_nodup hS (keyL_nodup Q kv N hNQ)).mpr hm
  unfold blkI
  refine ((hp.filter _).map _).trans ?_
  unfold keyL
  rw [List.filter_map, List.map_map]
  have e : ∀ l : List ℕ, (∀ j ∈ l, j < N) → List.map ((· % Q) ∘ fun j => kv j * Q + j) l = l := by
    intro l hl
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun j hj => ?_
    simp only [Function.comp, id]; exact key_mod Q _ j (by have := hl j hj; omega)
  rw [e _ (fun j hj => List.mem_range.mp (List.mem_of_mem_filter hj))]
  apply List.Perm.of_eq
  apply List.filter_congr
  intro j hj
  have hj' : j < Q := by have := List.mem_range.mp hj; omega
  have := key_iff Q (kv j) j a b hj'
  rw [Bool.eq_iff_iff]
  simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq]
  exact this

/-- The positions of the block of a sorted list. -/
theorem blk_pos (S : List ℕ) (hs : S.Pairwise (· ≤ ·)) (A B : ℕ) :
    (S.drop (S.filter (· < A)).length).take ((S.filter (· < B)).length - (S.filter (· < A)).length) =
      S.filter fun x => decide (A ≤ x) && decide (x < B) := by
  by_cases hab : A ≤ B
  · rw [blk_eq S hs A B hab]; congr 1; funext x; simp
  · have e1 : (S.filter (· < A)).filter (· < B) = S.filter (· < B) := by
      rw [List.filter_filter]; congr 1; funext x; simp; omega
    have h1 : (S.filter (· < B)).length ≤ (S.filter (· < A)).length := by
      rw [← e1]; exact List.length_filter_le _ _
    rw [show (S.filter (· < B)).length - (S.filter (· < A)).length = 0 by omega, List.take_zero]
    symm; rw [List.filter_eq_nil_iff]; intro x _; simp; omega

def gD (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

theorem gD_eq (l : List ℕ) (i : ℕ) (hi : i < l.length) : gD l i = l[i] := by simp [gD, hi]

theorem map_gD_range (l : List ℕ) : (List.range l.length).map (gD l) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp only [List.getElem_map, List.getElem_range]; exact gD_eq l i (by simpa using h1)

theorem filter_gD (l : List ℕ) (q : ℕ → Bool) :
    ((List.range l.length).filter fun j => q (gD l j)).map (gD l) = l.filter q := by
  conv_rhs => rw [← map_gD_range l, List.filter_map]
  rfl

/-- The join of the two half lists as the machine emits it: for each `v`, the `u` whose residue key is `rq v`. -/
def sideL (U V S : List ℕ) (Q : ℕ) (rq : ℕ → ℕ) : List ℕ :=
  V.flatMap fun v => (blkI S Q (rq v) (rq v + 1)).map fun i => gD U i ||| v

theorem sideL_perm (U V S : List ℕ) (Q : ℕ) (rz rq : ℕ → ℕ) (hS : S.Nodup)
    (hm : ∀ x, x ∈ S ↔ x ∈ keyL Q (fun j => rz (gD U j)) U.length) (hQ : U.length ≤ Q) :
    (sideL U V S Q rq).Perm (joinL U V fun u v => decide (rz u = rq v)) := by
  unfold sideL joinL
  refine List.Perm.flatMap_left _ fun v _ => ?_
  refine ((blkI_perm S Q _ _ hS hm hQ _ _).map _).trans (List.Perm.of_eq ?_)
  rw [← filter_gD U (fun u => decide (rz u = rq v)), List.map_map]
  congr 2
  funext j; rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

theorem perm_filter_or (l : List ℕ) (p1 p2 : ℕ → Bool) (hd : ∀ j ∈ l, ¬ (p1 j = true ∧ p2 j = true)) :
    (l.filter p1 ++ l.filter p2).Perm (l.filter fun j => p1 j || p2 j) := by
  have e1 : (l.filter fun j => p1 j || p2 j).filter p1 = l.filter p1 := by
    rw [List.filter_filter]; congr 1; funext j; cases p1 j <;> simp
  have e2 : (l.filter fun j => p1 j || p2 j).filter (fun j => !p1 j) = l.filter p2 := by
    rw [List.filter_filter]; apply List.filter_congr; intro j hj
    have := hd j hj
    cases h1 : p1 j <;> cases h2 : p2 j <;> simp_all
  rw [← e1, ← e2]; exact List.filter_append_perm _ _

/-- Two blocks of a sorted key list. -/
def visI (S : List ℕ) (Q a1 b1 a2 b2 : ℕ) : List ℕ := blkI S Q a1 b1 ++ blkI S Q a2 b2

theorem visI_perm (S : List ℕ) (Q : ℕ) (kv : ℕ → ℕ) (N : ℕ) (hS : S.Nodup) (hm : ∀ x, x ∈ S ↔ x ∈ keyL Q kv N)
    (hNQ : N ≤ Q) (a1 b1 a2 b2 : ℕ) (q : ℕ → Bool)
    (hq : ∀ j < N, ((a1 ≤ kv j ∧ kv j < b1) ∨ (a2 ≤ kv j ∧ kv j < b2)) ↔ q j = true)
    (hd : ∀ j < N, ¬ ((a1 ≤ kv j ∧ kv j < b1) ∧ (a2 ≤ kv j ∧ kv j < b2))) :
    (visI S Q a1 b1 a2 b2).Perm ((List.range N).filter q) := by
  unfold visI
  refine ((blkI_perm S Q kv N hS hm hNQ a1 b1).append (blkI_perm S Q kv N hS hm hNQ a2 b2)).trans ?_
  refine (perm_filter_or _ _ _ fun j hj => ?_).trans (List.Perm.of_eq (List.filter_congr fun j hj => ?_))
  · have := hd j (List.mem_range.mp hj); simp only [Bool.and_eq_true, decide_eq_true_eq]; exact this
  · have := hq j (List.mem_range.mp hj)
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact this

/-- The packed pair key: `bp·SC + cp` lies in the two blocks around `C` of group `B` iff `bp = B` and `cp ≠ C`. -/
theorem pk_iff (SC bp cp B C : ℕ) (hcp : cp < SC) (hC : C ≤ SC) :
    ((B * SC ≤ bp * SC + cp ∧ bp * SC + cp < B * SC + C) ∨
      (B * SC + C + 1 ≤ bp * SC + cp ∧ bp * SC + cp < (B + 1) * SC)) ↔ (bp = B ∧ cp ≠ C) := by
  rcases lt_trichotomy bp B with h | rfl | h
  · have : (bp + 1) * SC ≤ B * SC := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at this
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> omega
    · rintro ⟨rfl, -⟩; omega
  · rw [Nat.add_mul, one_mul]; omega
  · have : (B + 1) * SC ≤ bp * SC := Nat.mul_le_mul_right _ h
    constructor
    · rintro (⟨-, h2⟩ | ⟨-, h2⟩)
      · rw [Nat.add_mul, one_mul] at this; omega
      · omega
    · rintro ⟨rfl, -⟩; omega

theorem pk_disj (SC bp cp B C : ℕ) :
    ¬ ((B * SC ≤ bp * SC + cp ∧ bp * SC + cp < B * SC + C) ∧
      (B * SC + C + 1 ≤ bp * SC + cp ∧ bp * SC + cp < (B + 1) * SC)) := by omega

/-- The masks emitted for the left mask `x` from its visited right masks `ys`. -/
def emL (Fm x : ℕ) (ys : List ℕ) : List ℕ := (ys.filter fun y => x &&& y = 0).map fun y => (x ||| y) ^^^ Fm

theorem emL_perm (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm x : ℕ) (ys RL : List ℕ) (h : ys.Perm (RL.filter (qP fb fc TB TC x))) :
    (emL Fm x ys).Perm (inn fb fc TB TC Fm x RL) := by
  unfold emL inn; exact (h.filter _).map _

theorem found_perm (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm : ℕ) (LL RL : List ℕ) (pf : ℕ → List ℕ)
    (h : ∀ x ∈ LL, (pf x).Perm (RL.filter (qP fb fc TB TC x))) :
    (LL.flatMap fun x => emL Fm x (pf x)).Perm (pfndL fb fc TB TC Fm LL RL) := by
  unfold pfndL; exact List.Perm.flatMap_left _ fun x hx => emL_perm fb fc TB TC Fm x _ RL (h x hx)

theorem cntPerm_eq (fb fc : ℕ → ℤ) (TB TC : ℤ) (LL RL : List ℕ) (pf : ℕ → List ℕ)
    (h : ∀ x ∈ LL, (pf x).Perm (RL.filter (qP fb fc TB TC x))) :
    (LL.map fun x => (pf x).length).sum = pcntL fb fc TB TC LL RL := by
  unfold pcntL; congr 1; exact List.map_congr_left fun x hx => (h x hx).length_eq

end SS.Fast.Impl.HL
