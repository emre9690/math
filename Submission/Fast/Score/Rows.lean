import Submission.Fast.Score.Data
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Reading the rows of the score certificate as finite sums over arcs. -/

open Finset

namespace SS.Fast.Score

/-- Entry `b` of row `j`, read off the tables directly. -/
def entry (j b : ℕ) : ℤ × ℤ × ℕ × ℕ × ℤ × ℕ :=
  (kF.getD ((b + j) % 512) 0, kF.getD ((b + (j + 1)) % 512) 0, loF.getD ((b + j) % 512) 0,
    loF.getD ((b + (j + 1)) % 512) 0, kG.getD b 0, loG.getD b 0)

theorem map_range_sum {β : Type*} [AddCommMonoid β] (f : ℕ → β) :
    ∀ n, ((List.range n).map f).sum = ∑ b ∈ range n, f b
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, map_range_sum f n, sum_range_succ]; simp

theorem getElem_rot {α : Type*} (l : List α) (j b : ℕ) (hb : b < (l.rotate j).length) :
    (l.rotate j)[b] = l[(b + j) % l.length]'(Nat.mod_lt _ (by
      simp only [List.length_rotate] at hb; omega)) := List.getElem_rotate ..

theorem getD_eq {α : Type*} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem]

theorem row_eq (hk : kF.length = 512) (hl : loF.length = 512) (hg : kG.length = 512)
    (hm : loG.length = 512) (j : ℕ) : row j = (List.range 512).map (entry j) := by
  apply List.ext_getElem
  · simp [row, hk, hl, hg, hm]
  · intro b h1 h2
    have hb : b < 512 := by simpa using h2
    simp only [row, List.getElem_zipWith, List.getElem_zip, List.getElem_map, List.getElem_range,
      getElem_rot, entry]

    rw [getD_eq _ _ _ (by rw [hk]; omega), getD_eq _ _ _ (by rw [hk]; omega),
      getD_eq _ _ _ (by rw [hl]; omega), getD_eq _ _ _ (by rw [hl]; omega),
      getD_eq _ _ _ (by rw [hg]; omega), getD_eq _ _ _ (by rw [hm]; omega)]
    simp only [hk, hl]

theorem nsum_row (hk : kF.length = 512) (hl : loF.length = 512) (hg : kG.length = 512)
    (hm : loG.length = 512) (j : ℕ) (g : ℤ × ℤ × ℕ × ℕ × ℤ × ℕ → ℕ) :
    nsum (row j) g = ∑ b ∈ range 512, g (entry j b) := by
  rw [nsum, row_eq hk hl hg hm, List.map_map, map_range_sum]; rfl

end SS.Fast.Score
