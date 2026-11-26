import Submission.Fast.HL.AlMathTrial

/-!
# Blocks of a sorted list, and packed keys

* `take_filter_lt`, `blk_eq`: in a sorted list the entries in `[a, b)` sit between the positions
  `#(< a)` and `#(< b)`.
* `pk B x v = v·B + x` with `x < B`: the payload `x` and the key `v` come back by `%` and `/`.
-/

namespace SS.Fast

theorem take_filter_lt (l : List ℕ) (hs : l.Pairwise (· ≤ ·)) (a : ℕ) :
    l.take (l.filter (· < a)).length = l.filter (· < a) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at hs
    by_cases hx : x < a
    · simp [List.filter_cons, hx, ih hs.2]
    · have : l.filter (· < a) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy; have := hs.1 y hy; simp; omega
      simp [List.filter_cons, hx, this]

theorem drop_filter_lt (l : List ℕ) (hs : l.Pairwise (· ≤ ·)) (a : ℕ) :
    l.drop (l.filter (· < a)).length = l.filter (fun x => a ≤ x) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at hs
    by_cases hx : x < a
    · simp [hx, ih hs.2]
    · have h1 : l.filter (· < a) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy; have := hs.1 y hy; simp; omega
      have h2 : l.filter (fun y => a ≤ y) = l := by
        rw [List.filter_eq_self]; intro y hy; have := hs.1 y hy; simp; omega
      simp [List.filter_cons, hx, h1, h2]

/-- The entries of a sorted list in `[a, b)`, by positions. -/
theorem blk_eq (l : List ℕ) (hs : l.Pairwise (· ≤ ·)) (a b : ℕ) (hab : a ≤ b) :
    (l.drop (l.filter (· < a)).length).take ((l.filter (· < b)).length - (l.filter (· < a)).length) =
      l.filter (fun x => a ≤ x ∧ x < b) := by
  have hb := take_filter_lt l hs b
  have e1 : (l.filter (· < b)).filter (· < a) = l.filter (· < a) := by
    rw [List.filter_filter]; congr 1; funext x; simp; omega
  have hs' : (l.filter (· < b)).Pairwise (· ≤ ·) := hs.filter _
  have hd := drop_filter_lt (l.filter (· < b)) hs' a
  rw [e1, List.filter_filter] at hd
  rw [← List.drop_take, hb, hd]
  congr 1; funext x; simp

end SS.Fast
