import Mathlib
import Submission.Cube

/-!
# Dual certificates

Two elementary inequalities.  They say that a function of one grade dominates the square of a sum
of two grades whenever that sum is at least `-d`.  The first is used in even dimension, the second
in odd dimension, where grades are half-integers.
-/

namespace AvgSens

/-- The certificate used in even dimension. -/
noncomputable def certE (d x : ℝ) : ℝ := 2 * x * |x| + 2 * d * |x| - d * x

/-- The certificate used in odd dimension. -/
noncomputable def certO (d x : ℝ) : ℝ :=
  if 0 < x then 2 * x ^ 2 + (d - 1) * x - (d - 1) / 2 else -2 * x ^ 2 - (3 * d + 1) * x - 1

lemma certE_dual {d x y : ℝ} (hd : 0 ≤ d) (h : 0 ≤ x + y + d) :
    (x + y) ^ 2 ≤ certE d x + certE d y := by
  unfold certE
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    nlinarith [sq_nonneg (x - y), mul_nonneg hd hx, mul_nonneg hd hy]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]
    nlinarith [mul_nonneg (sub_nonneg.2 (show 3 * y ≤ x by linarith)) h]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    nlinarith [mul_nonneg (sub_nonneg.2 (show 3 * x ≤ y by linarith)) h]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    nlinarith [mul_nonneg (neg_nonneg.2 hx) (neg_nonneg.2 hy),
      mul_nonneg (neg_nonneg.2 (show x + y ≤ 0 by linarith)) h]

lemma certE_symm (d x : ℝ) : certE d x + certE d (-x) = 4 * d * |x| := by
  unfold certE; rw [abs_neg]; ring

lemma certO_dual {d x y : ℝ} (hd : 1 ≤ d) (hx : x ≤ -(1 / 2) ∨ 1 / 2 ≤ x)
    (hy : y ≤ -(1 / 2) ∨ 1 / 2 ≤ y) (h : x + y + d = 0 ∨ 1 ≤ x + y + d) :
    (x + y) ^ 2 ≤ certO d x + certO d y := by
  have mixed : ∀ u v : ℝ, 1 / 2 ≤ u → v ≤ -(1 / 2) → (u + v + d = 0 ∨ 1 ≤ u + v + d) →
      (u + v) ^ 2 ≤ 2 * u ^ 2 + (d - 1) * u - (d - 1) / 2 + (-2 * v ^ 2 - (3 * d + 1) * v - 1) := by
    intro u v hu hv huv
    rcases huv with e | e
    · have : u = -v - d := by linarith
      subst this
      nlinarith
    · nlinarith [mul_nonneg (show 0 ≤ u - 3 * v - 1 by linarith) (show 0 ≤ u + v + d - 1 by linarith),
        mul_nonneg (show 0 ≤ u - 3 * v - 1 by linarith) (show (0:ℝ) ≤ 1 by norm_num)]
  unfold certO
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [if_neg (by linarith), if_neg (by linarith)]
    have hs : 0 ≤ x + y + d := by rcases h with e | e <;> linarith
    nlinarith [mul_nonneg (show 0 ≤ -(x + 1 / 2) by linarith) (show 0 ≤ -(y + 1 / 2) by linarith),
      mul_nonneg (show 0 ≤ -(x + y + 1) by linarith) hs]
  · rw [if_neg (by linarith), if_pos (by linarith)]
    have := mixed y x hy hx (by rcases h with e | e; · left; linarith
                                · right; linarith)
    nlinarith
  · rw [if_pos (by linarith), if_neg (by linarith)]
    exact mixed x y hx hy h
  · rw [if_pos (by linarith), if_pos (by linarith)]
    nlinarith [sq_nonneg (x - y), mul_nonneg (show 0 ≤ d - 1 by linarith)
      (show 0 ≤ x + y - 1 by linarith)]

lemma certO_symm (d : ℝ) {x : ℝ} (hx : x ≠ 0) :
    certO d x + certO d (-x) = 4 * d * |x| - (d + 1) / 2 := by
  unfold certO
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_neg (by linarith), if_pos (by linarith), abs_of_neg h]; ring
  · rw [if_pos h, if_neg (by linarith), abs_of_pos h]; ring

end AvgSens
