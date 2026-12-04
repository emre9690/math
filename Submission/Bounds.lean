import Submission.Blocks
import Submission.Statement

namespace BlockedSSSP

open BigOSpeedrun.DirectedSSSP

def workBudget (n m settled : ℕ) : ℕ :=
  100 * (n + m + 1 + blockWidth n * (settled + 1))

theorem fallback_budget {n m settled : ℕ} (hn : 0 < n) (hs : settled ≤ m + 1) :
    (workBudget n m settled : ℝ) ≤ 300 * ((n : ℝ) + 1) * ((m : ℝ) + 1) := by
  have hmul : blockWidth n * (settled + 1) ≤ n * (m + 2) :=
    Nat.mul_le_mul (blockWidth_le hn) (by omega)
  have hpoly : (n : ℝ) + m + 1 + n * ((m : ℝ) + 2) ≤
      3 * ((n : ℝ) + 1) * ((m : ℝ) + 1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) m)]
  unfold workBudget
  push_cast
  have hh : (blockWidth n : ℝ) * ((settled : ℝ) + 1) ≤ (n : ℝ) * ((m : ℝ) + 2) := by
    exact_mod_cast hmul
  linarith only [hpoly, hh]

theorem cap_plain (n : ℕ) : Cap (3 / 2) 0 n = (n : ℝ) ^ (3 / 2 : ℝ) := by
  norm_num [Cap]

theorem time_plain (n : ℕ) : Time (3 / 2) 0 0 n = (n : ℝ) ^ (3 / 2 : ℝ) := by
  norm_num [Time]

theorem blockWidth_real_le (n : ℕ) :
    (blockWidth n : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
  have hnat : (Nat.sqrt (n - 1)) ^ 2 ≤ n :=
    (Nat.sqrt_le' (n - 1)).trans (Nat.sub_le _ _)
  have hc : (Nat.sqrt (n - 1) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hnat
  have h := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_sq (Nat.cast_nonneg _)] at h
  simpa [blockWidth] using add_le_add_right h (1 : ℝ)

theorem density_budget {n m settled : ℕ} (hn : 0 < n) (hs : settled ≤ n)
    (sparse : Sparse (3 / 2) 0 n m) :
    (workBudget n m settled : ℝ) ≤ 700 * Time (3 / 2) 0 0 n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hroot : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn₁
  have ht : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one]
  have hₙt : (n : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg n)
  have hmt : (m : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
    simpa [Sparse, cap_plain, ht] using sparse
  have hb : (blockWidth n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    linarith [blockWidth_real_le n]
  have hstep : (settled : ℝ) + 1 ≤ 2 * n := by
    have hs' : (settled : ℝ) ≤ n := by exact_mod_cast hs
    linarith
  have hmul := mul_le_mul hb hstep (by positivity : 0 ≤ (settled : ℝ) + 1)
    (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ))
  rw [time_plain, ht]
  unfold workBudget
  push_cast
  linarith only [hn₁, hₙt, hmt, hmul]

end BlockedSSSP
