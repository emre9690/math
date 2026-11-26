import Submission.Fast.Score.Data
import Mathlib.Tactic.IntervalCases

/-! Kernel checks of the score certificate, split into chunks to bound kernel memory. -/

namespace SS.Fast.Score

set_option maxRecDepth 100000

def rowAt (j : ℕ) : Bool :=
  rowOk j (Dtn.getD j 0) (Atn.getD j 0) (Etn.getD j 0) (lj.getD j 0) (hiL.getD j 0) (R1.getD j 0)
    (R2.getD j 0)

def powAt (j : ℕ) : Bool :=
  powOk (kF.getD j 0) (loF.getD j 0) && powOk (kG.getD j 0) (loG.getD j 0) &&
    powHi (R1.getD j 0) (h1.getD j 0) && powHi (R2.getD j 0) (h2.getD j 0)

def rowChunk (i : ℕ) : Bool := (List.range 32).all fun t => rowAt (32 * i + t)
def powChunk (i : ℕ) : Bool := (List.range 32).all fun t => powAt (32 * i + t)

theorem rowChunk_0 : rowChunk 0 = true := by decide +kernel
theorem powChunk_0 : powChunk 0 = true := by decide +kernel
theorem rowChunk_1 : rowChunk 1 = true := by decide +kernel
theorem powChunk_1 : powChunk 1 = true := by decide +kernel
theorem rowChunk_2 : rowChunk 2 = true := by decide +kernel
theorem powChunk_2 : powChunk 2 = true := by decide +kernel
theorem rowChunk_3 : rowChunk 3 = true := by decide +kernel
theorem powChunk_3 : powChunk 3 = true := by decide +kernel
theorem rowChunk_4 : rowChunk 4 = true := by decide +kernel
theorem powChunk_4 : powChunk 4 = true := by decide +kernel
theorem rowChunk_5 : rowChunk 5 = true := by decide +kernel
theorem powChunk_5 : powChunk 5 = true := by decide +kernel
theorem rowChunk_6 : rowChunk 6 = true := by decide +kernel
theorem powChunk_6 : powChunk 6 = true := by decide +kernel
theorem rowChunk_7 : rowChunk 7 = true := by decide +kernel
theorem powChunk_7 : powChunk 7 = true := by decide +kernel
theorem rowChunk_8 : rowChunk 8 = true := by decide +kernel
theorem powChunk_8 : powChunk 8 = true := by decide +kernel
theorem rowChunk_9 : rowChunk 9 = true := by decide +kernel
theorem powChunk_9 : powChunk 9 = true := by decide +kernel
theorem rowChunk_10 : rowChunk 10 = true := by decide +kernel
theorem powChunk_10 : powChunk 10 = true := by decide +kernel
theorem rowChunk_11 : rowChunk 11 = true := by decide +kernel
theorem powChunk_11 : powChunk 11 = true := by decide +kernel
theorem rowChunk_12 : rowChunk 12 = true := by decide +kernel
theorem powChunk_12 : powChunk 12 = true := by decide +kernel
theorem rowChunk_13 : rowChunk 13 = true := by decide +kernel
theorem powChunk_13 : powChunk 13 = true := by decide +kernel
theorem rowChunk_14 : rowChunk 14 = true := by decide +kernel
theorem powChunk_14 : powChunk 14 = true := by decide +kernel
theorem rowChunk_15 : rowChunk 15 = true := by decide +kernel
theorem powChunk_15 : powChunk 15 = true := by decide +kernel

theorem moment_ok : momentOk = true := by decide +kernel

theorem lens_ok : kF.length = 512 ∧ kG.length = 512 ∧ loF.length = 512 ∧ loG.length = 512 ∧
    Dtn.length = 512 ∧ Atn.length = 512 ∧ Etn.length = 512 ∧ lj.length = 512 ∧ hiL.length = 512 ∧
    R1.length = 512 ∧ R2.length = 512 ∧ h1.length = 512 ∧ h2.length = 512 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem sumF_ok : (2 ^ 31 + 1) * (loF.map (· + 1)).sum ≤ 512 * 2 ^ Kb * 2 ^ 31 := by decide +kernel
theorem sumG_ok : (2 ^ 31 + 1) * (loG.map (· + 1)).sum ≤ 512 * 2 ^ Kb * 2 ^ 31 := by decide +kernel

theorem rowChunk_all (i : ℕ) (hi : i < 16) : rowChunk i = true := by
  interval_cases i
  exacts [rowChunk_0, rowChunk_1, rowChunk_2, rowChunk_3, rowChunk_4, rowChunk_5, rowChunk_6, rowChunk_7, rowChunk_8, rowChunk_9, rowChunk_10, rowChunk_11, rowChunk_12, rowChunk_13, rowChunk_14, rowChunk_15]

theorem powChunk_all (i : ℕ) (hi : i < 16) : powChunk i = true := by
  interval_cases i
  exacts [powChunk_0, powChunk_1, powChunk_2, powChunk_3, powChunk_4, powChunk_5, powChunk_6, powChunk_7, powChunk_8, powChunk_9, powChunk_10, powChunk_11, powChunk_12, powChunk_13, powChunk_14, powChunk_15]

theorem rowAt_ok (j : ℕ) (hj : j < 512) : rowAt j = true := by
  have h := rowChunk_all (j / 32) (by omega)
  unfold rowChunk at h
  rw [List.all_eq_true] at h
  have := h (j % 32) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rwa [Nat.div_add_mod] at this

theorem powAt_ok (j : ℕ) (hj : j < 512) : powAt j = true := by
  have h := powChunk_all (j / 32) (by omega)
  unfold powChunk at h
  rw [List.all_eq_true] at h
  have := h (j % 32) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rwa [Nat.div_add_mod] at this

end SS.Fast.Score
