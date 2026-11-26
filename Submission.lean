import Submission.Statement
import Submission.Fast.Main

/-!
Subset Sum in time O(2^(0.49995 n)) on the bigospeedrun.com word-RAM model.

Lean formalization by 4latte and Chiikabu Labs, assisted by Claude Duet by Anthropic.
The algorithm follows the paper «Subset Sum in Time O(2^0.49n)» (OpenAI, 4 October 2026).
-/

theorem Race.bound : BigOSpeedrun.SubsetSum.SolvedInTime ((9999 : Rat) / 20000) := by
  have h : ((9999 : Rat) / 20000) = 49995 / 100000 := by norm_num
  rw [h]; exact solved

