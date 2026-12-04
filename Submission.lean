import Submission.Statement
import Submission.Fast.Main

/-!
Subset Sum in time O(2^(0.499905723 n)) on the bigospeedrun.com word-RAM model.

The improved exponent was proved and submitted by emre9690, building on the
original `0.49995` Lean formalization by 4latte and Chiikabu Labs, assisted by
Claude Duet by Anthropic.
The algorithm follows the paper «Subset Sum in Time O(2^0.49n)» (OpenAI, 4 October 2026).
-/

open SS.Fast SS.Fast.Numbers in
theorem Race.bound : BigOSpeedrun.SubsetSum.SolvedInTime ((499905723 : Rat) / 1000000000) := by
  apply solved
  rw [e45_eq]
  norm_num [tmAC]
