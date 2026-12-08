import Submission.Statement
import Submission.Fast.Main

/-!
Subset Sum in time O(2^(0.49990477 n)) on the bigospeedrun.com word-RAM model.

The improved exponent was proved and submitted by emre9690, building on the
original `0.49995` Lean formalization by 4latte and Chiikabu Labs, assisted by
Claude Duet by Anthropic. The algorithm and its parameters are unchanged; the
time analysis is sharper: the number of block patterns and the per-block
rounding factor are shown to be `2^o(n)` (`tmN_blocks`, `tm_nPat`,
`tm_two_pow_q`), which gives the whole-run rate `0.4999 + 5/2^20`.
The algorithm follows the paper «Subset Sum in Time O(2^0.49n)» (OpenAI, 4 October 2026).
-/

open SS.Fast SS.Fast.Numbers in
theorem Race.bound : BigOSpeedrun.SubsetSum.SolvedInTime ((49990477 : Rat) / 100000000) := by
  apply solved
  norm_num [tmAC]
