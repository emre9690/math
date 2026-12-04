import Submission.Fast.HL.DkTop

/-! # `SolvedInTime` above the whole-run growth rate

The dispatcher of `solved_split` with the exact 0/1-knapsack table `dkS2` on small numbers. -/

open SS.Fast SS.Fast.Numbers in
theorem solved {α : ℚ} (hα : tmAC + e45 < (α : ℝ)) : BigOSpeedrun.SubsetSum.SolvedInTime α :=
  SS.Fast.Impl.HL.solved_split SS.Fast.Impl.HL.dkS2 SS.Fast.Impl.HL.dkCd SS.Fast.Impl.HL.dk_hwf2
    SS.Fast.Impl.HL.dk_hs2 SS.Fast.Impl.HL.dk_hCd hα

#print axioms solved
