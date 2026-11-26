import Submission.Fast.HL.DkTop

/-! # `SolvedInTime 0.49995`

The dispatcher of `solved_split` with the exact 0/1-knapsack table `dkS2` on small numbers. -/

theorem solved : BigOSpeedrun.SubsetSum.SolvedInTime (49995 / 100000) :=
  SS.Fast.Impl.HL.solved_split SS.Fast.Impl.HL.dkS2 SS.Fast.Impl.HL.dkCd SS.Fast.Impl.HL.dk_hwf2
    SS.Fast.Impl.HL.dk_hs2 SS.Fast.Impl.HL.dk_hCd

#print axioms solved
