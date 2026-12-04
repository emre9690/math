import Submission.Correctness

namespace Race

open BlockedSSSP BigOSpeedrun.DirectedSSSP

theorem bound :
    Bound ((3 : ℚ) / 2) ((0 : ℚ) / 1) ((3 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) := by
  refine ⟨program, ?_, 700, by norm_num, 16, le_rfl, ?_, ?_⟩
  · intro G s
    obtain ⟨fuel, t, _, hr, hs, _, _, _⟩ := exact_with_cost G s
    exact ⟨fuel, t, hr, hs⟩
  · intro G s _ sparse
    obtain ⟨fuel, t, k, hr, hs, hn, _, hcost⟩ := exact_with_cost G s
    have hc : (t.cost : ℝ) ≤ workBudget G.n G.m k := by exact_mod_cast hcost
    have hSparse : Sparse (3 / 2) 0 G.n G.m := by simpa only [zero_div] using sparse
    have ht := density_budget (Nat.zero_lt_of_lt s.isLt) hn hSparse
    exact ⟨fuel, t, hr, hs, hc.trans (by simpa only [zero_div] using ht)⟩
  · intro G s
    obtain ⟨fuel, t, k, hr, hs, _, hm, hcost⟩ := exact_with_cost G s
    have hc : (t.cost : ℝ) ≤ workBudget G.n G.m k := by exact_mod_cast hcost
    refine ⟨fuel, t, hr, hs, hc.trans ((fallback_budget (Nat.zero_lt_of_lt s.isLt) hm).trans ?_)⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (300 : ℝ) ≤ 700) (by positivity))
      (by positivity)

end Race
