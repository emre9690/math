import Submission.Fast.HL.WfB
import Submission.Fast.HL.SuAll
import Submission.Fast.HL.AlFastSpec
import Submission.Fast.Impl.BrPro

/-!
# Well-formedness of the main program

With the arrays `aIn ag a0S a0T a1S a1T au = 2200 … 2206` and the fast alias output `outFA`, the HL block
`blkC (suCode 2200 2206) suJ tgO (suTg outFA)` satisfies `WFc`, and the Stmt-level `mainS …` satisfies `WF`, for any
environment with `2300 ≤ E.A` and `bB ≤ E.S` (the bridge's `brE` has `A = brA = 2300`, `S = brS = bB + 2300`).
All checks are `decide +kernel` on the Boolean checkers of `WfB`. Also: `outFA` writes registers and arrays only
in `tgOR`, and the chosen arrays meet `sp_main`'s distinctness hypotheses.
-/

namespace SS.Fast.Impl.HL

set_option maxRecDepth 100000

theorem wf_outFA_B : wfcB 2300 outFA = true := by decide +kernel
theorem wf_blk_B : wfcB 2300 (blkC (suCode 2200 2206) suJ tgO (suTg outFA)) = true := by decide +kernel
theorem wf_prelim_B : wfsB 2300 (prelimCode 2200 2201 2202 2203 2204 2205) = true := by decide +kernel
theorem wf_tvSet_B : wfsB 2300 tvSet = true := by decide +kernel
theorem wf_vec_B : wfsB 2300 (vecCode 2206) = true := by decide +kernel
theorem wf_uOK_B : wfRd uOK = true ∧ wfRd 1 = true := by decide +kernel

/-- `outFA` writes only registers in `tgOR` (`hwO` of `sp_main`). -/
theorem wf_outFA_wr : ∀ y ∈ wr outFA, tgOR y := by unfold tgOR; decide +kernel

/-- `outFA` stores only into arrays in `tgOR` (`hsO` of `sp_main`). -/
theorem wf_outFA_sa : ∀ a ∈ sa outFA, tgOR a := by unfold tgOR; decide +kernel

/-- The chosen arrays meet `sp_main`'s distinctness hypotheses. -/
theorem wf_arrs :
    (2200 : ℕ) ∉ [2201, 2202, 2203, 2204, 2205, 2206] ∧ (∀ b ∈ [2201, 2202, 2203, 2204, 2205, 2206], ¬ suPA b) ∧
      ¬ suPA 2200 ∧ (2200 : ℕ) < brA := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by rw [brA_eq]; decide⟩

section
variable {E : Env} (hA : 2300 ≤ E.A) (hS : bB ≤ E.S)
include hA hS

theorem wf_outFA : WFc E outFA := wfcB_ok hA hS _ wf_outFA_B

/-- `hWF` of `main_code` / `sp_main`. -/
theorem wf_blk : WFc E (blkC (suCode 2200 2206) suJ tgO (suTg outFA)) := wfcB_ok hA hS _ wf_blk_B

/-- The Stmt-level main program is well formed once its block is. -/
theorem wf_mainS_of (hT : TLay E) (blk : Cm) (hb : WFc E blk) :
    WF E (mainS 2200 2201 2202 2203 2204 2205 2206 blk) :=
  ⟨wfsB_ok hA hS _ wf_prelim_B, wfsB_ok hA hS _ wf_tvSet_B, wfsB_ok hA hS _ wf_vec_B,
    wfRd_ok hA hS wf_uOK_B.1, wfRd_ok hA hS wf_uOK_B.2, trivial, comp_wf hT blk hb⟩

/-- The whole main program is well formed. -/
theorem wf_mainS (hT : TLay E) :
    WF E (mainS 2200 2201 2202 2203 2204 2205 2206 (blkC (suCode 2200 2206) suJ tgO (suTg outFA))) :=
  wf_mainS_of hA hS hT _ (wf_blk hA hS)

end

end SS.Fast.Impl.HL
