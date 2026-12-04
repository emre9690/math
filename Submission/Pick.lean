import Submission.Execution

namespace BlockedSSSP

open Frontier.RAM

noncomputable def picked (s : Memory) : Memory :=
  let old := s.w "best"
  let new := s.w "candidate"
  if old = s.w "n" then
    (s.setW "best" new).charge 2
  else if s.va "dist" new ≤ s.va "dist" old then
    ((s.setW "order" 1).setW "best" new).charge 4
  else
    (s.setW "order" 0).charge 4

theorem run_improveBest {s : Memory}
    (hnew : s.w "candidate" < s.vlen "dist")
    (hold : s.w "best" = s.w "n" ∨ s.w "best" < s.vlen "dist")
    (hcap : 1 < s.cap) :
    Runs Code.improveBest s (picked s) := by
  refine ⟨6, ?_⟩
  have hzero : 0 < s.cap := by omega
  by_cases he : s.w "best" = s.w "n"
  · simp [Code.improveBest, Code.best, Code.n, Code.word, Code.candidate,
      picked, exec, evalW, fit, State.charge, State.setW, he, hcap, Nat.add_assoc]
  · have hb : s.w "best" < s.vlen "dist" := hold.resolve_left he
    by_cases hle : s.va "dist" (s.w "candidate") ≤ s.va "dist" (s.w "best") <;>
      simp [Code.improveBest, Code.seq, Code.best, Code.n, Code.word, Code.candidate,
        Code.val, picked, exec, evalW, evalV, realOps, Option.bind, fit, State.charge, State.setW,
        he, hzero, hcap, hnew, hb, hle, Nat.add_assoc]

theorem picked_best {s : Memory} :
    (picked s).w "best" =
      if s.w "best" = s.w "n" ∨ s.va "dist" (s.w "candidate") ≤ s.va "dist" (s.w "best")
      then s.w "candidate" else s.w "best" := by
  by_cases he : s.w "best" = s.w "n" <;>
    by_cases hle : s.va "dist" (s.w "candidate") ≤ s.va "dist" (s.w "best") <;>
    simp [picked, he, hle, State.charge, State.setW]

theorem picked_cost_le (s : Memory) : (picked s).cost ≤ s.cost + 4 := by
  by_cases he : s.w "best" = s.w "n" <;>
    by_cases hle : s.va "dist" (s.w "candidate") ≤ s.va "dist" (s.w "best") <;>
    simp [picked, he, hle, State.charge, State.setW]

end BlockedSSSP
