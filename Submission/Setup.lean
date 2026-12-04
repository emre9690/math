import Submission.Adjacency
import Submission.Blocks

namespace BlockedSSSP

open Frontier.RAM Code
open scoped Code

noncomputable def queueMemory (s : Memory) : Memory :=
  let a := (s.allocW "reach" (s.w "n")).allocV "dist" (s.w "n") realOps.zero
  let b := (a.allocW "settled" (s.w "n")).allocW "minimum" (s.w "width")
  (b.setW "block" 0).charge (3 * s.w "n" + s.w "width" + 5)

theorem run_allocateQueue {s : Memory} (hc : 0 < s.cap) :
    Runs allocateQueue s (queueMemory s) := by
  refine ⟨5, ?_⟩
  simp [allocateQueue, Code.seq, Code.n, width, zero, num, word, exec, evalW, fit, hc,
    queueMemory, State.allocW, State.allocV, State.setW, State.charge,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  omega

def filled (s : Memory) (j : ℕ) : Memory :=
  { s.setW "block" j with
    wa := fun a i => if a = "minimum" ∧ i < j then s.w "n" else s.wa a i
    cost := s.cost + 3 * j }

private theorem advanceFill {s : Memory} {j : ℕ} (hcap : j + 1 < s.cap)
    (hlen : j < s.wlen "minimum") :
    Runs fillBlock ((filled s j).charge 1) (filled s (j + 1)) := by
  refine ⟨2, ?_⟩
  have h1 : 1 < s.cap := by omega
  have he : s.cost + 3 * j + 1 + 1 + 1 = s.cost + 3 * (j + 1) := by omega
  simp [fillBlock, Code.seq, Code.n, block, one, num, inc, word, exec, evalW, fit,
    filled, State.setW, State.charge, State.storeW, hcap, hlen, h1, he]
  constructor
  · funext x
    by_cases hx : x = "block" <;> simp [hx]
  · funext a i
    by_cases ha : a = "minimum"
    · by_cases hi : i = j
      · subst i; simp [ha]
      · have hlt : i ≤ j ↔ i < j := by omega
        simp [ha, hi, hlt]
    · simp [ha]

theorem run_fillQueue {s : Memory} (hreg : s.w "block" = 0)
    (hlen : s.wlen "minimum" = s.w "width") (hc : max 1 (s.w "width") < s.cap) :
    Runs (.while (block <ʷ width) fillBlock) s ((filled s (s.w "width")).charge 1) := by
  have hwidth : s.w "width" < s.cap := lt_of_le_of_lt (le_max_right ..) hc
  have h1 : 1 < s.cap := lt_of_le_of_lt (le_max_left ..) hc
  have h0 : 0 < s.cap := by omega
  have test (j : ℕ) : evalW (filled s j) (block <ʷ width) =
      some (if j < s.w "width" then 1 else 0) := by
    by_cases hj : j < s.w "width" <;>
      simp [block, width, word, evalW, fit, filled, State.setW, hj, h1, h0]
  have loop (k j : ℕ) (h : j + k = s.w "width") :
      Runs (.while (block <ʷ width) fillBlock) (filled s j) ((filled s (s.w "width")).charge 1) := by
    induction k generalizing j with
    | zero =>
      have eq : j = s.w "width" := by omega
      subst j
      exact Runs.loopStop (by simpa using test (s.w "width"))
    | succ k inductionHypothesis =>
      have hj : j < s.w "width" := by omega
      exact Runs.loopStep (by simpa [hj] using test j) (by decide : 1 ≠ 0)
        (advanceFill (by omega) (by simpa [hlen] using hj))
        (inductionHypothesis (j + 1) (by omega))
  have init : filled s 0 = s := by
    have he : (fun x => if x = "block" then 0 else s.w x) = s.w := by
      funext x
      by_cases hx : x = "block" <;> simp [hx, hreg]
    simp [filled, State.setW, he]
  simpa only [init] using loop (s.w "width") 0 (by simp)

def seeded (s : Memory) : Memory :=
  (((s.storeW "reach" (s.w "s") 1).storeW "minimum"
    (s.w "s" / s.w "width") (s.w "s")).setW "running" 1).charge 3

theorem run_seedQueue {s : Memory} (hcap : 1 < s.cap) (hw : 0 < s.w "width")
    (hsrc : s.w "s" < s.wlen "reach")
    (hblock : s.w "s" / s.w "width" < s.wlen "minimum") :
    Runs seedQueue s (seeded s) := by
  refine ⟨3, ?_⟩
  simp [seedQueue, Code.seq, source, one, num, word, width, seeded, exec, evalW, fit,
    Nat.ne_of_gt hw, hsrc, hblock, hcap, State.storeW, State.setW, State.charge, Nat.add_assoc]

end BlockedSSSP
