import Submission.Extraction
import Submission.Blocks

namespace BlockedSSSP

open Frontier.RAM Code
open scoped Code

def writeLabel (s : Memory) : Memory :=
  (s.storeV "dist" (s.w "target") (s.v "cost")).storeW "reach" (s.w "target") 1

private def prepared (s : Memory) : Memory :=
  let v := s.w "target"
  let b := v / s.w "width"
  (((writeLabel s).setW "block" b).setW "best" (s.wa "minimum" b))
    |>.setW "candidate" v |>.charge 5

noncomputable def decreased (s : Memory) : Memory :=
  let b := s.w "target" / s.w "width"
  let t := picked (prepared s)
  (t.storeW "minimum" b (t.w "best")).charge 1

theorem run_decrease {s : Memory} (hdist : s.vlen "dist" = s.w "n")
    (hreach : s.wlen "reach" = s.w "n") (hw : 0 < s.w "width")
    (hb : s.w "target" / s.w "width" < s.wlen "minimum")
    (ht : s.w "target" < s.w "n") (hcap : 1 < s.cap)
    (hbest : s.wa "minimum" (s.w "target" / s.w "width") ≤ s.w "n") :
    Runs decrease s (decreased s) := by
  let i := s.w "target"
  let b := i / s.w "width"
  let a := (s.storeV "dist" i (s.v "cost")).charge 1
  let c := (a.storeW "reach" i 1).charge 1
  let d := (c.setW "block" b).charge 1
  let e := (d.setW "best" (s.wa "minimum" b)).charge 1
  let p := prepared s
  let q := picked p
  have h₁ : Runs (.vstore "dist" target cost) s a := by
    exact ⟨1, by simp [a, i, target, cost, word, exec, evalW, evalV, Option.bind, hdist, ht]⟩
  have h₂ : Runs (.wstore "reach" target one) a c := by
    exact ⟨1, by simp [a, c, i, target, one, num, word, exec, evalW, fit, State.charge,
      State.storeV, hcap, hreach, ht]⟩
  have h₃ : Runs (.wset "block" (target /ʷ width)) c d := by
    exact ⟨1, by simp [c, d, a, b, i, target, width, word, exec, evalW, State.charge,
      State.storeW, State.storeV, Nat.ne_of_gt hw]⟩
  have h₄ : Runs (.wset "best" (Code.get "minimum" block)) d e := by
    have hi : b < d.wlen "minimum" := hb
    refine ⟨1, ?_⟩
    simp only [exec, Code.get, block, word, evalW, bind, pure]
    change ((if b < d.wlen "minimum" then some (d.wa "minimum" b) else none).bind
      (fun j => some ((d.setW "best" j).charge 1))) = some e
    have heq : d.wa "minimum" b = s.wa "minimum" b := by
      simp [d, c, a, State.charge, State.setW, State.storeW, State.storeV]
    simp [hi, heq, e]
  have h₅ : Runs (.wset "candidate" target) e p := by
    exact ⟨1, rfl⟩
  have hp : Runs improveBest p q :=
    run_improveBest (show i < s.vlen "dist" by omega)
      (show s.wa "minimum" b = s.w "n" ∨ s.wa "minimum" b < s.vlen "dist" by
        change s.wa "minimum" b ≤ s.w "n" at hbest
        omega) hcap
  have hr : Runs (.wstore "minimum" block best) q (decreased s) := by
    refine ⟨1, ?_⟩
    have hq : q.w "block" = b := picked_block p
    have hl : q.wlen "minimum" = s.wlen "minimum" := by
      rw [(picked_frame p).wlens]
      rfl
    simp [decreased, q, p, b, i, block, best, word, exec, evalW, hq, hl, hb]
  exact Runs.seq h₁ (Runs.seq h₂ (Runs.seq h₃ (Runs.seq h₄ (Runs.seq h₅ (Runs.seq hp hr)))))

theorem decreased_cost (s : Memory) : (decreased s).cost ≤ s.cost + 10 := by
  have h := picked_cost_le (prepared s)
  change (picked (prepared s)).cost + 1 ≤ s.cost + 10
  change (picked (prepared s)).cost ≤ s.cost + 5 + 4 at h
  omega

theorem decreased_frame (s : Memory) :
    ScanFrame ((writeLabel s).storeW "minimum" (s.w "target" / s.w "width")
      ((picked (prepared s)).w "best")) (decreased s) := by
  have h := picked_frame (prepared s)
  refine ⟨h.nEq, h.widthEq, ?_, h.varray, h.wlens, h.vlens, h.capEq⟩
  unfold decreased
  simp [State.charge, State.storeW, h.warray]
  rfl

theorem decreased_minimum (s : Memory) :
    let b := s.w "target" / s.w "width"
    (decreased s).wa "minimum" b =
      if s.wa "minimum" b = s.w "n" ∨
        (writeLabel s).va "dist" (s.w "target") ≤ (writeLabel s).va "dist" (s.wa "minimum" b)
      then s.w "target" else s.wa "minimum" b := by
  rw [(decreased_frame s).warray]
  simp only [State.storeW, eq_self, and_self, ite_true]
  exact picked_best (s := prepared s)

noncomputable def commitLabel (s : Memory) (i : ℕ) (label : NNReal) : Memory :=
  let b := i / s.w "width"
  let t := (s.storeV "dist" i label).storeW "reach" i 1
  let old := s.wa "minimum" b
  let k := if old = s.w "n" ∨ t.va "dist" i ≤ t.va "dist" old then i else old
  t.storeW "minimum" b k

theorem decreased_logical (s : Memory) :
    ScanFrame (commitLabel s (s.w "target") (s.v "cost")) (decreased s) := by
  have h := decreased_frame s
  have hmin : (picked (prepared s)).w "best" =
      if s.wa "minimum" (s.w "target" / s.w "width") = s.w "n" ∨
        (writeLabel s).va "dist" (s.w "target") ≤
          (writeLabel s).va "dist" (s.wa "minimum" (s.w "target" / s.w "width"))
      then s.w "target" else s.wa "minimum" (s.w "target" / s.w "width") :=
    picked_best (s := prepared s)
  rw [hmin] at h
  exact h

end BlockedSSSP
