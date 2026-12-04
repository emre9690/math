import Submission.Decrease
import Submission.Adjacency

namespace BlockedSSSP

open Frontier.RAM Code
open scoped Code

def trial (s : Memory) (v e : ℕ) : NNReal :=
  s.va "dist" v + s.va "w" e

noncomputable def relaxResult (s : Memory) (v e : ℕ) : Memory :=
  let i := s.wa "dst" e
  if s.wa "settled" i = 0 ∧ (s.wa "reach" i = 0 ∨ trial s v e < s.va "dist" i) then
    commitLabel s i (trial s v e)
  else s

theorem relax_words (s : Memory) (v e : ℕ) :
    (relaxResult s v e).w = s.w := by
  simp only [relaxResult]
  split <;> rfl

theorem relax_lengths (s : Memory) (v e : ℕ) :
    (relaxResult s v e).wlen = s.wlen ∧ (relaxResult s v e).vlen = s.vlen ∧
      (relaxResult s v e).cap = s.cap := by
  simp only [relaxResult]
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem relax_wa (s : Memory) (v e : ℕ) (a : String) (hr : a ≠ "reach") (hm : a ≠ "minimum") :
    (relaxResult s v e).wa a = s.wa a := by
  simp only [relaxResult]
  split <;> simp [commitLabel, State.storeW, State.storeV, hr, hm]

theorem relax_va (s : Memory) (v e : ℕ) (a : String) (hd : a ≠ "dist") :
    (relaxResult s v e).va a = s.va a := by
  simp only [relaxResult]
  split <;> simp [commitLabel, State.storeW, State.storeV, hd]

structure QueueShape (s : Memory) : Prop where
  positive : 0 < s.w "width"
  cover : s.w "n" ≤ s.w "width" * s.w "width"
  distance : s.vlen "dist" = s.w "n"
  reach : s.wlen "reach" = s.w "n"
  settled : s.wlen "settled" = s.w "n"
  minimum : s.wlen "minimum" = s.w "width"
  fits : max 1 (s.w "width" * s.w "width") < s.cap

theorem QueueShape.frame {s t : Memory} (h : QueueShape s) (f : ScanFrame s t) :
    QueueShape t := by
  constructor <;> simp only [f.nEq, f.widthEq, f.wlens, f.vlens, f.capEq] <;>
    first | exact h.positive | exact h.cover | exact h.distance | exact h.reach |
      exact h.settled | exact h.minimum | exact h.fits

theorem QueueShape.cap_one {s : Memory} (h : QueueShape s) : 1 < s.cap :=
  (le_max_left ..).trans_lt h.fits

theorem QueueShape.relax {s : Memory} (h : QueueShape s) (v e : ℕ) :
    QueueShape (relaxResult s v e) := by
  obtain ⟨hwl, hvl, hc⟩ := relax_lengths s v e
  constructor <;> simp only [relax_words, hwl, hvl, hc] <;>
    first | exact h.positive | exact h.cover | exact h.distance | exact h.reach |
      exact h.settled | exact h.minimum | exact h.fits

private theorem branchSkip {s : Memory} {c : WExpr} {b : Stmt} {k : ℕ}
    (he : evalW s c = some k) (hk : k ≠ 0) :
    Runs (.ite c .skip b) s (s.charge 2) :=
  Runs.branch he (by simpa [hk, charge_add] using Runs.skip (s.charge 1))

private theorem run_relaxKnown {s : Memory} (hi : s.w "target" < s.vlen "dist")
    (hc : 1 < s.cap) :
    let k := if s.va "dist" (s.w "target") ≤ s.v "cost" then 1 else 0
    let x := (s.setW "order" k).charge 1
    Runs (.vle "order" (val "dist" target) cost) s x := by
  exact Runs.compare (by simp [val, target, word, evalV, evalW, hi, Option.bind] <;> rfl) rfl hc

theorem run_relax {s : Memory} {e : ℕ}
    (hcur : s.w "cursor" = e + 1) (hv : s.w "vertex" < s.w "n")
    (hdst : e < s.wlen "dst") (hnxt : e < s.wlen "next") (hval : e < s.vlen "w")
    (hi : s.wa "dst" e < s.w "n") (hs : QueueShape s)
    (hbest : ∀ b < s.w "width", s.wa "minimum" b ≤ s.w "n") :
    ∃ t, Runs relax s t ∧ ScanFrame (relaxResult s (s.w "vertex") e) t ∧
      t.w "cursor" = s.wa "next" e ∧ t.w "vertex" = s.w "vertex" ∧
      t.cost ≤ s.cost + 18 := by
  classical
  let i := s.wa "dst" e
  let v := s.w "vertex"
  let l := trial s v e
  let a := (s.setW "edge" e).charge 1
  let b := (a.setW "target" i).charge 1
  let z := ((b.charge 1).setV "cost" l).charge 1
  have hi' : i < s.w "n" := hi
  have h₁ : Runs (.wset "edge" (.sub (word "cursor") one)) s a :=
    Runs.setWord (by simp [word, one, num, evalW, fit, hcur, hs.cap_one])
  have h₂ : Runs (.wset "target" (get "dst" edge)) a b :=
    Runs.setWord (by simp [Code.get, edge, word, evalW, a, i, hdst, State.charge, State.setW])
  have h₃ : Runs (.vset "cost" (.add (val "dist" vertex) (val "w" edge))) (b.charge 1) z :=
    Runs.setValue (by simp [b, a, l, v, trial, realOps, val, vertex, edge, word, evalV,
      evalW, State.charge, State.setW, hs.distance, hv, hval, Option.bind] <;> rfl)
  have htest : evalW b (get "settled" target) = some (s.wa "settled" i) := by
    simp [b, a, Code.get, target, word, evalW, State.setW, State.charge, hs.settled, hi']
  have hreach : evalW z (get "reach" target) = some (s.wa "reach" i) := by
    simp [z, b, a, Code.get, target, word, evalW, State.setV, State.setW, State.charge, hs.reach, hi']
  have finish (y : Memory) (hr : Runs (.ite (get "settled" target) .skip relaxOpen) b y)
      (hf : ScanFrame (relaxResult s v e) y) (he : y.w "edge" = e)
      (hv' : y.w "vertex" = v) (hcost : y.cost ≤ s.cost + 17) :
      ∃ t, Runs relax s t ∧ ScanFrame (relaxResult s v e) t ∧
        t.w "cursor" = s.wa "next" e ∧ t.w "vertex" = v ∧ t.cost ≤ s.cost + 18 := by
    have hn : (relaxResult s v e).wa "next" = s.wa "next" := by
      simp only [relaxResult]
      split <;> simp [commitLabel, State.storeW, State.storeV]
    have hnl : (relaxResult s v e).wlen = s.wlen := by
      simp only [relaxResult]
      split <;> rfl
    let t := (y.setW "cursor" (s.wa "next" e)).charge 1
    have h₄ : Runs (.wset "cursor" (get "next" edge)) y t :=
      Runs.setWord (by simp [Code.get, edge, word, evalW, he, hf.wlens, hnl, hnxt, hf.warray, hn])
    exact ⟨t, Runs.seq h₁ (Runs.seq h₂ (Runs.seq hr h₄)),
      hf.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by simp [t, State.setW, State.charge],
      by simpa [t, State.setW, State.charge] using hv',
      by change y.cost + 1 ≤ _; omega⟩
  have commit (x : Memory) (f : ScanFrame s x) (ht : x.w "target" = i)
      (hl : x.v "cost" = l) (he : x.w "edge" = e) (hx : x.w "vertex" = v) :
      Runs decrease x (decreased x) ∧ ScanFrame (commitLabel s i l) (decreased x) ∧
      (decreased x).w "edge" = e ∧ (decreased x).w "vertex" = v ∧
      (decreased x).cost ≤ x.cost + 10 := by
    have hb : i / s.w "width" < s.w "width" :=
      (Nat.div_lt_iff_lt_mul hs.positive).mpr (hi.trans_le hs.cover)
    have hqx := hs.frame f
    have hrun := run_decrease hqx.distance hqx.reach hqx.positive
      (by rw [ht, f.widthEq, f.wlens, hs.minimum]; exact hb)
      (by rwa [ht, f.nEq]) hqx.cap_one
      (by rw [ht, f.widthEq, f.nEq, f.warray]; exact hbest _ hb)
    have hsame : ScanFrame (commitLabel s i l) (commitLabel x (x.w "target") (x.v "cost")) := by
      constructor <;> simp [commitLabel, ht, hl, f.nEq, f.widthEq, f.warray, f.varray,
        f.wlens, f.vlens, f.capEq, State.storeW, State.storeV]
    exact ⟨hrun, hsame.trans (decreased_logical x),
      (hrun.word_unchanged (by simp [decrease, improveBest, seq, WritesOutside])).trans he,
      (hrun.word_unchanged (by simp [decrease, improveBest, seq, WritesOutside])).trans hx,
      decreased_cost x⟩
  by_cases hclosed : s.wa "settled" i = 0
  · have hbranch {y : Memory} (hy : Runs (.ite (get "reach" target) relaxKnown decrease) z y) :
        Runs (.ite (get "settled" target) .skip relaxOpen) b y :=
      Runs.branch (htest.trans (congrArg some hclosed)) (Runs.seq h₃ hy)
    by_cases hunseen : s.wa "reach" i = 0
    · obtain ⟨hd, hf, he, hv', hc⟩ := commit (z.charge 1)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
      refine finish _ (hbranch (Runs.branch (hreach.trans (congrArg some hunseen)) hd))
        ?_ he hv' ?_
      · simpa [relaxResult, i, v, l, hclosed, hunseen] using hf
      · change (decreased (z.charge 1)).cost ≤ _
        change (decreased (z.charge 1)).cost ≤ s.cost + 1 + 1 + 1 + 1 + 1 + 10 at hc
        omega
    · let k : ℕ := if s.va "dist" i ≤ l then 1 else 0
      let x := (((z.charge 1).setW "order" k).charge 1)
      have hcmp : Runs (.vle "order" (val "dist" target) cost) (z.charge 1) x :=
        run_relaxKnown (by change i < s.vlen "dist"; rwa [hs.distance]) hs.cap_one
      have hx : evalW x (word "order") = some k := rfl
      have hknown {y : Memory} (hy : Runs (.ite (word "order") .skip decrease) x y) :
          Runs (.ite (get "reach" target) relaxKnown decrease) z y :=
        Runs.branch hreach (by simpa [hunseen, relaxKnown, seq] using Runs.seq hcmp hy)
      by_cases hle : s.va "dist" i ≤ l
      · have hr := branchSkip (b := decrease) hx (by simp [k, hle])
        refine finish _ (hbranch (hknown hr)) ?_ rfl rfl ?_
        · have hf : ScanFrame s (x.charge 2) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          simpa [relaxResult, i, l, hclosed, hunseen, not_lt_of_ge hle] using hf
        · change s.cost + 1 + 1 + 1 + 1 + 1 + 1 + 2 ≤ s.cost + 17
          omega
      · obtain ⟨hd, hf, he, hv', hc⟩ := commit (x.charge 1)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
        have hr : Runs (.ite (word "order") .skip decrease) x (decreased (x.charge 1)) :=
          Runs.branch hx (by simpa [k, hle] using hd)
        refine finish _ (hbranch (hknown hr)) ?_ he hv' ?_
        · simpa [relaxResult, i, v, l, hclosed, hunseen, lt_of_not_ge hle] using hf
        · change (decreased (x.charge 1)).cost ≤ s.cost + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 10 at hc
          omega
  · refine finish _ (branchSkip htest hclosed) ?_ rfl rfl ?_
    · have hf : ScanFrame s (b.charge 2) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simpa [relaxResult, i, hclosed] using hf
    · change s.cost + 1 + 1 + 2 ≤ s.cost + 17
      omega

end BlockedSSSP
