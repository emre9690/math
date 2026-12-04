import Submission.Extraction

namespace BlockedSSSP

open Frontier.RAM Code
open scoped Code

abbrev Eligible (s : Memory) (i : ℕ) : Prop :=
  i < s.w "n" ∧ s.wa "reach" i ≠ 0 ∧ s.wa "settled" i = 0

private theorem picked_candidate (s : Memory) : (picked s).w "candidate" = s.w "candidate" := by
  by_cases he : s.w "best" = s.w "n" <;>
    by_cases hle : s.va "dist" (s.w "candidate") ≤ s.va "dist" (s.w "best") <;>
    simp [picked, he, hle, State.setW, State.charge]

theorem run_scanVertex {s : Memory} (hd : s.vlen "dist" = s.w "n")
    (hr : s.wlen "reach" = s.w "n") (hs : s.wlen "settled" = s.w "n")
    (hold : s.w "best" ≤ s.w "n") (hc : max 1 (s.w "candidate" + 1) < s.cap) :
    ∃ t, Runs scanVertex s t ∧ ScanFrame s t ∧ t.w "block" = s.w "block" ∧
      t.w "candidate" = s.w "candidate" + 1 ∧ t.cost ≤ s.cost + 8 ∧
      t.w "best" =
        if Eligible s (s.w "candidate") ∧
          (s.w "best" = s.w "n" ∨ s.va "dist" (s.w "candidate") ≤ s.va "dist" (s.w "best"))
        then s.w "candidate" else s.w "best" := by
  let i := s.w "candidate"
  have hieq : s.w "candidate" = i := rfl
  have h1 : 1 < s.cap := by omega
  have h0 : 0 < s.cap := by omega
  have hnext : s.w "candidate" + 1 < s.cap := by omega
  let inner := Stmt.ite (.lt candidate Code.n)
    (.ite (.load "reach" candidate) (.ite (.load "settled" candidate) .skip improveBest) .skip)
    .skip
  have finish (y : Memory) (run : Runs inner s y)
      (hf : ScanFrame s y) (hi : y.w "candidate" = i) (hb : y.w "block" = s.w "block")
      (hcost : y.cost ≤ s.cost + 7) :
      ∃ t, Runs scanVertex s t ∧ ScanFrame s t ∧ t.w "block" = s.w "block" ∧
        t.w "candidate" = i + 1 ∧ t.cost ≤ s.cost + 8 ∧ t.w "best" = y.w "best" := by
    let t := (y.setW "candidate" (i + 1)).charge 1
    have hinc : Runs (inc "candidate") y t := by
      exact ⟨1, by simp [t, inc, word, one, num, exec, evalW, fit, hi, hf.capEq, i, h1, hnext]⟩
    refine ⟨t, Runs.seq run hinc, hf.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hb, rfl, ?_, rfl⟩
    change y.cost + 1 ≤ _
    omega
  by_cases hi : i < s.w "n"
  · have hir : i < s.wlen "reach" := by simpa [hr] using hi
    have his : i < s.wlen "settled" := by simpa [hs] using hi
    have hid : i < s.vlen "dist" := by simpa [hd] using hi
    by_cases hreach : s.wa "reach" i = 0
    · let y := s.charge 3
      have hrun : Runs inner s y := by
        exact ⟨3, by simp [inner, y, Code.n, candidate, word, exec, evalW, fit,
          hieq, hi, hir, h1, hreach, State.charge, Nat.add_assoc]⟩
      obtain ⟨t, hrun, hf, hbl, hcand, hcost, hv⟩ :=
        finish y hrun (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl (by change s.cost + 3 ≤ _; omega)
      exact ⟨t, hrun, hf, hbl, hcand, hcost, by simpa [Eligible, hieq, hreach, y, State.charge] using hv⟩
    · by_cases hsettled : s.wa "settled" i = 0
      · let y := picked (s.charge 3)
        have hhold : s.w "best" = s.w "n" ∨ s.w "best" < s.vlen "dist" := by omega
        obtain ⟨f, hp⟩ := run_improveBest (s := s.charge 3) hid hhold h1
        have hrun : Runs inner s y := by
          refine ⟨f + 3, ?_⟩
          simpa [inner, y, Code.n, candidate, word, exec_ite, evalW, fit, hieq, hi, hir, his, h1,
            hreach, hsettled, State.charge, Nat.add_assoc] using hp
        have hcost : y.cost ≤ s.cost + 7 := by
          simpa [y, State.charge, Nat.add_assoc] using picked_cost_le (s.charge 3)
        have hf₀ : ScanFrame s (s.charge 3) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨t, hrun, hf, hbl, hcand, hcost, hv⟩ := finish y hrun
          (hf₀.trans (picked_frame _))
          (picked_candidate _) (picked_block _) hcost
        refine ⟨t, hrun, hf, hbl, hcand, hcost, hv.trans ?_⟩
        simpa [y, State.charge, Eligible, hieq, hi, hreach, hsettled] using picked_best (s := s.charge 3)
      · let y := s.charge 4
        have hrun : Runs inner s y := by
          exact ⟨4, by simp [inner, y, Code.n, candidate, word, exec, evalW, fit,
            hieq, hi, hir, his, h1, hreach, hsettled, State.charge, Nat.add_assoc]⟩
        obtain ⟨t, hrun, hf, hbl, hcand, hcost, hv⟩ :=
          finish y hrun (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl (by change s.cost + 4 ≤ _; omega)
        exact ⟨t, hrun, hf, hbl, hcand, hcost, by simpa [Eligible, hieq, hsettled, y, State.charge] using hv⟩
  · let y := s.charge 2
    have hrun : Runs inner s y := by
      exact ⟨2, by simp [inner, y, Code.n, candidate, word, exec, evalW, fit, hieq, hi, h0, charge_add]⟩
    obtain ⟨t, hrun, hf, hbl, hcand, hcost, hv⟩ :=
      finish y hrun (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl (by change s.cost + 2 ≤ _; omega)
    exact ⟨t, hrun, hf, hbl, hcand, hcost, by simpa [Eligible, hieq, hi, y, State.charge] using hv⟩

def RangeEligible (s : Memory) (first last i : ℕ) : Prop :=
  first ≤ i ∧ i < last ∧ Eligible s i

private theorem rangeBest_step {s : Memory} {first j old : ℕ} (hfirst : first ≤ j)
    (h : BestAmong s (RangeEligible s first j) old) :
    BestAmong s (RangeEligible s first (j + 1))
      (if Eligible s j ∧ (old = s.w "n" ∨ s.va "dist" j ≤ s.va "dist" old)
       then j else old) := by
  have step (i : ℕ) : RangeEligible s first (j + 1) i ↔
      RangeEligible s first j i ∨ (Eligible s j ∧ i = j) := by
    unfold RangeEligible
    constructor
    · rintro ⟨ha, hb, hc⟩
      by_cases hi : i = j
      · subst i; exact Or.inr ⟨hc, rfl⟩
      · exact Or.inl ⟨ha, by omega, hc⟩
    · rintro (⟨ha,hb,hc⟩ | ⟨hc,rfl⟩)
      · exact ⟨ha, by omega, hc⟩
      · exact ⟨hfirst, by omega, hc⟩
  by_cases hj : Eligible s j
  · have eq : RangeEligible s first (j + 1) = fun i => RangeEligible s first j i ∨ i = j :=
      funext fun i => propext (by rw [step]; tauto)
    have hcond (p : Prop) : (Eligible s j ∧ p) ↔ p := ⟨And.right, fun hp => ⟨hj, hp⟩⟩
    simpa only [eq, hcond] using h.offerVertex (new := j) (fun _ hq => hq.2.2.1)
  · have eq : RangeEligible s first (j + 1) = RangeEligible s first j :=
      funext fun i => propext (by rw [step]; simp [hj])
    simpa only [eq, hj, false_and, ite_false] using h

def repairTest : WExpr := candidate <ʷ (block +ʷ one) *ʷ width

theorem run_repairScan {s : Memory} {first last : ℕ}
    (hfirst : s.w "candidate" = first) (hle : first ≤ last)
    (hlast : (s.w "block" + 1) * s.w "width" = last)
    (start : s.w "best" = s.w "n") (hd : s.vlen "dist" = s.w "n")
    (hr : s.wlen "reach" = s.w "n") (hs : s.wlen "settled" = s.w "n")
    (hcap : max 1 (max last (s.w "block" + 1)) < s.cap) :
    ∃ t, Runs (.while repairTest scanVertex) s t ∧ ScanFrame s t ∧ t.w "block" = s.w "block" ∧
      BestAmong s (RangeEligible s first last) (t.w "best") ∧
      t.cost ≤ s.cost + 9 * (last - first) + 1 := by
  let I (k : ℕ) (t : Memory) := ∃ j,
    first ≤ j ∧ j + k = last ∧ ScanFrame s t ∧ t.w "candidate" = j ∧
    t.w "block" = s.w "block" ∧ BestAmong s (RangeEligible s first j) (t.w "best") ∧
    t.cost ≤ s.cost + 9 * (j - first)
  have h₁ : 1 < s.cap := by omega
  have h₀ : 0 < s.cap := by omega
  have hcLast : last < s.cap := by omega
  have hcBlock : s.w "block" + 1 < s.cap := by omega
  have test (t : Memory) (j : ℕ) (hf : ScanFrame s t)
      (hbl : t.w "block" = s.w "block") (hj : t.w "candidate" = j) :
      evalW t repairTest = some (if j < last then 1 else 0) := by
    by_cases h : j < last <;>
      simp [repairTest, candidate, block, width, one, num, word, evalW, fit, hbl, hf.widthEq,
        hj, hf.capEq, hlast, h₁, h₀, hcLast, hcBlock, h]
  have done (t : Memory) (ht : I 0 t) : evalW t repairTest = some 0 := by
    obtain ⟨j, _, hj, hf, hreg, hbl, _, _⟩ := ht
    simpa [show j = last by omega] using test t j hf hbl hreg
  have step (k : ℕ) (t : Memory) (ht : I (k + 1) t) :
      ∃ q u, evalW t repairTest = some q ∧ q ≠ 0 ∧ Runs scanVertex (t.charge 1) u ∧ I k u := by
    obtain ⟨j, hlow, hj, hf, hreg, hbl, hbest, hcost⟩ := ht
    have hrest : j < last := by omega
    have hbound : t.w "best" ≤ t.w "n" := by
      rw [hf.nEq]
      rcases hbest with ⟨he, _⟩ | ⟨hp, _⟩
      · exact he.le
      · exact hp.2.2.1.le
    have hfit : max 1 ((t.charge 1).w "candidate" + 1) < (t.charge 1).cap := by
      simp only [State.charge, hreg, hf.capEq]
      omega
    obtain ⟨u, hrun, hframe, hbl', hreg', hucost, hvalue⟩ := run_scanVertex
      (s := t.charge 1)
      (by simp [State.charge, hf.vlens, hf.nEq, hd])
      (by simp [State.charge, hf.wlens, hf.nEq, hr])
      (by simp [State.charge, hf.wlens, hf.nEq, hs]) hbound hfit
    have hframe' : ScanFrame t u := by
      rcases hframe with ⟨a,b,c,d,e,f,g⟩
      exact ⟨a,b,c,d,e,f,g⟩
    refine ⟨1, u, by simpa [hrest] using test t j hf hbl hreg, by decide, hrun,
      j + 1, by omega, by omega, hf.trans hframe', ?_, ?_, ?_, ?_⟩
    · simpa [State.charge, hreg] using hreg'
    · simpa [State.charge, hbl] using hbl'
    · rw [hvalue]
      simpa [Eligible, State.charge, hreg, hf.nEq, hf.warray, hf.varray] using rangeBest_step hlow hbest
    · change u.cost ≤ t.cost + 1 + 8 at hucost
      have hdiff : j + 1 - first = j - first + 1 := by omega
      rw [hdiff]
      omega
  have hinit : I (last - first) s := by
    exact ⟨first, le_rfl, by omega, ScanFrame.refl _, hfirst, rfl,
      Or.inl ⟨start, by intro i hi; exact Nat.not_lt_of_ge hi.1 hi.2.1⟩, by simp⟩
  obtain ⟨t, runs, j, _, hj, hf, _, hbl, hbest, hcost⟩ := Runs.countedLoop (I := I) done step hinit
  refine ⟨t.charge 1, runs, ?_, hbl, ?_, ?_⟩
  · rcases hf with ⟨a,b,c,d,e,f,g⟩
    exact ⟨a,b,c,d,e,f,g⟩
  · simpa [State.charge, show j = last by omega] using hbest
  · change t.cost + 1 ≤ _
    have he : j = last := by omega
    simpa only [he] using Nat.add_le_add_right hcost 1

theorem run_settle {s : Memory} (hv : s.w "vertex" < s.w "n") (hw : 0 < s.w "width")
    (cover : s.w "n" ≤ s.w "width" * s.w "width")
    (hd : s.vlen "dist" = s.w "n") (hr : s.wlen "reach" = s.w "n")
    (hs : s.wlen "settled" = s.w "n") (hb : s.wlen "minimum" = s.w "width")
    (hc : max 1 (s.w "width" * s.w "width") < s.cap) :
    let b := s.w "vertex" / s.w "width"
    let marked := s.storeW "settled" (s.w "vertex") 1
    ∃ t k, Runs settle s t ∧ ScanFrame (marked.storeW "minimum" b k) t ∧
      BestAmong marked (RangeEligible marked (b * s.w "width") ((b + 1) * s.w "width")) k ∧
      t.cost ≤ s.cost + 9 * s.w "width" + 6 := by
  let v := s.w "vertex"
  let w := s.w "width"
  let b := v / w
  let p := s.storeW "settled" v 1
  let a := p.charge 1
  let c := (a.setW "block" b).charge 1
  let d := (c.setW "candidate" (b*w)).charge 1
  let z := (d.setW "best" (s.w "n")).charge 1
  have hdiv : b < w := (Nat.div_lt_iff_lt_mul hw).mpr (hv.trans_le cover)
  have hwidth : w ≤ w * w := Nat.le_mul_self w
  have hsquare : w * w < s.cap := lt_of_le_of_lt (le_max_right ..) hc
  have hcap : 1 < s.cap := by omega
  have hcb : b + 1 < s.cap := by omega
  have hfirst : b * w < s.cap :=
    (Nat.mul_le_mul_right w hdiv.le).trans_lt hsquare
  have hlast : (b + 1) * w < s.cap :=
    (Nat.mul_le_mul_right w (by omega)).trans_lt hsquare
  have h₁ : Runs (.wstore "settled" vertex one) s a := by
    refine ⟨1, ?_⟩
    simp [a, p, v, vertex, one, word, num, exec, evalW, fit, hcap, hs, hv]
  have h₂ : Runs (.wset "block" (vertex /ʷ width)) a c := by
    refine ⟨1, ?_⟩
    simp [a, p, c, b, v, w, vertex, width, word, exec, evalW, State.charge, State.storeW,
      Nat.ne_of_gt hw]
  have h₃ : Runs (.wset "candidate" (block *ʷ width)) c d := by
    refine ⟨1, ?_⟩
    have hfirst' : (s.w "vertex" / s.w "width") * s.w "width" < s.cap := hfirst
    simp [a, p, c, d, b, v, w, block, width, word, exec, evalW, State.charge,
      State.setW, State.storeW, fit, hfirst']
  have h₄ : Runs (.wset "best" Code.n) d z := ⟨1, rfl⟩
  have hframe : ScanFrame p z := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have htest : max 1 (max ((b + 1) * w) (z.w "block" + 1)) < z.cap := by
    change max 1 (max ((b + 1) * w) (b + 1)) < s.cap
    omega
  obtain ⟨t, runs, ht, hb', hbest, hcost⟩ :=
    run_repairScan (s := z) (first := b*w) (last := (b+1)*w)
      rfl (Nat.mul_le_mul_right w (by omega)) rfl rfl hd hr hs htest
  let k := t.w "best"
  let r := (t.storeW "minimum" b k).charge 1
  have hfull := hframe.trans ht
  have h₅ : Runs (.wstore "minimum" block best) t r := by
    refine ⟨1, ?_⟩
    have hidx : b < t.wlen "minimum" := by
      rw [hfull.wlens]
      change b < s.wlen "minimum"
      rw [hb]
      exact hdiv
    have hbr : t.w "block" = b := hb'
    simp [r, k, block, best, word, exec, evalW, hidx, hbr]
  refine ⟨r, k, Runs.seq h₁ (Runs.seq h₂ (Runs.seq h₃ (Runs.seq h₄ (Runs.seq runs h₅)))),
    ⟨hfull.nEq, hfull.widthEq, ?_, hfull.varray, hfull.wlens, hfull.vlens, hfull.capEq⟩,
    ?_, ?_⟩
  · simp [r, State.storeW, State.charge, hfull.warray, p, b, v, w]
  · exact hbest
  · have he : (b + 1) * w - b * w = w := by rw [Nat.add_mul]; simp
    rw [he] at hcost
    change t.cost + 1 ≤ s.cost + 9 * w + 6
    change t.cost ≤ s.cost + 1 + 1 + 1 + 1 + 9*w + 1 at hcost
    omega

end BlockedSSSP
