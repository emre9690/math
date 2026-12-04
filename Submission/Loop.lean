import Submission.Start
import Submission.Counting

namespace BlockedSSSP

open Frontier Frontier.RAM Code
open scoped Code ENNReal

structure LoopState {G : Graph} (s : Fin G.n) (closed : Finset (Fin G.n)) (r : Memory) : Prop where
  input : Input G r
  shape : QueueShape r
  queue : QueueGood r
  width : r.w "width" = blockWidth G.n
  running : r.w "running" = 1
  marked : closedSet G r = closed
  distances : DistanceInvariant s closed (labels G r)
  reachable : ∀ v ∈ closed, G.Reachable s v

theorem LoopState.charge {G : Graph} {s : Fin G.n} {closed : Finset (Fin G.n)} {r : Memory}
    (h : LoopState s closed r) (k : ℕ) : LoopState s closed (r.charge k) := by
  rcases h with ⟨hi, hs, hq, hw, hr, hm, hd, he⟩
  exact ⟨⟨hi.count, hi.dstLen, hi.valLen, hi.nextLen, hi.headLen, hi.dst, hi.weight, hi.linked⟩,
    hs.frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hq, hw, hr, hm, hd, he⟩

theorem run_iteration {G : Graph} {s : Fin G.n} {closed : Finset (Fin G.n)} {r : Memory}
    (h : LoopState s closed r) :
    (∃ t, Runs iteration r t ∧ t.w "running" = 0 ∧ t.Solves G s ∧
      t.cost ≤ r.cost + 25 * blockWidth G.n + 20) ∨
    (∃ (v : Fin G.n) (t : Memory), v ∉ closed ∧ Runs iteration r t ∧
      LoopState s (insert v closed) t ∧
      t.cost ≤ r.cost + 25 * blockWidth G.n + 20 + 19 * (outEdges G v).length) := by
  classical
  let test := vertex =ʷ Code.n
  let body := Code.seq [settle, .wset "cursor" (Code.get "head" vertex), .while (word "cursor") relax]
  have hfit : max 1 (r.w "width") < r.cap :=
    (max_le_max le_rfl (Nat.le_mul_self _)).trans_lt h.shape.fits
  obtain ⟨a, ha, hf, hb, hca⟩ := run_chooseVertex h.shape.distance h.shape.minimum hfit
  have hn : a.w "n" = G.n := hf.nEq.trans h.input.count
  have h1 := (h.shape.frame hf).cap_one
  have h0 : 0 < a.cap := by omega
  have ht : evalW a test = some (if a.w "vertex" = a.w "n" then 1 else 0) := by
    by_cases he : a.w "vertex" = a.w "n" <;>
      simp [test, vertex, Code.n, word, evalW, fit, he, h0, h1]
  rcases h.queue.global h.shape hb with empty | best
  · have he : a.w "vertex" = a.w "n" := empty.1.trans hf.nEq.symm
    let t := ((a.charge 1).setW "running" 0).charge 1
    have hr : Runs (.wset "running" zero) (a.charge 1) t :=
      Runs.setWord (by simp [zero, num, evalW, fit, h0, State.charge])
    have hbranch : Runs (.ite test (.wset "running" zero) body) a t :=
      Runs.branch (k := 1) (by simpa [he] using ht) hr
    have hdone : ∀ v, ¬ Pending (↑closed : Set (Fin G.n)) (labels G r) v := by
      rw [← h.marked]
      exact fun v hv => empty.2 v ((eligible_iff h.input.count v).mpr hv)
    have hf' : ScanFrame r t := hf.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine Or.inl ⟨t, Runs.seq ha hbranch, rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hf'.wlens, h.shape.reach, h.input.count]
    · rw [hf'.vlens, h.shape.distance, h.input.count]
    · change G.IsSSSP s (labels G t)
      rw [hf'.labels]
      exact h.distances.finish hdone
    · change a.cost + 1 + 1 ≤ _
      rw [h.width] at hca
      omega
  · let v : Fin G.n := ⟨a.w "vertex", by rw [← h.input.count]; exact best.1.1⟩
    have hv : Eligible r v := best.1
    have hpend := (eligible_iff h.input.count v).mp hv
    have hv' : v ∉ closed := by simpa only [h.marked, Finset.mem_coe] using hpend.1
    have hd : labels G r v = G.dist s v := by
      apply h.distances.exactMinimum
      · simpa only [h.marked] using hpend
      · intro u hu
        rw [← h.marked] at hu
        have hu' := (eligible_iff h.input.count u).mpr hu
        exact label_le_of_eligible hv hu' (best.2 u hu')
    have hfin : G.dist s v ≠ ⊤ := hd ▸ hpend.2
    let x := a.charge 1
    have fx : ScanFrame r x := hf.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have sh := h.shape.frame fx
    have hi := h.input.frame fx
    have hvx : x.w "vertex" < x.w "n" := by rw [hi.count]; exact v.isLt
    obtain ⟨b, k, hs, fb, hbest, hcb⟩ :=
      run_settle hvx sh.positive sh.cover sh.distance sh.reach sh.settled sh.minimum sh.fits
    let p := (x.storeW "settled" v 1).storeW "minimum" (v.val / x.w "width") k
    have hfb : ScanFrame p b := fb
    have hpx : QueueShape p :=
      ⟨sh.positive, sh.cover, sh.distance, sh.reach, sh.settled, sh.minimum, sh.fits⟩
    have hq := ((h.queue.frame fx).mark sh hbest).frame hfb
    have hib := (hi.mark v (v.val / x.w "width") k).frame hfb
    have hvb : b.w "vertex" = v := hs.word_unchanged (by
      simp [settle, scanVertex, improveBest, inc, Code.seq, WritesOutside])
    let c := (b.setW "cursor" (b.wa "head" v)).charge 1
    have hcursor : Runs (.wset "cursor" (Code.get "head" vertex)) b c :=
      Runs.setWord (by simp [Code.get, vertex, word, evalW, hvb, hib.headLen, v.isLt])
    have fbc : ScanFrame b c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have fc := hfb.trans fbc
    have hl : labels G c = labels G r :=
      (fc.labels G).trans ((marked_labels G x v _ _).trans (fx.labels G))
    have hm : closedSet G c = insert v (↑closed : Set (Fin G.n)) := by
      rw [fc.closed, marked_closed, fx.closed, h.marked]
    have hs' : EdgeState s v (insert v (↑closed : Set (Fin G.n))) c := by
      refine ⟨hpx.frame fc, hq.frame fbc, hib.frame fbc, hm, ?_, ?_, hvb⟩
      · rw [hl]; exact h.distances.upper
      · rw [hl]
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact hd
        · exact h.distances.exactClosed u hu
    have hc : Linked (c.wa "next") (outEdges G v) (c.w "cursor") :=
      hib.linked v v.isLt
    obtain ⟨t, he, hst, hle, hout, hcost⟩ := run_edges hs'
      (by simp : v ∈ insert v (↑closed : Set (Fin G.n))) hfin hc (fun _ hu => hu)
    have hr : Runs body x t := Runs.seq hs (Runs.seq hcursor he)
    have hne : a.w "vertex" ≠ a.w "n" := Nat.ne_of_lt hvx
    have hb' : Runs (.ite test (.wset "running" zero) body) a t :=
      Runs.branch (k := 0) (by simpa [hne] using ht) hr
    refine Or.inr ⟨v, t, hv', Runs.seq ha hb', ⟨hst.input, hst.shape, hst.queue, ?_, ?_,
      hst.closedEq.trans (Finset.coe_insert v closed).symm, ?_, ?_⟩, ?_⟩
    · rw [(he.word_unchanged (by simp [relax, relaxOpen, relaxKnown, decrease, improveBest,
        Code.seq, WritesOutside])), show c.w "width" = x.w "width" from fc.widthEq,
        fx.widthEq, h.width]
    · exact (hr.word_unchanged (by simp [body, settle, scanVertex, inc, relax, relaxOpen,
        relaxKnown, decrease, improveBest, Code.seq, WritesOutside])).trans
        ((ha.word_unchanged (by simp [chooseVertex, scanBlock, inc, improveBest, Code.seq, WritesOutside])).trans h.running)
    · rw [Finset.coe_insert]
      refine h.distances.close hd (by rw [← hl]; exact hle) hst.upper ?_
      intro e hsrc
      exact hout e (outEdges_mem.mpr ⟨e.isLt, hsrc⟩)
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Graph.dist_ne_top_iff.mp hfin
      · exact h.reachable u hu
    · change t.cost ≤ b.cost + 1 + 19 * (outEdges G v).length + 1 at hcost
      change b.cost ≤ a.cost + 1 + 9 * a.w "width" + 6 at hcb
      rw [hf.widthEq, h.width] at hcb
      rw [h.width] at hca
      omega

end BlockedSSSP
