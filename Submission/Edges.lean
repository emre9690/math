import Submission.Labels

namespace BlockedSSSP

open Frontier Frontier.RAM Code
open scoped ENNReal

def sources (G : Graph) (e : ℕ) : ℕ :=
  if h : e < G.m then G.src ⟨e, h⟩ else 0

def outEdges (G : Graph) (v : Fin G.n) : List ℕ :=
  outgoing (sources G) G.m v

theorem outEdges_mem {G : Graph} {v : Fin G.n} {j : ℕ} :
    j ∈ outEdges G v ↔ ∃ h : j < G.m, G.src ⟨j, h⟩ = v := by
  rw [outEdges, outgoing_mem]
  constructor
  · rintro ⟨h, hv⟩
    exact ⟨h, Fin.ext (by simpa [sources, h] using hv)⟩
  · rintro ⟨h, hv⟩
    exact ⟨h, by simp [sources, h, hv]⟩

structure Input (G : Graph) (r : Memory) : Prop where
  count : r.w "n" = G.n
  dstLen : r.wlen "dst" = G.m
  valLen : r.vlen "w" = G.m
  nextLen : r.wlen "next" = G.m
  headLen : r.wlen "head" = G.n
  dst : ∀ e : Fin G.m, r.wa "dst" e = G.dst e
  weight : ∀ e : Fin G.m, r.va "w" e = G.w e
  linked : Indexed (sources G) r G.m G.n

theorem Input.frame {G : Graph} {s t : Memory} (h : Input G s) (f : ScanFrame s t) :
    Input G t := by
  refine ⟨f.nEq.trans h.count, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f.wlens]; exact h.dstLen
  · rw [f.vlens]; exact h.valLen
  · rw [f.wlens]; exact h.nextLen
  · rw [f.wlens]; exact h.headLen
  · intro e; rw [f.warray]; exact h.dst e
  · intro e; rw [f.varray]; exact h.weight e
  · intro v hv; rw [f.warray]; exact h.linked v hv

theorem Input.mark {G : Graph} {s : Memory} (h : Input G s) (v b k : ℕ) :
    Input G ((s.storeW "settled" v 1).storeW "minimum" b k) := by
  refine ⟨h.count, h.dstLen, h.valLen, h.nextLen, h.headLen, h.dst, h.weight, ?_⟩
  intro u hu
  simpa [State.storeW] using h.linked u hu

theorem Input.relax {G : Graph} {s : Memory} (h : Input G s) (v e : ℕ) :
    Input G (relaxResult s v e) := by
  obtain ⟨hwl, hvl, _⟩ := relax_lengths s v e
  refine ⟨by rw [relax_words]; exact h.count, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwl]; exact h.dstLen
  · rw [hvl]; exact h.valLen
  · rw [hwl]; exact h.nextLen
  · rw [hwl]; exact h.headLen
  · intro j; rw [relax_wa s v e "dst" (by decide) (by decide)]; exact h.dst j
  · intro j; rw [relax_va s v e "w" (by decide)]; exact h.weight j
  · intro u hu
    rw [relax_wa s v e "next" (by decide) (by decide),
      relax_wa s v e "head" (by decide) (by decide)]
    exact h.linked u hu

structure EdgeState {G : Graph} (s v : Fin G.n) (closed : Set (Fin G.n)) (r : Memory) : Prop where
  shape : QueueShape r
  queue : QueueGood r
  input : Input G r
  closedEq : closedSet G r = closed
  upper : ∀ u, G.dist s u ≤ labels G r u
  exactClosed : ∀ u ∈ closed, labels G r u = G.dist s u
  vertex : r.w "vertex" = v

theorem EdgeState.frame {G : Graph} {s v : Fin G.n} {closed : Set (Fin G.n)} {r t : Memory}
    (h : EdgeState s v closed r) (f : ScanFrame r t) (hv : t.w "vertex" = r.w "vertex") :
    EdgeState s v closed t :=
  ⟨h.shape.frame f, h.queue.frame f, h.input.frame f, (f.closed G).trans h.closedEq,
    by rw [f.labels]; exact h.upper, by rw [f.labels]; exact h.exactClosed, hv.trans h.vertex⟩

theorem EdgeState.relax {G : Graph} {s v : Fin G.n} {closed : Set (Fin G.n)} {r : Memory}
    (h : EdgeState s v closed r) {e : Fin G.m} (he : G.src e = v) (hv : v ∈ closed)
    (hfin : G.dist s v ≠ ⊤) :
    let t := relaxResult r v e
    EdgeState s v closed t ∧ labels G t = decreaseLabel (labels G r) e := by
  have hr : r.wa "reach" (G.src e) ≠ 0 := by
    intro hz
    apply hfin
    rw [← h.exactClosed v hv]
    simpa [he, labels, State.label] using hz
  have hl := relax_labels (s := s) (h.input.dst e) (h.input.weight e) hr h.upper
    (fun u hu => h.exactClosed u (h.closedEq ▸ hu))
  rw [he] at hl
  refine ⟨⟨h.shape.relax _ _, h.queue.relax (by rw [h.input.dst e, h.input.count]; exact (G.dst e).isLt),
    h.input.relax _ _, (relax_closed ..).trans h.closedEq, ?_, ?_, ?_⟩, hl⟩
  · rw [hl]; exact decreaseLabel_upper h.upper e
  · rw [hl]
    intro u hu
    exact (decreaseLabel_exact h.upper e (h.exactClosed u hu)).trans (h.exactClosed u hu)
  · rw [relax_words]; exact h.vertex

theorem run_edges {G : Graph} {s v : Fin G.n} {closed : Set (Fin G.n)} {r : Memory}
    {es : List ℕ} (h : EdgeState s v closed r) (hv : v ∈ closed) (hfin : G.dist s v ≠ ⊤)
    (hlink : Linked (r.wa "next") es (r.w "cursor"))
    (hout : ∀ i ∈ es, i ∈ outEdges G v) :
    ∃ t, Runs (.while (word "cursor") relax) r t ∧ EdgeState s v closed t ∧
      (∀ u, labels G t u ≤ labels G r u) ∧
      (∀ e : Fin G.m, e.val ∈ es → labels G t (G.dst e) ≤ labels G t v + G.w e) ∧
      t.cost ≤ r.cost + 19 * es.length + 1 := by
  induction es generalizing r with
  | nil =>
    exact ⟨r.charge 1, Runs.loopStop (congrArg some hlink),
      h.frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl,
      fun _ => le_rfl, by simp, by simp [State.charge]⟩
  | cons j es ih =>
    have hj := hout j (by simp)
    obtain ⟨hjlt, hsrc⟩ := outEdges_mem.mp hj
    let e : Fin G.m := ⟨j, hjlt⟩
    let x := r.charge 1
    have hx : EdgeState s v closed x := h.frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
    obtain ⟨y, hrun, hf, hycur, hyv, hycost⟩ := run_relax (s := x) (e := j)
      hlink.1 (by rw [hx.vertex, hx.input.count]; exact v.isLt)
      (by rwa [hx.input.dstLen]) (by rwa [hx.input.nextLen]) (by rwa [hx.input.valLen])
      (by change x.wa "dst" e < _; rw [hx.input.dst e, hx.input.count]; exact (G.dst e).isLt)
      hx.shape (fun b hb => hx.queue.le hb)
    obtain ⟨hr, hdec⟩ := hx.relax (e := e) hsrc hv hfin
    rw [hx.vertex] at hf
    have hyv' : y.w "vertex" = (relaxResult x v e).w "vertex" := by
      rw [relax_words]; exact hyv
    have hy := hr.frame hf hyv'
    have hnext : y.wa "next" = r.wa "next" := by
      rw [hf.warray, relax_wa _ _ _ "next" (by decide) (by decide)]
      rfl
    obtain ⟨t, ht, hstate, hle, hall, hcost⟩ :=
      ih hy (by rw [hnext, hycur]; exact hlink.2) (fun i hi => hout i (by simp [hi]))
    have hye : labels G y = decreaseLabel (labels G r) e := (hf.labels G).trans hdec
    refine ⟨t, Runs.loopStep (congrArg some hlink.1) (by omega : j+1 ≠ 0) hrun ht, hstate, ?_, ?_, ?_⟩
    · intro u
      exact (hle u).trans (by rw [hye]; exact decreaseLabel_le _ _ _)
    · intro i hi
      rcases List.mem_cons.mp hi with he | hi
      · have hie : i = e := Fin.ext he
        subst i
        rw [hstate.exactClosed v hv, ← h.exactClosed v hv]
        have hs : G.src e = v := hsrc
        exact (hle _).trans (by rw [hye]; simp [decreaseLabel, hs])
      · exact hall i hi
    · simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      change y.cost ≤ r.cost + 1 + 18 at hycost
      omega

end BlockedSSSP
