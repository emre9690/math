import Submission.Execution

namespace BlockedSSSP

open Frontier.RAM

def pushEdge (s : Memory) : Memory :=
  let i := s.w "edge"
  let v := s.wa "src" i
  (((s.setW "target" v).storeW "next" i (s.wa "head" v)).storeW "head" v (i + 1))
    |>.setW "edge" (i + 1)

theorem run_buildEdge {s : Memory}
    (hsrc : s.w "edge" < s.wlen "src")
    (hnext : s.w "edge" < s.wlen "next")
    (hhead : s.wa "src" (s.w "edge") < s.wlen "head")
    (hcap : s.w "edge" + 1 < s.cap) :
    Runs Code.buildEdge s ((pushEdge s).charge 4) := by
  refine ⟨4, ?_⟩
  have h1 : 1 < s.cap := by omega
  simp [Code.buildEdge, Code.seq, Code.inc, Code.edge, Code.target, Code.get,
    Code.one, Code.num, Code.word, pushEdge, exec, evalW, fit, State.setW,
    State.storeW, State.charge, hsrc, hnext, hhead, hcap, h1, Nat.add_assoc]

def outgoing (src : ℕ → ℕ) (limit v : ℕ) : List ℕ :=
  (List.range limit).reverse.filter (fun i => src i = v)

theorem outgoing_mem {src : ℕ → ℕ} {limit v i : ℕ} :
    i ∈ outgoing src limit v ↔ i < limit ∧ src i = v := by
  simp [outgoing]

theorem outgoing_succ (src : ℕ → ℕ) (i v : ℕ) :
    outgoing src (i + 1) v =
      if src i = v then i :: outgoing src i v else outgoing src i v := by
  by_cases h : src i = v <;> simp [outgoing, List.range_succ, h]

def Linked (next : ℕ → ℕ) : List ℕ → ℕ → Prop
  | [], head => head = 0
  | i :: es, head => head = i + 1 ∧ Linked next es (next i)

theorem Linked.congrNext {a b : ℕ → ℕ} {es : List ℕ} {head : ℕ}
    (h : Linked a es head) (heq : ∀ i ∈ es, a i = b i) : Linked b es head := by
  induction es generalizing head with
  | nil => exact h
  | cons i es ih =>
    refine ⟨h.1, ?_⟩
    rw [← heq i (by simp)]
    exact ih h.2 (fun j hj => heq j (by simp [hj]))

def Indexed (src : ℕ → ℕ) (s : Memory) (limit n : ℕ) : Prop :=
  ∀ v < n, Linked (s.wa "next") (outgoing src limit v) (s.wa "head" v)

theorem push_index {s : Memory} {src : ℕ → ℕ} {i n : ℕ}
    (hi : s.w "edge" = i) (hsrc : s.wa "src" i = src i)
    (hidx : Indexed src s i n) :
    Indexed src (pushEdge s) (i + 1) n := by
  intro v hv
  have nxt (j : ℕ) : (pushEdge s).wa "next" j =
      if j = i then s.wa "head" (src i) else s.wa "next" j := by
    simp [pushEdge, State.setW, State.storeW, hi, hsrc]
  have hd : (pushEdge s).wa "head" v =
      if v = src i then i + 1 else s.wa "head" v := by
    simp [pushEdge, State.setW, State.storeW, hi, hsrc]
  have old := (hidx v hv).congrNext (b := (pushEdge s).wa "next") (by
    intro j hj
    have hne : j ≠ i := by
      have := (outgoing_mem.mp hj).1
      omega
    simp [nxt, hne])
  rw [outgoing_succ, hd]
  by_cases he : src i = v
  · rw [ite_eq_left he, ite_eq_left he.symm]
    refine ⟨rfl, ?_⟩
    rw [nxt, ite_eq_left rfl, he]
    exact old
  · have he' : v ≠ src i := Ne.symm he
    simpa only [he, he', ite_false] using old

private def adjStart (s : Memory) : Memory :=
  (((s.allocW "head" (s.w "n")).allocW "next" (s.w "m")).setW "edge" 0)
      |>.charge (s.w "n" + s.w "m" + 3)

structure AdjacencyFrame (base s : Memory) : Prop where
  words : ∀ x, x ≠ "edge" → x ≠ "target" → s.w x = base.w x
  wordsAt : ∀ a, a ≠ "head" → a ≠ "next" → s.wa a = base.wa a
  wordLengths : ∀ a, a ≠ "head" → a ≠ "next" → s.wlen a = base.wlen a
  vals : s.v = base.v
  valuesAt : s.va = base.va
  valueLengths : s.vlen = base.vlen
  cap : s.cap = base.cap

private theorem adjStart_frame (s : Memory) : AdjacencyFrame s (adjStart s) := by
  constructor <;> simp_all [adjStart, State.allocW, State.setW, State.charge]

private theorem AdjacencyFrame.push {base s : Memory} (h : AdjacencyFrame base s) :
    AdjacencyFrame base ((pushEdge s).charge 5) := by
  refine ⟨?_, ?_, h.wordLengths, h.vals, h.valuesAt, h.valueLengths, h.cap⟩
  · intro x hx he
    simpa [pushEdge, State.setW, State.storeW, State.charge, hx, he] using h.words x hx he
  · intro a ha hn
    simpa [pushEdge, State.setW, State.storeW, State.charge, ha, hn] using h.wordsAt a ha hn

private structure BuildInvariant (base s : Memory) (i : ℕ) : Prop where
  frame : AdjacencyFrame base s
  edge : s.w "edge" = i
  heads : s.wlen "head" = base.w "n"
  links : s.wlen "next" = base.w "m"
  index : Indexed (base.wa "src") s i (base.w "n")
  cost : s.cost = base.cost + base.w "n" + base.w "m" + 3 + 5 * i

private theorem adjStart_invariant (s : Memory) : BuildInvariant s (adjStart s) 0 := by
  refine ⟨adjStart_frame _, ?_, ?_, ?_, ?_, ?_⟩
  · simp [adjStart, State.setW, State.charge]
  · simp [adjStart, State.setW, State.charge, State.allocW]
  · simp [adjStart, State.setW, State.charge, State.allocW]
  · intro v _
    simp [outgoing, Linked, adjStart, State.setW, State.allocW, State.charge]
  · simp [adjStart, State.setW, State.allocW, State.charge, Nat.add_assoc]

private theorem buildAdjacency_loop {base s : Memory} {i : ℕ}
    (hs : BuildInvariant base s i) (hi : i ≤ base.w "m")
    (hsrcLen : base.wlen "src" = base.w "m")
    (hsrc : ∀ j < base.w "m", base.wa "src" j < base.w "n")
    (hcap : base.w "m" + 1 < base.cap) :
    ∃ r, Runs (.while (.lt Code.edge Code.m) Code.buildEdge) s (r.charge 1) ∧
      BuildInvariant base r (base.w "m") := by
  let I (left : ℕ) (t : Memory) := ∃ j, j + left = base.w "m" ∧ BuildInvariant base t j
  have endLoop (t : Memory) (ht : I 0 t) : evalW t (.lt Code.edge Code.m) = some 0 := by
    obtain ⟨j, hj, ht⟩ := ht
    have hm := ht.frame.words "m" (by decide) (by decide)
    have hz : 0 < base.cap := by omega
    simp [Code.edge, Code.m, Code.word, evalW, fit, ht.edge, hm, ht.frame.cap, hz,
      show j = base.w "m" by omega]
  have step (left : ℕ) (t : Memory) (ht : I (left + 1) t) : ∃ q r,
      evalW t (.lt Code.edge Code.m) = some q ∧ q ≠ 0 ∧
        Runs Code.buildEdge (t.charge 1) r ∧ I left r := by
    obtain ⟨j, hj, ht⟩ := ht
    have hjm : j < base.w "m" := by omega
    have hm := ht.frame.words "m" (by decide) (by decide)
    have hw := ht.frame.wordsAt "src" (by decide) (by decide)
    have hl := ht.frame.wordLengths "src" (by decide) (by decide)
    have ho : 1 < base.cap := by omega
    have hb : Runs Code.buildEdge (t.charge 1) ((pushEdge (t.charge 1)).charge 4) := by
      apply run_buildEdge <;> simp [State.charge, ht.edge, ht.frame.cap, ht.links, ht.heads,
        hw, hl, hsrcLen, hjm, hsrc j hjm]
      omega
    have he : (pushEdge (t.charge 1)).charge 4 = (pushEdge t).charge 5 := by
      simp [pushEdge, State.charge, State.setW, State.storeW, Nat.add_assoc]
      rfl
    rw [he] at hb
    refine ⟨1, _, ?_, by decide, hb, j + 1, by omega, ?_⟩
    · simp [Code.edge, Code.m, Code.word, evalW, fit, ht.edge, ht.frame.cap, hm, hjm, ho]
    · refine ⟨ht.frame.push, ?_, ?_, ?_, ?_, ?_⟩
      · simp [pushEdge, State.charge, State.setW, State.storeW, ht.edge]
      · exact ht.heads
      · exact ht.links
      · exact push_index ht.edge (congrFun hw _) ht.index
      · change t.cost + 5 = _
        rw [ht.cost]
        omega
  obtain ⟨t, hrun, j, hj, ht⟩ := Runs.countedLoop (I := I) endLoop step
    (k := base.w "m" - i) ⟨i, by omega, hs⟩
  exact ⟨t, hrun, by simpa [show j = base.w "m" by omega] using ht⟩

theorem run_buildAdjacency {s : Memory}
    (hsrcLen : s.wlen "src" = s.w "m")
    (hsrc : ∀ j < s.w "m", s.wa "src" j < s.w "n")
    (hcap : max (s.w "n") (s.w "m" + 1) < s.cap) :
    ∃ r, Runs Code.buildAdjacency s r ∧
      Indexed (s.wa "src") r (s.w "m") (s.w "n") ∧
      r.wlen "head" = s.w "n" ∧ r.wlen "next" = s.w "m" ∧
      AdjacencyFrame s r ∧ r.cost = s.cost + s.w "n" + 6 * s.w "m" + 4 := by
  let p := (s.allocW "head" (s.w "n")).charge (s.w "n" + 1)
  let q := (p.allocW "next" (s.w "m")).charge (s.w "m" + 1)
  have h₁ : Runs (.walloc "head" Code.n) s p := ⟨1, rfl⟩
  have h₂ : Runs (.walloc "next" Code.m) p q := ⟨1, rfl⟩
  have h0 : 0 < s.cap := by omega
  have h₃ : Runs (.wset "edge" Code.zero) q (adjStart s) := by
    refine ⟨1, ?_⟩
    simp [p, q, adjStart, Code.zero, Code.num, exec, evalW, fit, h0, State.charge,
      State.setW, State.allocW, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    omega
  obtain ⟨r, hloop, hr⟩ := buildAdjacency_loop (adjStart_invariant s) (Nat.zero_le _)
    hsrcLen hsrc (lt_of_le_of_lt (le_max_right ..) hcap)
  refine ⟨r.charge 1, Runs.seq h₁ (Runs.seq h₂ (Runs.seq h₃ hloop)),
    hr.index, hr.heads, hr.links, ?_, ?_⟩
  · rcases hr.frame with ⟨hw, hwa, hwl, hv, hva, hvl, hc⟩
    exact ⟨hw, hwa, hwl, hv, hva, hvl, hc⟩
  · change r.cost + 1 = _
    rw [hr.cost]
    omega

end BlockedSSSP
