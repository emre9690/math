import Submission.Loop
import Submission.Bounds

namespace BlockedSSSP

open Frontier Frontier.RAM Code

private def usedEdges (G : Graph) (closed : Finset (Fin G.n)) : Finset ℕ :=
  (Finset.range G.m).filter fun e => sources G e ∈ closed.image Fin.val

private theorem outEdges_card (G : Graph) (v : Fin G.n) :
    (outEdges G v).toFinset.card = (outEdges G v).length := by
  apply List.toFinset_card_of_nodup
  unfold outEdges outgoing
  exact (List.nodup_reverse.mpr List.nodup_range).filter _

private theorem usedEdges_insert {G : Graph} {closed : Finset (Fin G.n)} {v : Fin G.n}
    (hv : v ∉ closed) :
    (usedEdges G (insert v closed)).card = (usedEdges G closed).card + (outEdges G v).length := by
  classical
  have heq : usedEdges G (insert v closed) = usedEdges G closed ∪ (outEdges G v).toFinset := by
    ext e
    simp only [usedEdges, Finset.mem_filter, Finset.mem_range, Finset.image_insert,
      Finset.mem_insert, Finset.mem_union, List.mem_toFinset, outEdges, outgoing_mem]
    tauto
  have hd : Disjoint (usedEdges G closed) (outEdges G v).toFinset := by
    rw [Finset.disjoint_left]
    intro e he hv'
    have hh := (outgoing_mem.mp (List.mem_toFinset.mp hv')).2
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).2
    exact hv (Fin.ext (heq.trans hh) ▸ hu)
  rw [heq, Finset.card_union_of_disjoint hd, outEdges_card]

private theorem usedEdges_le (G : Graph) (closed : Finset (Fin G.n)) :
    (usedEdges G closed).card ≤ G.m := by
  simpa [usedEdges] using Finset.card_le_card
    (Finset.filter_subset (fun e => sources G e ∈ closed.image Fin.val) (Finset.range G.m))

private theorem run_loop {G : Graph} {s : Fin G.n} {closed : Finset (Fin G.n)} {r : Memory}
    (h : LoopState s closed r) :
    ∃ (t : Memory) (done : Finset (Fin G.n)), Runs (.while (word "running") iteration) r t ∧
      t.Solves G s ∧ (∀ v ∈ done, G.Reachable s v) ∧
      t.cost + (26 * blockWidth G.n + 20) * closed.card + 19 * (usedEdges G closed).card ≤
        r.cost + (26 * blockWidth G.n + 20) * (done.card + 1) + 19 * (usedEdges G done).card + 1 := by
  classical
  let K := 26 * blockWidth G.n + 20
  have hw : 0 < blockWidth G.n := blockWidth_pos _
  have aux (fuel : ℕ) {closed : Finset (Fin G.n)} {r : Memory}
      (h : LoopState s closed r) (hsize : G.n - closed.card = fuel) :
      ∃ (t : Memory) (done : Finset (Fin G.n)), Runs (.while (word "running") iteration) r t ∧
        t.Solves G s ∧ (∀ v ∈ done, G.Reachable s v) ∧
        t.cost + K * closed.card + 19 * (usedEdges G closed).card ≤
          r.cost + K * (done.card + 1) + 19 * (usedEdges G done).card + 1 := by
    induction fuel using Nat.strong_induction_on generalizing closed r with
    | h fuel ih =>
      have ht : evalW r (word "running") = some 1 := congrArg some h.running
      rcases run_iteration (h.charge 1) with ⟨t, hr, hstop, hsolve, hcost⟩ |
        ⟨v, t, hv, hr, hnext, hcost⟩
      · have he : evalW t (word "running") = some 0 := congrArg some hstop
        refine ⟨t.charge 1, closed, Runs.loopStep ht (by decide) hr (Runs.loopStop he),
          hsolve, h.reachable, ?_⟩
        rw [Nat.mul_add, Nat.mul_one]
        simp only [State.charge]
        change t.cost ≤ r.cost + 1 + 25 * blockWidth G.n + 20 at hcost
        dsimp [K]
        omega
      · have hcard : (insert v closed).card = closed.card + 1 := Finset.card_insert_of_notMem hv
        have hle : (insert v closed).card ≤ G.n := (closed_cardinals _ hnext.reachable).1
        have hlt : G.n - (insert v closed).card < fuel := by omega
        obtain ⟨z, done, hz, hsolve, hd, hb⟩ := ih _ hlt hnext rfl
        refine ⟨z, done, Runs.loopStep ht (by decide) hr hz, hsolve, hd, ?_⟩
        rw [hcard, Nat.mul_add, Nat.mul_one, usedEdges_insert hv, Nat.mul_add] at hb
        change t.cost ≤ r.cost + 1 + 25 * blockWidth G.n + 20 + _ at hcost
        dsimp [K] at hb ⊢
        omega
  exact aux _ h rfl

theorem exact_with_cost (G : Graph) (s : Fin G.n) :
    ∃ fuel t k, program.run fuel G s = some t ∧ t.Solves G s ∧
      k ≤ G.n ∧ k ≤ G.m + 1 ∧ t.cost ≤ workBudget G.n G.m k := by
  obtain ⟨r, hsetup, hi, hs, hq, hw, hr, hc, hl, hb⟩ := run_setup G s
  have hstate : LoopState s ∅ r :=
    ⟨hi, hs, hq, hw, hr, by simpa using hc, by simpa [hl] using (initial_invariant (s := s)), by simp⟩
  obtain ⟨t, done, ht, hsolve, hreach, hcost⟩ := run_loop hstate
  obtain ⟨fuel, hf⟩ := Runs.seq hsetup ht
  obtain ⟨hn, hm⟩ := closed_cardinals done hreach
  refine ⟨fuel, t, done.card, hf, hsolve, hn, hm, ?_⟩
  have he := usedEdges_le G done
  have he0 : (usedEdges G (∅ : Finset (Fin G.n))).card = 0 := by simp [usedEdges]
  have hmul : 20 * (done.card + 1) ≤ 20 * (G.n + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [Nat.add_mul, Nat.mul_assoc, he0, Finset.card_empty, Nat.mul_zero, Nat.add_zero] at hcost
  unfold workBudget
  rw [Nat.mul_add]
  omega

end BlockedSSSP
