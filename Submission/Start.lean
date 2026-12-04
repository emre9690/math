import Submission.Edges
import Submission.Setup

namespace BlockedSSSP

open Frontier Frontier.RAM Code
open scoped Code

theorem run_setup (G : Graph) (s : Fin G.n) :
    ∃ r, Runs setup (initState program G s) r ∧ Input G r ∧ QueueShape r ∧ QueueGood r ∧
      r.w "width" = blockWidth G.n ∧ r.w "running" = 1 ∧
      closedSet G r = ∅ ∧ labels G r = initialLabels s ∧
      r.cost ≤ 20 * (G.n + G.m + 1) := by
  let a := initState program G s
  let w := blockWidth G.n
  let b := (a.setW "width" w).charge (2 * w)
  have hn : 0 < G.n := Nat.zero_lt_of_lt s.isLt
  have hsquare : (G.n + 1) * (G.n + 1) ≤ (G.n + G.m + 2) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlarge : G.n + G.m + 2 ≤ (G.n + G.m + 2) ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_self _
  have hc : G.n * G.n + 1 < a.cap := by
    change _ < (G.n + G.m + 2) ^ 2
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hsquare
    omega
  have hcapm : max G.n (G.m + 1) < a.cap := by
    change _ < (G.n + G.m + 2) ^ 2
    rw [max_lt_iff]
    omega
  have hp : Runs chooseWidth a b := run_chooseWidth hn hc
  have hbm : b.w "m" = G.m := rfl
  have hsrc : b.wa "src" = sources G := by
    funext j
    simp [a, b, initState, sources, State.setW, State.charge]
  obtain ⟨c, hcRun, hidx, hhead, hnext, hframe, hcc⟩ :=
    run_buildAdjacency (s := b) rfl
      (fun j hj => by
        have hj' : j < G.m := hj
        change b.wa "src" j < G.n
        rw [hsrc]
        simpa [sources, hj'] using (G.src ⟨j, hj'⟩).isLt) hcapm
  have hcn : c.w "n" = G.n := hframe.words _ (by decide) (by decide)
  have hcs : c.w "s" = s := hframe.words _ (by decide) (by decide)
  have hcw : c.w "width" = w := hframe.words _ (by decide) (by decide)
  have hcp : c.cap = a.cap := hframe.cap
  have hsq : w * w < c.cap := by
    have hle : w * w ≤ G.n * G.n := Nat.mul_le_mul (blockWidth_le hn) (blockWidth_le hn)
    omega
  have hpw : 0 < w := blockWidth_pos _
  have hfit : max 1 (w * w) < c.cap := by omega
  have hfit' : max 1 w < c.cap := by
    have := Nat.le_mul_self w
    omega
  let d := queueMemory c
  let z := (filled d w).charge 1
  let r := seeded z
  have hd : Runs allocateQueue c d := run_allocateQueue (by omega)
  have hz : Runs (.while (block <ʷ width) fillBlock) d z := by
    have he : d.w "width" = w := hcw
    have hcf : max 1 (d.w "width") < d.cap := by rw [he]; exact hfit'
    simpa only [he] using run_fillQueue (s := d) rfl rfl hcf
  have hr : Runs seedQueue z r := by
    apply run_seedQueue
    · change 1 < c.cap; omega
    · change 0 < c.w "width"; rwa [hcw]
    · change c.w "s" < c.w "n"; rw [hcs, hcn]; exact s.isLt
    · change c.w "s" / c.w "width" < c.w "width"
      rw [hcs, hcw]
      exact block_index_lt s.isLt
  have hrn : r.w "n" = G.n := hcn
  have hwidth : r.w "width" = w := hcw
  have hhead' : r.wa "head" = c.wa "head" := by
    simp [r, z, d, seeded, filled, queueMemory, State.storeW, State.allocW, State.allocV, State.setW, State.charge]
  have hnext' : r.wa "next" = c.wa "next" := by
    simp [r, z, d, seeded, filled, queueMemory, State.storeW, State.allocW, State.allocV, State.setW, State.charge]
  refine ⟨r, Runs.seq hp (Runs.seq hcRun (Runs.seq hd (Runs.seq hz hr))),
    ?_, ?_, ?_, hcw, rfl, ?_, ?_, ?_⟩
  · refine ⟨hrn, ?_, ?_, hnext, hhead, ?_, ?_, ?_⟩
    · exact hframe.wordLengths _ (by decide) (by decide)
    · exact congrFun hframe.valueLengths "w"
    · intro e
      change c.wa "dst" e = _
      rw [hframe.wordsAt _ (by decide) (by decide)]
      simp [b, a, State.setW, State.charge, initState, e.isLt]
    · intro e
      change c.va "w" e = _
      rw [hframe.valuesAt]
      simp [b, a, State.setW, State.charge, initState, e.isLt]
    · intro u hu
      rw [hhead', hnext']
      simpa only [hsrc, hbm] using hidx u hu
  · exact ⟨by rwa [hwidth], by simpa only [hrn, hwidth] using blockWidth_sq G.n,
      rfl, rfl, rfl, rfl, by rw [hwidth]; exact hfit⟩
  · have he (i : ℕ) : Eligible r i ↔ i = (s : ℕ) := by
      by_cases hi : i = (s : ℕ)
      · subst i
        simp [Eligible, r, z, d, seeded, filled, queueMemory, State.storeW, State.allocW,
          State.allocV, State.setW, State.charge, hcs, hcn, s.isLt]
      · simp [Eligible, r, z, d, seeded, filled, queueMemory, State.storeW, State.allocW,
          State.allocV, State.setW, State.charge, hcs, hi]
    intro j hj
    have hj' : j < w := hwidth ▸ hj
    have hm : r.wa "minimum" j = if j = (s : ℕ) / w then s.val else G.n := by
      simp [r, z, d, seeded, filled, queueMemory, State.storeW, State.allocW,
        State.allocV, State.setW, State.charge, hcs, hcn, hcw, hj']
    rw [hm]
    split <;> rename_i hb
    · exact Or.inr ⟨⟨(he _).mpr rfl, by rw [hwidth, hb]⟩, fun u hu => by
          rw [(he u).mp hu.1]⟩
    · exact Or.inl ⟨hrn.symm, fun u hu => hb (by simpa [hwidth, (he u).mp hu.1] using hu.2.symm)⟩
  · ext u
    simp [closedSet, r, z, d, seeded, filled, queueMemory, State.storeW, State.allocW,
      State.allocV, State.setW, State.charge]
  · funext u
    by_cases hu : u = s
    · subst u
      simp [labels, State.label, initialLabels, r, z, d, seeded, filled, queueMemory,
        State.storeW, State.allocW, State.allocV, State.setW, State.charge, hcs, realOps]
    · have hv : (u : ℕ) ≠ s := fun h => hu (Fin.ext h)
      simp [labels, State.label, initialLabels, r, z, d, seeded, filled, queueMemory,
        State.storeW, State.allocW, State.allocV, State.setW, State.charge, hcs, hu, hv]
  · change c.cost + (3 * c.w "n" + c.w "width" + 5) + 3*w + 1 + 3 ≤ _
    change c.cost = 0 + 2*w + G.n + 6 * G.m + 4 at hcc
    have := blockWidth_le hn
    omega

end BlockedSSSP
