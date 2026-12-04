import Submission.Queue
import Submission.Distances

namespace BlockedSSSP

open Frontier Frontier.RAM
open scoped ENNReal

def closedSet (G : Graph) (r : Memory) : Set (Fin G.n) :=
  {v | r.wa "settled" v ≠ 0}

noncomputable def labels (G : Graph) (r : Memory) : Labels G :=
  fun v => r.label v

theorem ScanFrame.labels {r t : Memory} (h : ScanFrame r t) (G : Graph) :
    labels G t = labels G r := by
  funext v
  change t.label v = r.label v
  unfold State.label
  rw [h.warray, h.varray]

theorem ScanFrame.closed {r t : Memory} (h : ScanFrame r t) (G : Graph) :
    closedSet G t = closedSet G r := by
  change {v : Fin G.n | t.wa "settled" v ≠ 0} = {v : Fin G.n | r.wa "settled" v ≠ 0}
  rw [h.warray]

theorem eligible_iff {G : Graph} {r : Memory} (hn : r.w "n" = G.n) (v : Fin G.n) :
    Eligible r v ↔ Pending (closedSet G r) (labels G r) v := by
  simp [Eligible, Pending, closedSet, labels, State.label, hn, v.isLt, Ne, and_comm]

theorem label_le_of_eligible {G : Graph} {r : Memory} {u v : Fin G.n}
    (hu : Eligible r u) (hv : Eligible r v)
    (hle : r.va "dist" u ≤ r.va "dist" v) : labels G r u ≤ labels G r v := by
  simpa [labels, State.label, hu.2.1, hv.2.1] using hle

theorem marked_closed (G : Graph) (r : Memory) (v : Fin G.n) (b k : ℕ) :
    closedSet G ((r.storeW "settled" v 1).storeW "minimum" b k) =
      insert v (closedSet G r) := by
  ext u
  by_cases hu : u = v
  · subst u
    simp [closedSet, State.storeW]
  · have hn : (u : ℕ) ≠ v := fun h => hu (Fin.ext h)
    simp [closedSet, State.storeW, hn, hu]

theorem marked_labels (G : Graph) (r : Memory) (v b k : ℕ) :
    labels G ((r.storeW "settled" v 1).storeW "minimum" b k) = labels G r := by
  funext u
  simp [labels, State.label, State.storeW]

theorem relax_closed (G : Graph) (r : Memory) (v e : ℕ) :
    closedSet G (relaxResult r v e) = closedSet G r := by
  simp only [relaxResult]
  split <;> simp [closedSet, commitLabel, State.storeW, State.storeV]

theorem relax_labels {G : Graph} {s : Fin G.n} {r : Memory} {e : Fin G.m}
    (hdst : r.wa "dst" e = G.dst e) (hw : r.va "w" e = G.w e)
    (hsrc : r.wa "reach" (G.src e) ≠ 0)
    (upper : ∀ v, G.dist s v ≤ labels G r v)
    (exactClosed : ∀ v ∈ closedSet G r, labels G r v = G.dist s v) :
    labels G (relaxResult r (G.src e) e) = decreaseLabel (labels G r) e := by
  classical
  let i := G.dst e
  let l := trial r (G.src e) e
  have hsum : labels G r (G.src e) + G.w e = (l : ℝ≥0∞) := by
    simp [labels, State.label, hsrc, l, trial, hw, ENNReal.coe_add]
  simp only [relaxResult, hdst]
  split <;> rename_i h
  · funext u
    by_cases hu : u = i
    · subst u
      change labels G (commitLabel r i l) i = decreaseLabel (labels G r) e i
      rw [show decreaseLabel (labels G r) e i = min (labels G r i) (l : ℝ≥0∞) by
        simp [decreaseLabel, i, hsum]]
      have hmin : (l : ℝ≥0∞) ≤ labels G r i := by
        rcases h.2 with hz | hlt
        · have hi : r.wa "reach" i = 0 := hz
          simp [labels, State.label, hi]
        · by_cases hz : r.wa "reach" i = 0
          · simp [labels, State.label, hz]
          · simpa [labels, State.label, hz] using le_of_lt hlt
      rw [min_eq_right hmin]
      simp [labels, State.label, commitLabel, State.storeW, State.storeV]
    · have hn : (u : ℕ) ≠ i := fun he => hu (Fin.ext he)
      simp [labels, State.label, commitLabel, State.storeW, State.storeV, decreaseLabel, hu, hn, i]
  · by_cases hclosed : i ∈ closedSet G r
    · funext u
      by_cases hu : u = i
      · subst u; exact (decreaseLabel_exact upper e (exactClosed i hclosed)).symm
      · simp [decreaseLabel, i, hu]
    · have hz : r.wa "settled" i = 0 := by simpa [closedSet] using hclosed
      have hreach : r.wa "reach" i ≠ 0 := fun he => h ⟨hz, Or.inl he⟩
      have hle : r.va "dist" i ≤ l := le_of_not_gt (fun he => h ⟨hz, Or.inr he⟩)
      have hmin : labels G r i ≤ (l : ℝ≥0∞) := by
        simpa [labels, State.label, hreach] using hle
      funext u
      by_cases hu : u = i
      · subst u
        simp [decreaseLabel, i, hsum, min_eq_left (show labels G r (G.dst e) ≤ _ from hmin)]
      · simp [decreaseLabel, i, hu]

end BlockedSSSP
