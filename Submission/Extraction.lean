import Submission.Pick

namespace BlockedSSSP

open Frontier.RAM Code
open scoped Code

structure ScanFrame (base s : Memory) : Prop where
  nEq : s.w "n" = base.w "n"
  widthEq : s.w "width" = base.w "width"
  warray : s.wa = base.wa
  varray : s.va = base.va
  wlens : s.wlen = base.wlen
  vlens : s.vlen = base.vlen
  capEq : s.cap = base.cap

theorem ScanFrame.refl (s : Memory) : ScanFrame s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ScanFrame.trans {a b c : Memory} (h₁ : ScanFrame a b) (h₂ : ScanFrame b c) :
    ScanFrame a c :=
  ⟨h₂.nEq.trans h₁.nEq, h₂.widthEq.trans h₁.widthEq, h₂.warray.trans h₁.warray,
   h₂.varray.trans h₁.varray, h₂.wlens.trans h₁.wlens, h₂.vlens.trans h₁.vlens,
   h₂.capEq.trans h₁.capEq⟩

theorem picked_frame (s : Memory) : ScanFrame s (picked s) := by
  by_cases he : s.w "best" = s.w "n" <;>
    by_cases hle : s.va "dist" (s.w "candidate") ≤ s.va "dist" (s.w "best") <;>
    simp [picked, he, hle] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem picked_block (s : Memory) : (picked s).w "block" = s.w "block" := by
  by_cases he : s.w "best" = s.w "n" <;>
    by_cases hle : s.va "dist" (s.w "candidate") ≤ s.va "dist" (s.w "best") <;>
    simp [picked, he, hle, State.setW, State.charge]

theorem run_scanBlock {s : Memory}
    (hi : s.w "block" < s.wlen "minimum") (hd : s.vlen "dist" = s.w "n")
    (hold : s.w "best" ≤ s.w "n") (hn : s.w "block" + 1 < s.cap) :
    ∃ t, Runs scanBlock s t ∧ ScanFrame s t ∧ t.w "block" = s.w "block" + 1 ∧
      t.cost ≤ s.cost + 7 ∧
      t.w "best" =
        if s.wa "minimum" (s.w "block") < s.w "n" ∧
          (s.w "best" = s.w "n" ∨
            s.va "dist" (s.wa "minimum" (s.w "block")) ≤ s.va "dist" (s.w "best"))
        then s.wa "minimum" (s.w "block") else s.w "best" := by
  let j := s.wa "minimum" (s.w "block")
  let x := (s.setW "candidate" j).charge 1
  have hread : Runs (.wset "candidate" (get "minimum" block)) s x := by
    refine ⟨1, ?_⟩
    simp [x, j, Code.get, block, word, exec, evalW, hi]
  have hcap : 1 < s.cap := by omega
  have hz : 0 < s.cap := by omega
  have htest : evalW x (candidate <ʷ Code.n) = some (if j < s.w "n" then 1 else 0) := by
    by_cases hj : j < s.w "n" <;>
      simp [x, candidate, Code.n, word, evalW, fit, State.setW, State.charge, hj, hz, hcap]
  have finish (y : Memory) (hstep : Runs (.ite (candidate <ʷ Code.n) improveBest .skip) x y)
      (hframe : ScanFrame s y) (hblock : y.w "block" = s.w "block") (hcost : y.cost ≤ s.cost + 6) :
      ∃ t, Runs scanBlock s t ∧ ScanFrame s t ∧ t.w "block" = s.w "block" + 1 ∧
          t.cost ≤ s.cost + 7 ∧ t.w "best" = y.w "best" := by
    let t := (y.setW "block" (s.w "block" + 1)).charge 1
    have hinc : Runs (inc "block") y t := by
      refine ⟨1, ?_⟩
      simp [t, inc, word, one, num, exec, evalW, fit, hblock, hframe.capEq, hcap, hn]
    have hsame : ScanFrame y t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨t, Runs.seq hread (Runs.seq hstep hinc), hframe.trans hsame,
      by simp [t, State.setW, State.charge], by change y.cost + 1 ≤ _; omega, rfl⟩
  by_cases hj : j < s.w "n"
  · have ht : evalW x (candidate <ʷ Code.n) = some 1 := by simpa [hj] using htest
    let y := picked (x.charge 1)
    have hp : Runs improveBest (x.charge 1) y := by
      apply run_improveBest
      · change j < s.vlen "dist"
        simpa [hd] using hj
      · change s.w "best" = s.w "n" ∨ s.w "best" < s.vlen "dist"
        omega
      · exact hcap
    have hb : Runs (.ite (candidate <ʷ Code.n) improveBest .skip) x y :=
      Runs.branch ht (by simpa using hp)
    have hf : ScanFrame s (x.charge 1) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hc : y.cost ≤ s.cost + 6 := by
      simpa [y, x, State.charge, State.setW, Nat.add_assoc] using picked_cost_le (x.charge 1)
    obtain ⟨t, hrun, hframe, hidx, hcost, hbval⟩ := finish y hb
      (hf.trans (picked_frame _)) (picked_block _) hc
    refine ⟨t, hrun, hframe, hidx, hcost, hbval.trans ?_⟩
    simpa [y, x, j, hj, State.charge, State.setW] using (picked_best (s := x.charge 1))
  · have ht : evalW x (candidate <ʷ Code.n) = some 0 := by simpa [hj] using htest
    let y := x.charge 2
    have hs : Runs .skip (x.charge 1) y := ⟨1, by simp [y, exec, charge_add]⟩
    have hb : Runs (.ite (candidate <ʷ Code.n) improveBest .skip) x y :=
      Runs.branch ht (by simpa using hs)
    have hf : ScanFrame s y := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨t, hrun, hframe, hidx, hcost, hbval⟩ := finish y hb hf rfl
      (by change s.cost + 1 + 2 ≤ s.cost + 6; omega)
    refine ⟨t, hrun, hframe, hidx, hcost, hbval.trans ?_⟩
    simp [y, x, j, hj, State.setW, State.charge]

def SeenBlock (s : Memory) (j u : ℕ) : Prop :=
  u < s.w "n" ∧ ∃ b < j, s.wa "minimum" b = u

def BestAmong (s : Memory) (p : ℕ → Prop) (best : ℕ) : Prop :=
  (best = s.w "n" ∧ ∀ u, ¬ p u) ∨
    (p best ∧ ∀ u, p u → s.va "dist" best ≤ s.va "dist" u)

theorem BestAmong.offerVertex {s : Memory} {p : ℕ → Prop} {old new : ℕ}
    (h : BestAmong s p old) (valid : ∀ u, p u → u < s.w "n") :
    BestAmong s (fun u => p u ∨ u = new)
      (if old = s.w "n" ∨ s.va "dist" new ≤ s.va "dist" old then new else old) := by
  rcases h with ⟨he, hempty⟩ | ⟨hold, hmin⟩
  · rw [ite_eq_left (Or.inl he)]
    refine Or.inr ⟨Or.inr rfl, ?_⟩
    rintro u (hu | rfl)
    · exact (hempty _ hu).elim
    · exact le_rfl
  · split <;> rename_i hc
    · refine Or.inr ⟨Or.inr rfl, ?_⟩
      rintro u (hu | rfl)
      · rcases hc with he | hle
        · exact (Nat.ne_of_lt (valid _ hold) he).elim
        · exact hle.trans (hmin _ hu)
      · exact le_rfl
    · refine Or.inr ⟨Or.inl hold, ?_⟩
      rintro u (hu | rfl)
      · exact hmin _ hu
      · exact le_of_not_ge fun hle => hc (Or.inr hle)

theorem SeenBlock.succ_iff {s : Memory} {j u : ℕ} :
    SeenBlock s (j + 1) u ↔
      SeenBlock s j u ∨ (s.wa "minimum" j < s.w "n" ∧ u = s.wa "minimum" j) := by
  constructor
  · rintro ⟨hu, b, hb, he⟩
    by_cases h : b = j
    · subst b
      exact Or.inr ⟨he ▸ hu, he.symm⟩
    · exact Or.inl ⟨hu, b, by omega, he⟩
  · rintro (⟨hu, b, hb, he⟩ | ⟨hu, rfl⟩)
    · exact ⟨hu, b, by omega, he⟩
    · exact ⟨hu, j, by omega, rfl⟩

private theorem bestAcrossBlocks_step {s : Memory} {j old : ℕ}
    (h : BestAmong s (SeenBlock s j) old) :
    BestAmong s (SeenBlock s (j + 1))
      (if s.wa "minimum" j < s.w "n" ∧
          (old = s.w "n" ∨ s.va "dist" (s.wa "minimum" j) ≤ s.va "dist" old)
        then s.wa "minimum" j else old) := by
  by_cases hj : s.wa "minimum" j < s.w "n"
  · have eq : SeenBlock s (j + 1) = fun u => SeenBlock s j u ∨ u = s.wa "minimum" j :=
      funext fun u => propext (by simp only [SeenBlock.succ_iff, hj, true_and])
    simpa only [eq, hj, true_and] using
      h.offerVertex (new := s.wa "minimum" j) (fun _ hu => hu.1)
  · have eq : SeenBlock s (j + 1) = SeenBlock s j :=
      funext fun u => propext (by simp only [SeenBlock.succ_iff, hj, false_and, or_false])
    simpa only [eq, hj, false_and, ite_false] using h

theorem run_chooseVertex {s : Memory} (hd : s.vlen "dist" = s.w "n")
    (hw : s.wlen "minimum" = s.w "width") (hc : max 1 (s.w "width") < s.cap) :
    ∃ t, Runs chooseVertex s t ∧ ScanFrame s t ∧
      BestAmong s (SeenBlock s (s.w "width")) (t.w "vertex") ∧
      t.cost ≤ s.cost + 8 * s.w "width" + 4 := by
  let w := s.w "width"
  let a := (s.setW "best" (s.w "n")).charge 1
  let b := (a.setW "block" 0).charge 1
  let I (k : ℕ) (t : Memory) := ∃ j,
    j + k = w ∧ ScanFrame s t ∧ t.w "block" = j ∧
    BestAmong s (SeenBlock s j) (t.w "best") ∧ t.cost ≤ s.cost + 8 * j + 2
  have h₀ : 0 < s.cap := by omega
  have h₁ : 1 < s.cap := by omega
  have test (t : Memory) (j : ℕ) (hf : ScanFrame s t) (hb : t.w "block" = j) :
      evalW t (block <ʷ width) = some (if j < w then 1 else 0) := by
    by_cases hj : j < w <;>
      simp [block, width, word, evalW, fit, w, hf.widthEq, hf.capEq, hb, hj, h₀, h₁]
  have done (t : Memory) (ht : I 0 t) : evalW t (block <ʷ width) = some 0 := by
    obtain ⟨j, hj, hf, hb, _, _⟩ := ht
    simpa [show j = w by omega] using test t j hf hb
  have step (k : ℕ) (t : Memory) (ht : I (k + 1) t) :
      ∃ q u, evalW t (block <ʷ width) = some q ∧ q ≠ 0 ∧ Runs scanBlock (t.charge 1) u ∧ I k u := by
    obtain ⟨j, hj, hf, hb, hmin, hcost⟩ := ht
    have hjw : j < w := by omega
    have hbound : t.w "best" ≤ t.w "n" := by
      rw [hf.nEq]
      rcases hmin with ⟨he, _⟩ | ⟨hp, _⟩
      · exact he.le
      · exact hp.1.le
    have hsize : (t.charge 1).w "block" < (t.charge 1).wlen "minimum" := by
      simpa [State.charge, hb, hf.wlens, hw] using hjw
    have hdist : (t.charge 1).vlen "dist" = (t.charge 1).w "n" := by
      simp [State.charge, hf.vlens, hf.nEq, hd]
    have hfit : (t.charge 1).w "block" + 1 < (t.charge 1).cap := by
      have hcw : w < s.cap := lt_of_le_of_lt (le_max_right ..) hc
      simp only [State.charge, hb, hf.capEq]
      omega
    obtain ⟨u, hr, hframe, hblock, hucost, hbest⟩ :=
      run_scanBlock (s := t.charge 1) hsize hdist hbound hfit
    have hframe' : ScanFrame t u := by
      rcases hframe with ⟨a,b,c,d,e,f,g⟩
      exact ⟨a,b,c,d,e,f,g⟩
    refine ⟨1, u, by simpa [hjw] using test t j hf hb, by decide, hr,
      j + 1, by omega, hf.trans hframe', by simpa [State.charge, hb] using hblock, ?_, ?_⟩
    · rw [hbest]
      simpa [State.charge, hb, hf.warray, hf.nEq, hf.varray] using bestAcrossBlocks_step hmin
    · change u.cost ≤ t.cost + 1 + 7 at hucost
      omega
  have hinit : I w b := by
    refine ⟨0, by simp, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, Or.inl ⟨rfl, ?_⟩, ?_⟩
    · simp [SeenBlock]
    · simp [b, a, State.charge, State.setW, Nat.add_assoc]
  obtain ⟨r, hrun, j, hj, hf, _, hmin, hcost⟩ := Runs.countedLoop (I := I) done step hinit
  have hsetBest : Runs (.wset "best" Code.n) s a := ⟨1, rfl⟩
  have hsetBlock : Runs (.wset "block" Code.zero) a b := by
    exact ⟨1, by simp [b, zero, num, exec, evalW, fit, a, State.charge, State.setW, h₀]⟩
  let t := ((r.charge 1).setW "vertex" (r.w "best")).charge 1
  have hsetVertex : Runs (.wset "vertex" best) (r.charge 1) t := ⟨1, rfl⟩
  refine ⟨t, Runs.seq hsetBest (Runs.seq hsetBlock (Runs.seq hrun hsetVertex)),
    hf.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · simpa [t, State.charge, State.setW, show j = w by omega] using hmin
  · change r.cost + 1 + 1 ≤ _
    change j + 0 = w at hj
    change r.cost ≤ s.cost + 8 * j + 2 at hcost
    change _ ≤ s.cost + 8 * w + 4
    omega

end BlockedSSSP
