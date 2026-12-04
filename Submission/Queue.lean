import Submission.Relax
import Submission.Repair

namespace BlockedSSSP

open Frontier.RAM

def EligibleBlock (s : Memory) (b i : ℕ) : Prop :=
  Eligible s i ∧ i / s.w "width" = b

def QueueGood (s : Memory) : Prop :=
  ∀ b < s.w "width", BestAmong s (EligibleBlock s b) (s.wa "minimum" b)

theorem QueueGood.le {s : Memory} (h : QueueGood s) {b : ℕ} (hb : b < s.w "width") :
    s.wa "minimum" b ≤ s.w "n" := by
  rcases h b hb with he | he
  · exact he.1.le
  · exact he.1.1.1.le

theorem BestAmong.transport {s t : Memory} {p q : ℕ → Prop} {k : ℕ}
    (h : BestAmong s p k) (hn : s.w "n" = t.w "n")
    (hp : ∀ u, p u ↔ q u)
    (hl : ∀ u v, p u → p v → s.va "dist" u ≤ s.va "dist" v →
      t.va "dist" u ≤ t.va "dist" v) : BestAmong t q k := by
  rcases h with h | h
  · exact Or.inl ⟨h.1.trans hn, fun u hu => h.2 u ((hp u).mpr hu)⟩
  · exact Or.inr ⟨(hp k).mp h.1, fun u hu => hl k u h.1 ((hp u).mpr hu)
      (h.2 u ((hp u).mpr hu))⟩

theorem QueueGood.frame {s t : Memory} (h : QueueGood s) (hf : ScanFrame s t) :
    QueueGood t := by
  intro b hb
  rw [hf.warray]
  exact (h b (hf.widthEq ▸ hb)).transport hf.nEq.symm
    (by intro u; simp [EligibleBlock, Eligible, hf.nEq, hf.warray, hf.widthEq])
    (by intros; rwa [hf.varray])

theorem QueueGood.global {s : Memory} (shape : QueueShape s) (h : QueueGood s) {k : ℕ}
    (best : BestAmong s (SeenBlock s (s.w "width")) k) : BestAmong s (Eligible s) k := by
  have pick (v : ℕ) (hv : Eligible s v) :
      ∃ u, SeenBlock s (s.w "width") u ∧ s.va "dist" u ≤ s.va "dist" v := by
    let b := v / s.w "width"
    have hb : b < s.w "width" :=
      (Nat.div_lt_iff_lt_mul shape.positive).mpr (hv.1.trans_le shape.cover)
    rcases h b hb with he | hm
    · exact (he.2 v ⟨hv, rfl⟩).elim
    · exact ⟨_, ⟨hm.1.1.1, b, hb, rfl⟩, hm.2 v ⟨hv, rfl⟩⟩
  rcases best with he | hm
  · exact Or.inl ⟨he.1, fun v hv => let ⟨u, hu, _⟩ := pick v hv; he.2 u hu⟩
  · obtain ⟨_, b, hb, he⟩ := hm.1
    have hk : Eligible s k := by
      rcases h b hb with ht | ht
      · exact (Nat.ne_of_lt hm.1.1 (he.symm.trans ht.1)).elim
      · exact he ▸ ht.1.1
    exact Or.inr ⟨hk, fun v hv => let ⟨u, hu, hle⟩ := pick v hv; (hm.2 u hu).trans hle⟩

theorem QueueGood.mark {s : Memory} (q : QueueGood s) (shape : QueueShape s)
    {v k : ℕ}
    (best : BestAmong (s.storeW "settled" v 1)
      (RangeEligible (s.storeW "settled" v 1) ((v / s.w "width") * s.w "width")
        ((v / s.w "width" + 1) * s.w "width")) k) :
    QueueGood ((s.storeW "settled" v 1).storeW "minimum" (v / s.w "width") k) := by
  let p := s.storeW "settled" v 1
  let c := v / s.w "width"
  let t := p.storeW "minimum" c k
  intro b hb
  by_cases he : b = c
  · subst b
    change BestAmong t (EligibleBlock t c) (t.wa "minimum" c)
    rw [show t.wa "minimum" c = k by simp [t, State.storeW]]
    refine best.transport rfl ?_ (fun _ _ _ _ h => h)
    intro u
    have hr := block_range_iff (width := s.w "width") (i := u) (b := c) shape.positive
    change RangeEligible p (c * s.w "width") ((c+1) * s.w "width") u ↔ EligibleBlock t c u
    have he : Eligible t u ↔ Eligible p u := by simp [Eligible, t, State.storeW]
    change (_ ∧ _ ∧ Eligible p u) ↔ (Eligible t u ∧ u / s.w "width" = c)
    rw [he, hr]
    tauto
  · change BestAmong t (EligibleBlock t b) (t.wa "minimum" b)
    rw [show t.wa "minimum" b = s.wa "minimum" b by simp [t, p, State.storeW, he]]
    refine (q b hb).transport rfl ?_ (fun _ _ _ _ h => h)
    intro u
    by_cases hu : u = v
    · subst u
      have hc : v / s.w "width" ≠ b := Ne.symm he
      simp [EligibleBlock, Eligible, t, p, State.storeW, hc]
    · simp [EligibleBlock, Eligible, t, p, State.storeW, hu]

theorem QueueGood.commit {s : Memory} {i : ℕ} {l : NNReal} (q : QueueGood s)
    (hi : i < s.w "n") (openVertex : s.wa "settled" i = 0)
    (lower : s.wa "reach" i ≠ 0 → l ≤ s.va "dist" i) :
    QueueGood (commitLabel s i l) := by
  classical
  let c := i / s.w "width"
  let old := s.wa "minimum" c
  let t := commitLabel s i l
  have hdist (u : ℕ) : t.va "dist" u = if u = i then l else s.va "dist" u := by
    simp [t, commitLabel, State.storeW, State.storeV]
  have hsame (b u : ℕ) (hu : u ≠ i) : EligibleBlock s b u ↔ EligibleBlock t b u := by
    simp [EligibleBlock, Eligible, t, commitLabel, State.storeW, State.storeV, hu]
  have hin : EligibleBlock t c i := by
    simp [EligibleBlock, Eligible, t, commitLabel, State.storeW, State.storeV, c, hi, openVertex]
  intro b hb
  change b < s.w "width" at hb
  by_cases he : b = c
  · subst b
    have key : t.wa "minimum" c =
        if old = s.w "n" ∨ t.va "dist" i ≤ t.va "dist" old then i else old := by
      simp [t, commitLabel, c, old, State.storeW] <;> rfl
    rw [key]
    rcases q c hb with hempty | hbest
    · have he : old = s.w "n" := hempty.1
      rw [ite_eq_left (Or.inl he)]
      refine Or.inr ⟨hin, fun u hu => ?_⟩
      by_cases hui : u = i
      · subst u; exact le_rfl
      · exact (hempty.2 _ ((hsame _ _ hui).mpr hu)).elim
    · have hmem : EligibleBlock t c old := by
        by_cases ho : old = i
        · simpa only [ho] using hin
        · exact (hsame _ _ ho).mp hbest.1
      have hle (u : ℕ) (hu : EligibleBlock t c u) (hne : u ≠ i) :
          t.va "dist" old ≤ t.va "dist" u := by
        have h := hbest.2 u ((hsame _ _ hne).mpr hu)
        rw [hdist u, ite_eq_right hne, hdist old]
        split <;> rename_i ho
        · exact (lower (ho ▸ hbest.1.1.2.1)).trans (ho ▸ h)
        · exact h
      split <;> rename_i hchoice
      · refine Or.inr ⟨hin, fun u hu => ?_⟩
        by_cases h : u = i
        · subst u; exact le_rfl
        · rcases hchoice with he | hc
          · exact (Nat.ne_of_lt hbest.1.1.1 he).elim
          · exact hc.trans (hle u hu h)
      · refine Or.inr ⟨hmem, fun u hu => ?_⟩
        by_cases h : u = i
        · subst u; exact le_of_not_ge (fun hge => hchoice (Or.inr hge))
        · exact hle u hu h
  · rw [show t.wa "minimum" b = s.wa "minimum" b by
      simp [t, commitLabel, State.storeW, State.storeV, c, he]]
    refine (q b hb).transport rfl (fun u => ?_) (fun u v hu hv hle => ?_)
    · by_cases hui : u = i
      · subst u
        have hbi : i / s.w "width" ≠ b := Ne.symm he
        simp [EligibleBlock, Eligible, t, commitLabel, State.storeW, State.storeV, hbi]
      · exact hsame _ _ hui
    · have hne (u : ℕ) (hu : EligibleBlock s b u) : u ≠ i := by
        intro h
        subst u
        exact he hu.2.symm
      change t.va "dist" u ≤ t.va "dist" v
      simpa [hdist, hne u hu, hne v hv] using hle

theorem QueueGood.relax {s : Memory} (q : QueueGood s) {e v : ℕ}
    (hi : s.wa "dst" e < s.w "n") : QueueGood (relaxResult s v e) := by
  simp only [relaxResult]
  split <;> rename_i h
  · exact q.commit hi h.1 (fun hn => h.2.elim (fun hz => (hn hz).elim) le_of_lt)
  · exact q

end BlockedSSSP
