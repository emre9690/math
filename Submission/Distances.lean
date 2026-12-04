import Frontier.Spec

namespace BlockedSSSP

open Frontier
open scoped ENNReal NNReal

variable {G : Graph} {s : Fin G.n}

abbrev Labels (G : Graph) := Fin G.n → ℝ≥0∞

structure DistanceInvariant (s : Fin G.n) (closed : Set (Fin G.n)) (d : Labels G) : Prop where
  source : d s = 0
  upper : ∀ v, G.dist s v ≤ d v
  exactClosed : ∀ v ∈ closed, d v = G.dist s v
  relaxed : ∀ e, G.src e ∈ closed → d (G.dst e) ≤ d (G.src e) + G.w e

noncomputable def initialLabels (s : Fin G.n) : Labels G :=
  fun v => if v = s then 0 else ⊤

theorem initial_invariant : DistanceInvariant s ∅ (initialLabels s) where
  source := by simp [initialLabels]
  upper := by intro v; by_cases h : v = s <;> simp [initialLabels, h]
  exactClosed := by simp
  relaxed := by simp

def Pending (closed : Set (Fin G.n)) (d : Labels G) (v : Fin G.n) : Prop :=
  v ∉ closed ∧ d v ≠ ⊤

theorem DistanceInvariant.exactMinimum {d : Labels G} {closed : Set (Fin G.n)}
    (inv : DistanceInvariant s closed d) {u : Fin G.n} (hu : Pending closed d u)
    (best : ∀ v, Pending closed d v → d u ≤ d v) : d u = G.dist s u := by
  apply le_antisymm _ (inv.upper u)
  by_cases hs : s ∈ closed
  · have hfin : G.dist s u ≠ ⊤ := ne_top_of_le_ne_top hu.2 (inv.upper u)
    obtain ⟨p, hp, heq⟩ := Graph.exists_walk_eq_dist hfin
    obtain ⟨l, e, r, rfl, hl, hel, her, _⟩ := hp.exists_exit closed hs hu.1
    have hprefix : d (G.src e) ≤ (G.len l : ℝ≥0∞) :=
      (inv.exactClosed _ hel).le.trans (Graph.dist_le_len hl)
    have hdst : d (G.dst e) ≤ (G.len (l ++ e :: r) : ℝ≥0∞) := by
      rw [Graph.len_append, Graph.len_cons, ENNReal.coe_add, ENNReal.coe_add, ← add_assoc]
      calc d (G.dst e) ≤ d (G.src e) + G.w e := inv.relaxed e hel
        _ ≤ (G.len l : ℝ≥0∞) + G.w e := add_le_add_left hprefix _
        _ ≤ _ := le_self_add
    have hdstFin : d (G.dst e) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hdst
    exact (best _ ⟨her, hdstFin⟩).trans (hdst.trans_eq heq)
  · have h₀ : d u ≤ d s := best s ⟨hs, by simp [inv.source]⟩
    simpa [inv.source] using h₀.trans (show d s ≤ G.dist s u by simp [inv.source])

theorem DistanceInvariant.finish {d : Labels G} {closed : Set (Fin G.n)}
    (inv : DistanceInvariant s closed d) (done : ∀ v, ¬ Pending closed d v) :
    G.IsSSSP s d := by
  intro v
  refine le_antisymm (Graph.le_dist_of_relaxed inv.source ?_ v) (inv.upper v)
  intro e
  by_cases hc : G.src e ∈ closed
  · exact inv.relaxed e hc
  · have ht : d (G.src e) = ⊤ := by
      by_contra h
      exact done _ ⟨hc, h⟩
    simp [ht]

noncomputable def decreaseLabel (d : Labels G) (e : Fin G.m) : Labels G :=
  Function.update d (G.dst e) (min (d (G.dst e)) (d (G.src e) + G.w e))

theorem decreaseLabel_le (d : Labels G) (e : Fin G.m) (v : Fin G.n) :
    decreaseLabel d e v ≤ d v := by
  by_cases h : v = G.dst e
  · subst v; simp [decreaseLabel]
  · simp [decreaseLabel, h]

theorem decreaseLabel_upper {d : Labels G} (upper : ∀ v, G.dist s v ≤ d v)
    (e : Fin G.m) (v : Fin G.n) : G.dist s v ≤ decreaseLabel d e v := by
  by_cases h : v = G.dst e
  · subst v
    simpa [decreaseLabel] using
      (le_min (upper (G.dst e)) ((G.dist_edge s e).trans (add_le_add_left (upper (G.src e)) _)))
  · simpa [decreaseLabel, h] using upper v

theorem decreaseLabel_exact {d : Labels G} (upper : ∀ v, G.dist s v ≤ d v)
    (e : Fin G.m) {v : Fin G.n} (hv : d v = G.dist s v) :
    decreaseLabel d e v = d v :=
  le_antisymm (decreaseLabel_le d e v) (hv.le.trans (decreaseLabel_upper upper e v))

theorem DistanceInvariant.close {d d' : Labels G} {closed : Set (Fin G.n)}
    {u : Fin G.n} (inv : DistanceInvariant s closed d) (hu : d u = G.dist s u)
    (decreasing : ∀ v, d' v ≤ d v) (upper : ∀ v, G.dist s v ≤ d' v)
    (outgoing : ∀ e, G.src e = u → d' (G.dst e) ≤ d' u + G.w e) :
    DistanceInvariant s (insert u closed) d' := by
  have fixed (v : Fin G.n) (hv : d v = G.dist s v) : d' v = d v :=
    le_antisymm (decreasing v) (hv.le.trans (upper v))
  refine ⟨?_, upper, ?_, ?_⟩
  · exact (le_antisymm (decreasing s) (by rw [inv.source]; exact zero_le)).trans inv.source
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | h
    · exact (fixed _ hu).trans hu
    · exact (fixed _ (inv.exactClosed _ h)).trans (inv.exactClosed _ h)
  · intro e he
    rcases Set.mem_insert_iff.mp he with h | h
    · rw [h]
      exact outgoing e h
    · rw [fixed _ (inv.exactClosed _ h)]
      exact (decreasing _).trans (inv.relaxed e h)

end BlockedSSSP
