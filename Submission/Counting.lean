import Submission.Distances

namespace BlockedSSSP

open Frontier

variable {G : Graph} {s : Fin G.n}

theorem incoming_of_reachable {v : Fin G.n} (hv : G.Reachable s v) (hvs : v ≠ s) :
    ∃ e, G.dst e = v := by
  obtain ⟨walk, hw⟩ := hv
  let outside : Set (Fin G.n) := {u | u ≠ v}
  have hs : s ∈ outside := Ne.symm hvs
  have hnot : v ∉ outside := by simp [outside]
  obtain ⟨_, e, _, _, _, _, he, _⟩ := hw.exists_exit outside hs hnot
  exact ⟨e, by simpa [outside] using he⟩

theorem closed_cardinals (closed : Finset (Fin G.n))
    (reachable : ∀ v ∈ closed, G.Reachable s v) :
    closed.card ≤ G.n ∧ closed.card ≤ G.m + 1 := by
  classical
  have hn : closed.card ≤ G.n := by
    simpa using Finset.card_le_univ closed
  let edge (v : closed) (hv : (v : Fin G.n) ≠ s) : Fin G.m :=
    (incoming_of_reachable (reachable v v.property) hv).choose
  have he (v : closed) (hv : (v : Fin G.n) ≠ s) : G.dst (edge v hv) = v :=
    (incoming_of_reachable (reachable v v.property) hv).choose_spec
  let enc (v : closed) : Option (Fin G.m) :=
    if h : (v : Fin G.n) = s then none else some (edge v h)
  have hinj : Function.Injective enc := by
    intro a b hab
    apply Subtype.ext
    by_cases ha : (a : Fin G.n) = s <;> by_cases hb : (b : Fin G.n) = s
    · exact ha.trans hb.symm
    · simp [enc, ha, hb] at hab
    · simp [enc, ha, hb] at hab
    · have h := congrArg G.dst (show edge a ha = edge b hb by simpa [enc, ha, hb] using hab)
      rwa [he a ha, he b hb] at h
  exact ⟨hn, by simpa using Fintype.card_le_of_injective enc hinj⟩

end BlockedSSSP
