import Submission.Machine

namespace BlockedSSSP

open Frontier.RAM
open scoped NNReal

abbrev Memory := State ℝ≥0

def Runs (stmt : Stmt) (before after : Memory) : Prop :=
  ∃ fuel, exec realOps fuel stmt before = some after

namespace Runs

theorem skip (s : Memory) : Runs .skip s (s.charge 1) := ⟨1, rfl⟩

theorem setWord {s : Memory} {x : String} {e : WExpr} {a : ℕ}
    (h : evalW s e = some a) : Runs (.wset x e) s ((s.setW x a).charge 1) :=
  ⟨1, by simp [exec, h]⟩

theorem setValue {s : Memory} {x : String} {e : VExpr} {a : ℝ≥0}
    (h : evalV realOps s e = some a) : Runs (.vset x e) s ((s.setV x a).charge 1) :=
  ⟨1, by simp [exec, h, Option.bind]⟩

theorem compare {s : Memory} {x : String} {a b : VExpr} {p q : ℝ≥0}
    (ha : evalV realOps s a = some p) (hb : evalV realOps s b = some q)
    (hc : 1 < s.cap) : Runs (.vle x a b) s
      ((s.setW x (if p ≤ q then 1 else 0)).charge 1) := by
  have hz : 0 < s.cap := by omega
  refine ⟨1, ?_⟩
  simp only [exec, ha, hb, bind, pure, Option.bind_some]
  by_cases h : p ≤ q <;> simp [realOps, fit, h, hc, hz, Option.bind]

theorem seq {a b : Stmt} {s r t : Memory}
    (ha : Runs a s r) (hb : Runs b r t) : Runs (.seq a b) s t := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨max u v + 1, ?_⟩
  rw [exec_seq, exec_mono _ hu (le_max_left ..), Option.bind_some,
    exec_mono _ hv (le_max_right ..)]

theorem branch {c : WExpr} {a b : Stmt} {s t : Memory} {k : ℕ}
    (hc : evalW s c = some k)
    (h : Runs (if k ≠ 0 then a else b) (s.charge 1) t) :
    Runs (.ite c a b) s t := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f + 1, ?_⟩
  rw [exec_ite, hc, Option.bind_some]
  split <;> rename_i hk <;> simpa [hk] using hf

theorem loopStop {c : WExpr} {b : Stmt} {s : Memory}
    (hc : evalW s c = some 0) : Runs (.while c b) s (s.charge 1) := by
  exact ⟨1, by simp [exec_while, hc]⟩

theorem loopStep {c : WExpr} {b : Stmt} {s r t : Memory} {k : ℕ}
    (hc : evalW s c = some k) (hk : k ≠ 0)
    (hbody : Runs b (s.charge 1) r) (hnext : Runs (.while c b) r t) :
    Runs (.while c b) s t := by
  obtain ⟨u, hu⟩ := hbody
  obtain ⟨v, hv⟩ := hnext
  refine ⟨max u v + 1, ?_⟩
  rw [exec_while, hc, Option.bind_some, ite_eq_left hk, exec_mono _ hu (le_max_left ..),
    Option.bind_some, exec_mono _ hv (le_max_right ..)]

theorem countedLoop {c : WExpr} {b : Stmt} {I : ℕ → Memory → Prop}
    (exit : ∀ s, I 0 s → evalW s c = some 0)
    (step : ∀ k s, I (k + 1) s → ∃ q r, evalW s c = some q ∧ q ≠ 0 ∧
      Runs b (s.charge 1) r ∧ I k r)
    {k : ℕ} {s : Memory} (hs : I k s) :
    ∃ r, Runs (.while c b) s (r.charge 1) ∧ I 0 r := by
  induction k generalizing s with
  | zero => exact ⟨s, loopStop (exit s hs), hs⟩
  | succ k ih =>
    obtain ⟨q, r, hq, hne, hb, hr⟩ := step k s hs
    obtain ⟨t, hloop, ht⟩ := ih hr
    exact ⟨t, loopStep hq hne hb hloop, ht⟩

end Runs

theorem charge_add (s : Memory) (a b : ℕ) : (s.charge a).charge b = s.charge (a + b) := by
  simp [State.charge, Nat.add_assoc]

theorem setW_twice (s : Memory) (r : String) (a b : ℕ) :
    (s.setW r a).setW r b = s.setW r b := by
  simp only [State.setW]
  congr
  funext x
  by_cases hx : x = r <;> simp [hx]

def WritesOutside (x : String) : Stmt → Prop
  | .wset y _ | .vle y _ _ => x ≠ y
  | .seq a b | .ite _ a b => WritesOutside x a ∧ WritesOutside x b
  | .while _ b => WritesOutside x b
  | .call _ => False
  | _ => True

theorem Runs.word_unchanged {x : String} {c : Stmt} {s t : Memory}
    (hr : Runs c s t) (h : WritesOutside x c) : t.w x = s.w x := by
  obtain ⟨f, hf⟩ := hr
  induction f generalizing c s t with
  | zero => simp [exec] at hf
  | succ f ih =>
    cases c with
    | seq a b =>
      rw [exec_seq, Option.bind_eq_some_iff] at hf
      obtain ⟨r, h₁, h₂⟩ := hf
      exact (ih h.2 h₂).trans (ih h.1 h₁)
    | ite p a b =>
      rw [exec_ite, Option.bind_eq_some_iff] at hf
      obtain ⟨v, _, hv⟩ := hf
      split at hv
      · exact ih (s := s.charge 1) h.1 hv
      · exact ih (s := s.charge 1) h.2 hv
    | «while» p b =>
      rw [exec_while, Option.bind_eq_some_iff] at hf
      obtain ⟨v, _, hv⟩ := hf
      split at hv
      · rw [Option.bind_eq_some_iff] at hv
        obtain ⟨r, h₁, h₂⟩ := hv
        exact (ih (c := .while p b) h h₂).trans (ih (c := b) (s := s.charge 1) h h₁)
      · cases Option.some.inj hv
        rfl
    | call => contradiction
    | skip =>
      cases Option.some.inj hf
      rfl
    | wset name e =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff] at hf
      obtain ⟨v, _, hv⟩ := hf
      cases Option.some.inj hv
      simp [State.setW, State.charge, show x ≠ name from h]
    | vset name e =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff] at hf
      obtain ⟨v, _, hv⟩ := hf
      cases Option.some.inj hv
      rfl
    | vle name a b =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff] at hf
      obtain ⟨p, _, q, _, bit, _, hb⟩ := hf
      cases Option.some.inj hb
      simp [State.setW, State.charge, show x ≠ name from h]
    | wstore name i e | vstore name i e =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff] at hf
      obtain ⟨j, _, v, _, hv⟩ := hf
      split at hv
      · cases Option.some.inj hv
        rfl
      · simp at hv
    | walloc name n | valloc name n =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff] at hf
      obtain ⟨k, _, hk⟩ := hf
      cases Option.some.inj hk
      rfl

end BlockedSSSP
