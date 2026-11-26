import Submission.Fast.HL.SuBase
import Submission.Fast.HL.TopMain

/-!
# The per-target step for the target loop

`suTgU`: from the target index `j` in `suJ` (= 1719) and `Cw n Nv · s` in `suCs` (= 1900), put `t = Cw n Nv · s + j`
in `tgt` and `t % P` in `tgTm`.  `suTg oc := suTgU; tgtC oc zaFnd`.  `suTrun`: the target program of the algorithm
(as in `fullRun`), `suPre`: `TgtPre` plus `suCs`.  `suTg_run`: the hypothesis `hT` of `main_code`.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

scoped notation "suJ" => (1719 : ℕ)
scoped notation "suCs" => (1900 : ℕ)

/-- The counts fixed for the whole run (all but the prime-dependent `W = P W1 + W2`). -/
structure SuK where
  F : ℕ
  L : ℕ
  N : ℕ
  MM : ℕ
  K : ℕ
  Kb : ℕ
  Lc : ℕ
  CL : ℕ
  CD : ℕ
  HB : ℕ
  m : ℕ
  h : ℕ
  cap : ℕ
  W1 : ℕ
  W2 : ℕ
  L' : ℕ
  k' : ℕ
  Ka : ℕ
  Lc2 : ℕ
  R : ℕ
  Ntr : ℕ
  Fmax : ℕ

def suTgU : Cm :=
  .seq (.asg tgt (.bin .add (.r suCs) (.r suJ))) (.asg tgTm (.bin .rem (.r tgt) (.r svP)))

def suTg (oc : Cm) : Cm := .seq suTgU (tgtC oc zaFnd)

/-- The target program `j` for the tie vector `u` and the prime `P`. -/
noncomputable def suTrun (w : ℕ) {n q d s : ℕ} (e : Fin n ≃ Co q d s) (k : SuK) (Nv : ℕ) (a : Fin n → ℤ) (tS : ℤ)
    (outA : (Fin n → Fin (Nv + 1)) → ℕ → ℕ → ℕ → Draw n → TOut n) (u : Fin n → Fin (Nv + 1)) (P j : ℕ) :
    Prog (BitVec w) Bool :=
  if hP : P = 0 then ret false else
    haveI : NeZero P := ⟨hP⟩
    targetRun (chkRun (w := w) e (cOf Nv a u) k.K k.N k.MM k.CL k.CD
        (outF e k.F k.L k.N k.MM ((tOf n Nv tS j : ℤ) : ZMod P) (cOf Nv a u)))
      (fun r => stage (w := w) n k.m k.h k.L' k.k' k.Ka k.Ntr (outA u P j r)) (fun φ => φ ∘ e) (decR P)

/-- What holds before and after every target, for `u` and `P`. -/
def suPre (E : Env) {n q d s : ℕ} (e : Fin n ≃ Co q d s) (k : SuK) (Nv : ℕ) (a : Fin n → ℤ) (cs : ℕ)
    (u : Fin n → Fin (Nv + 1)) (P : ℕ) (σ : St) : Prop :=
  ∃ hP : NeZero P, @TgtPre E P hP q d s n e k.F k.L (cOf Nv a u) k.N k.MM k.K k.Kb k.Lc k.CL k.CD k.HB k.m k.h
    k.cap (P * k.W1 + k.W2) k.L' k.k' k.Ka k.Lc2 k.R k.Ntr k.Fmax σ ∧ σ.reg suCs = cs

theorem su_not_PR_J : ¬ suPR suJ := by decide
theorem su_not_PR_tpJ : ¬ suPR tpJ := by decide
theorem su_not_PR_tpV : ¬ suPR tpV := by decide
theorem su_not_PR_tgt : ¬ suPR tgt := by decide
theorem su_not_PR_tgTm : ¬ suPR tgTm := by decide

theorem suPre_set {E : Env} {n q d s : ℕ} {e : Fin n ≃ Co q d s} {k : SuK} {Nv : ℕ} {a : Fin n → ℤ} {cs : ℕ}
    {u : Fin n → Fin (Nv + 1)} {P : ℕ} {σ : St} (H : suPre E e k Nv a cs u P σ) (y v : ℕ) (hy : ¬ suPR y)
    (hc : y ≠ suCs) : suPre E e k Nv a cs u P (σ.set y v) := by
  obtain ⟨hP, H, hc'⟩ := H
  refine ⟨hP, H.su_set y v hy, ?_⟩
  rw [St.set_reg, if_neg (Ne.symm hc)]; exact hc'

/-- The frame of `main_code` for `suPre`. -/
theorem suPre_hPs {E : Env} {n q d s : ℕ} (e : Fin n ≃ Co q d s) (k : SuK) (Nv : ℕ) (a : Fin n → ℤ) (cs : ℕ) :
    ∀ u P σ y v, (y = tpJ ∨ y = tpV ∨ y = suJ) → suPre E e k Nv a cs u P σ → suPre E e k Nv a cs u P (σ.set y v) := by
  intro u P σ y v hy H
  rcases hy with rfl | rfl | rfl
  · exact suPre_set H _ v su_not_PR_tpJ (by decide)
  · exact suPre_set H _ v su_not_PR_tpV (by decide)
  · exact suPre_set H _ v su_not_PR_J (by decide)

set_option maxRecDepth 100000 in
theorem su_tgt_wr_all : (wr (tgtC .skip zaFnd)).all (fun y => decide (y < 1800 ∨ 1900 < y)) = true := by
  decide +kernel

theorem su_tgtC_wr (oc : Cm) (y : ℕ) (h : y ∈ wr (tgtC oc zaFnd)) : y ∈ wr (tgtC .skip zaFnd) ∨ y ∈ wr oc := by
  simp only [tgtC, tgLp, tgSt, stageC, stBody, wr, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at h ⊢
  tauto

theorem suTg_wr (oc : Cm) (hwO : ∀ y ∈ wr oc, tgOR y) (y : ℕ) (h : y ∈ wr (suTg oc)) :
    y < 1800 ∨ 1900 < y := by
  simp only [suTg, suTgU, wr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl) | h
  · omega
  · omega
  rcases su_tgtC_wr oc y h with h | h
  · have := List.all_eq_true.mp su_tgt_wr_all y h; simpa using this
  · have := hwO y h; unfold tgOR at this; omega

theorem suTg_tpJ (oc : Cm) (hwO : ∀ y ∈ wr oc, tgOR y) : tpJ ∉ wr (suTg oc) := fun h => by
  have := suTg_wr oc hwO _ h; omega
theorem suTg_tpN (oc : Cm) (hwO : ∀ y ∈ wr oc, tgOR y) : tpN ∉ wr (suTg oc) := fun h => by
  have := suTg_wr oc hwO _ h; omega
theorem suTg_tpV (oc : Cm) (hwO : ∀ y ∈ wr oc, tgOR y) : tpV ∉ wr (suTg oc) := fun h => by
  have := suTg_wr oc hwO _ h; omega
theorem suJ_ne : suJ ≠ tpJ ∧ suJ ≠ tpN ∧ suJ ≠ tpV := by decide

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

theorem suTgU_den (σ : St) (cs j P : ℕ) (hc : σ.reg suCs = cs) (hj : σ.reg suJ = j) (hP : σ.reg svP = P)
    (hw : cs + j < 2 ^ E.w) (hPw : P < 2 ^ E.w) :
    den E suTgU σ = (.ok ((σ.set tgt (cs + j)).set tgTm ((cs + j) % P)), 8) := by
  have hj' : j < 2 ^ E.w := by omega
  have hc' : cs < 2 ^ E.w := by omega
  have e1 : den E (.asg tgt (.bin .add (.r suCs) (.r suJ))) σ = (.ok (σ.set tgt (cs + j)), 4) := by
    rw [al_asg (v := cs + j) rfl (by simp [ev, opv, hc, hj, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hc',
      Nat.mod_eq_of_lt hw])]; rfl
  have hlt : (cs + j) % P < 2 ^ E.w := lt_of_le_of_lt (Nat.mod_le _ _) hw
  rw [suTgU, den_seq_ok e1, al_asg (v := (cs + j) % P) rfl (by
    simp [ev, opv, hP, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hPw, Nat.mod_eq_of_lt hlt])]
  rfl

theorem su_zenc_nat (w x : ℕ) (h : x < 2 ^ w) : zenc w (x : ℤ) = x := by
  unfold zenc
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h)]; simp

include hρ in
/-- **The per-target step** meets the hypothesis `hT` of `main_code`. -/
theorem suTg_run {n q d s : ℕ} (e : Fin n ≃ Co q d s) (k : SuK) (Nv : ℕ) (a : Fin n → ℤ) (tS : ℤ) (cs : ℕ)
    (hcs : (cs : ℤ) = Cw n Nv * tS) (hcw : cs + n * Nv < 2 ^ E.w)
    (oc : Cm) (outA : (Fin n → Fin (Nv + 1)) → ℕ → ℕ → ℕ → Draw n → TOut n) (Cout : ℕ) (S : Finset ℕ)
    (hO : ∀ u P (_ : NeZero P), P ∈ S → ∀ j ≤ n * Nv, ∀ r < n,
      OSpec E n k.m k.h k.L' k.k' oc zaFnd (outA u P j r) Cout k.cap k.Fmax
        (oKeep E k.m k.h k.cap (P * k.W1 + k.W2) (cOf Nv a u) P (tOf n Nv tS j) (tOf n Nv tS j % P + r * P)))
    (hwO : ∀ y ∈ wr oc, tgOR y) (hsO : ∀ a ∈ sa oc, tgOR a) :
    ∀ u P, P ∈ S → ∀ j σ, suPre E e k Nv a cs u P σ → σ.reg suJ = j → j ≤ n * Nv →
      ∃ τ c, den E (suTg oc) σ = (.ok τ, c) ∧
        c ≤ 8 + tgTB q d n k.L k.N k.K k.Kb k.Lc k.CL k.HB k.m k.h k.Ka k.Lc2 k.R k.Ntr Cout k.Fmax ∧
        τ.pos = (runP (suTrun E.w e k Nv a tS outA u P j) ρw σ.pos).2 ∧
        τ.reg tgO = (if (runP (suTrun E.w e k Nv a tS outA u P j) ρw σ.pos).1 then 1 else 0) ∧
        suPre E e k Nv a cs u P τ ∧ τ.reg suJ = j := by
  intro u P hPS j σ ⟨hNZ, H, hc⟩ hj hjn
  have hP0 : P ≠ 0 := NeZero.ne P
  have hPw : P < 2 ^ E.w := H.G2.Pw
  have hw : cs + j < 2 ^ E.w := by
    have : j ≤ n * Nv := hjn
    omega
  have hvP : σ.reg svP = P := H.v_P
  have d1 := suTgU_den (E := E) σ cs j P hc hj hvP hw hPw
  set σ1 := (σ.set tgt (cs + j)).set tgTm ((cs + j) % P) with hσ1
  have H1 := (H.su_set tgt (cs + j) su_not_PR_tgt).su_set tgTm ((cs + j) % P) su_not_PR_tgTm
  set t : ℤ := tOf n Nv tS j with ht
  have htc : t = ((cs + j : ℕ) : ℤ) := by rw [ht, tOf, ← hcs]; push_cast; ring
  have hTm : σ1.reg tgTm = (t % P).toNat := by
    simp only [hσ1, St.set_reg, if_true, htc]
    rw [← Int.natCast_mod, Int.toNat_natCast]
  have htt : σ1.reg tgt = zenc E.w t := by
    simp only [hσ1, St.set_reg, show tgt ≠ tgTm by decide, if_false, if_true, htc]
    rw [su_zenc_nat _ _ hw]
  obtain ⟨τ, cst, dτ, hcst, hpos, hO', Hτ, hfr, -⟩ :=
    tgtC_run (E := E) ρw hρ e k.F k.L (cOf Nv a u) k.N k.MM k.K k.Kb k.Lc k.CL k.CD k.HB k.m k.h k.cap
      (P * k.W1 + k.W2) k.L' k.k' k.Ka k.Lc2 k.R k.Ntr k.Fmax oc zaFnd (outA u P j) Cout t
      ((t : ℤ) : ZMod P) rfl σ1 H1 (fun r hr => hO u P hNZ hPS j hjn r hr) hwO hsO (by decide) (by decide) hTm htt
  have hp1 : σ1.pos = σ.pos := by simp [hσ1]
  have hrun : suTrun E.w e k Nv a tS outA u P j = targetRun (chkRun (w := E.w) e (cOf Nv a u) k.K k.N k.MM k.CL
      k.CD (outF e k.F k.L k.N k.MM ((t : ℤ) : ZMod P) (cOf Nv a u)))
      (fun r => stage (w := E.w) n k.m k.h k.L' k.k' k.Ka k.Ntr (outA u P j r)) (fun φ => φ ∘ e) (decR P) := by
    simp only [suTrun, dif_neg hP0]; rfl
  refine ⟨τ, 8 + cst, by rw [suTg, den_seq_ok d1, dτ], by omega, ?_, ?_, ⟨hNZ, Hτ, ?_⟩, ?_⟩
  · rw [hrun, hpos, hp1]
  · rw [hrun, hO', hp1]
  · rw [hfr suCs (by right; decide)]; simp [hσ1, hc]
  · rw [hfr suJ (by right; decide)]; simp [hσ1, hj]

end

end SS.Fast.Impl.HL
