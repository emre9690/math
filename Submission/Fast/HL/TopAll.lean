import Submission.Fast.HL.AlGl
import Submission.Fast.Assembly.Full

/-!
# All targets on the machine

`allC qJ qV tg`: for `j = 0 … N-1` (`N` in `tpN`), put `j` in `qJ`, run the per-target routine `tg`, and OR its
result bit `qV` into `tpV`.  `allC_den`: given that `tg` runs the target program `trun j` (in tape position and
result) and keeps a predicate `Pre`, `allC` runs `allRun Nv n trun`.  Registers 1800–1802.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "tpJ" => (1800 : ℕ)
scoped notation "tpN" => (1801 : ℕ)
scoped notation "tpV" => (1802 : ℕ)

def tpBody (qJ qV : ℕ) (tg : Cm) : Cm :=
  .seq (.asg qJ (.r tpJ)) (.seq tg (.asg tpV (.bin .or (.r tpV) (.r qV))))

def allC (qJ qV : ℕ) (tg : Cm) : Cm := .seq (.asg tpV (.k 0)) (.rep tpJ tpN (tpBody qJ qV tg))

/-- Running the targets `0 … k-1`: the OR of their verdicts and the tape position after them. -/
def tpSt {w : ℕ} (tr : ℕ → Prog (BitVec w) Bool) (ρ : ℕ → BitVec w) (r0 : ℕ) : ℕ → Bool × ℕ
  | 0 => (false, r0)
  | k + 1 => ((tpSt tr ρ r0 k).1 || (runP (tr k) ρ (tpSt tr ρ r0 k).2).1, (runP (tr k) ρ (tpSt tr ρ r0 k).2).2)

theorem tp_seqL {w : ℕ} (tr : ℕ → Prog (BitVec w) Bool) (ρ : ℕ → BitVec w) (r0 N : ℕ) :
    ∀ m k, k + m = N →
      ((tpSt tr ρ r0 k).1 || ((runP (seqL (List.range' k m) tr) ρ (tpSt tr ρ r0 k).2).1.any fun r => r.2)) =
          (tpSt tr ρ r0 N).1 ∧
        (runP (seqL (List.range' k m) tr) ρ (tpSt tr ρ r0 k).2).2 = (tpSt tr ρ r0 N).2
  | 0, k, hk => by subst hk; simp [seqL]
  | m + 1, k, hk => by
    obtain ⟨h1, h2⟩ := tp_seqL tr ρ r0 N m (k + 1) (by omega)
    simp only [List.range'_succ, seqL, runP_bind, runP_ret, List.any_cons] at h1 h2 ⊢
    simp only [tpSt] at h1 h2
    refine ⟨?_, h2⟩
    rw [← h1, Bool.or_assoc]

theorem runP_allRun {w : ℕ} (Nv n : ℕ) (tr : ℕ → Prog (BitVec w) Bool) (ρ : ℕ → BitVec w) (r0 : ℕ) :
    runP (allRun Nv n tr) ρ r0 = tpSt tr ρ r0 (n * Nv + 1) := by
  obtain ⟨h1, h2⟩ := tp_seqL tr ρ r0 (n * Nv + 1) (n * Nv + 1) 0 (by omega)
  simp only [tpSt, Bool.false_or] at h1 h2
  unfold allRun
  rw [runP_bind, runP_ret, List.range_eq_range', h1, h2]; rfl

theorem tp_or (a b : Bool) : ((if a then 1 else 0) ||| (if b then 1 else 0) : ℕ) = if (a || b) then 1 else 0 := by
  cases a <;> cases b <;> rfl

section
variable {E : Env} (ρw : ℕ → BitVec E.w)

/-- All targets on the machine. -/
theorem allC_den {n Nv : ℕ} (qJ qV Ct : ℕ) (tg : Cm) (u : Fin n → Fin (Nv + 1)) (P : ℕ)
    (Pre : (Fin n → Fin (Nv + 1)) → ℕ → St → Prop)
    (trun : (Fin n → Fin (Nv + 1)) → ℕ → ℕ → Prog (BitVec E.w) Bool)
    (hT : ∀ j σ, Pre u P σ → σ.reg qJ = j → j ≤ n * Nv → ∃ τ c, den E tg σ = (.ok τ, c) ∧ c ≤ Ct ∧
      τ.pos = (runP (trun u P j) ρw σ.pos).2 ∧ τ.reg qV = (if (runP (trun u P j) ρw σ.pos).1 then 1 else 0) ∧
      Pre u P τ ∧ τ.reg qJ = j)
    (hPs : ∀ σ y v, (y = tpJ ∨ y = tpV ∨ y = qJ) → Pre u P σ → Pre u P (σ.set y v))
    (hJ : tpJ ∉ wr tg) (hNn : tpN ∉ wr tg) (hV : tpV ∉ wr tg)
    (hjJ : qJ ≠ tpJ) (hjN : qJ ≠ tpN) (hjV : qJ ≠ tpV)
    (σ : St) (hw : 1 ≤ E.w) (hNw : n * Nv + 1 < 2 ^ E.w) (hN : σ.reg tpN = n * Nv + 1) (hP : Pre u P σ) :
    ∃ τ c, den E (allC qJ qV tg) σ = (.ok τ, c) ∧ c ≤ (n * Nv + 1) * (Ct + 9) + 5 ∧
      τ.pos = (runP (allRun Nv n (trun u P)) ρw σ.pos).2 ∧
      τ.reg tpV = (if (runP (allRun Nv n (trun u P)) ρw σ.pos).1 then 1 else 0) ∧ Pre u P τ ∧
      τ.reg tpN = n * Nv + 1 := by
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have ha : den E (.asg tpV (.k 0)) σ = (.ok (σ.set tpV 0), ecost (.k 0) + 1) := al_asg rfl (by simp [ev])
  set σ1 := σ.set tpV 0 with hσ1
  have hN1 : σ1.reg tpN < 2 ^ E.w := by simp [hσ1, hN, hNw]
  let I : ℕ → St → Prop := fun k τ => Pre u P τ ∧ τ.pos = (tpSt (trun u P) ρw σ.pos k).2 ∧
    τ.reg tpV = (if (tpSt (trun u P) ρw σ.pos k).1 then 1 else 0) ∧ τ.reg tpN = n * Nv + 1
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := tpBody qJ qV tg) (c := tpJ) (n := tpN) hN1 (Ct + 6) I
    ⟨hPs σ tpV 0 (Or.inr (Or.inl rfl)) hP, by simp [hσ1, tpSt], by simp [hσ1, tpSt], by simp [hσ1, hN]⟩
    (by
      intro k hk τ ⟨hτP, hτp, hτV, hτN⟩
      have hk' : k < n * Nv + 1 := by simpa [hσ1, hN] using hk
      have hkw : k < 2 ^ E.w := by omega
      have e1 : den E (.asg qJ (.r tpJ)) (τ.set tpJ k) = (.ok ((τ.set tpJ k).set qJ k), 2) :=
        al_asg rfl (by simp [ev, Nat.mod_eq_of_lt hkw])
      set τ1 := (τ.set tpJ k).set qJ k with hτ1
      have hP1 : Pre u P τ1 := hPs _ _ _ (Or.inr (Or.inr rfl)) (hPs _ _ _ (Or.inl rfl) hτP)
      obtain ⟨τ2, c2, hd2, hc2, hp2, hv2, hP2, hj2⟩ := hT k τ1 hP1 (by simp [hτ1]) (by omega)
      have fr := den_frame tg τ1 τ2 (by rw [hd2])
      have hV2 : τ2.reg tpV = (if (tpSt (trun u P) ρw σ.pos k).1 then 1 else 0) := by
        rw [fr tpV hV]; simp [hτ1, hτV, Ne.symm hjV]
      have hN2 : τ2.reg tpN = n * Nv + 1 := by rw [fr tpN hNn]; simp [hτ1, hτN, Ne.symm hjN]
      have hpos1 : τ1.pos = (tpSt (trun u P) ρw σ.pos k).2 := by simp [hτ1, hτp]
      have hlt : ∀ b : Bool, (if b then 1 else 0 : ℕ) < 2 ^ E.w := fun b => by cases b <;> simp <;> omega
      have e3 : den E (.asg tpV (.bin .or (.r tpV) (.r qV))) τ2 =
          (.ok (τ2.set tpV (if (tpSt (trun u P) ρw σ.pos (k + 1)).1 then 1 else 0)), 4) := by
        refine al_asg rfl ?_
        simp only [ev, opv, hV2, hv2]
        rw [Nat.mod_eq_of_lt (hlt _), Nat.mod_eq_of_lt (hlt _), tp_or, Nat.mod_eq_of_lt (hlt _)]
        simp [tpSt, hpos1]
      refine ⟨τ2.set tpV (if (tpSt (trun u P) ρw σ.pos (k + 1)).1 then 1 else 0), 2 + (c2 + 4), ?_, by omega, hPs _ _ _ (Or.inr (Or.inl rfl)) hP2, ?_, by simp, ?_⟩
      · rw [tpBody, den_seq_ok e1, den_seq_ok hd2, e3]
      · simp only [St.set_pos, hp2, hpos1, tpSt]
      · simp [hN2])
  have hN' : σ1.reg tpN = n * Nv + 1 := by simp [hσ1, hN]
  rw [hN'] at hr hc hI
  obtain ⟨hIP, hIp, hIV, hIN⟩ := hI
  refine ⟨τ.set tpJ (n * Nv + 1), ecost (.k 0) + 1 + c', ?_, ?_, ?_, ?_, hPs _ _ _ (Or.inl rfl) hIP, ?_⟩
  · rw [allC, den_seq_ok ha, hr]
  · simp only [ecost, cc_zero]; nlinarith
  · simp [hIp, runP_allRun]
  · simp [hIV, runP_allRun]
  · simp [hIN]

end

end SS.Fast.Impl.HL
