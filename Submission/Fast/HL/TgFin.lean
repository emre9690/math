import Submission.Fast.HL.TgLoop

/-!
# The per-target verdict

`tgFin`: clear the result, and only when the checksum flag is exactly `1` load the verdict's inputs (the mask
count, `n`, `F`, the checksum accumulator) and run `verC`; the result bit goes to `tgO`.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-- Load the verdict's inputs and run it. -/
def tgVer : Cm :=
  .seq (.asg dcN (.r tgL)) (.seq (.asg dn (.r svn)) (.seq (.asg dG (.r svF)) (.seq (.asg dA1 (.r cA1))
    (.seq (.asg dA2 (.r cA2)) (.seq (.asg tgY (.k 0)) (.seq (verC tgY 1701 1702 1 1704 1705) (.asg tgO (.r dO))))))))

/-- The verdict step: `tgO = 0` unless the checksum flag is `1`. -/
def tgFin : Cm := .seq (.asg tgO (.k 0)) (.ite (.r cFl) (.k 1) .skip (.ite (.k 1) (.r cFl) .skip tgVer))

/-- The verdict's cost bound at `LM` found masks. -/
def tgVB (n LM : ℕ) : ℕ :=
  350 * (LM * (Nat.log 2 LM + 1) + 1) + LM * (26 * n + 103 * dcF LM + 70) + dcF LM * (33 * dcF LM + 110) + 410

theorem tgVB_mono (n : ℕ) {L LM : ℕ} (h : L ≤ LM) : tgVB n L ≤ tgVB n LM := by
  have h1 : Nat.log 2 L ≤ Nat.log 2 LM := Nat.log_mono_right h
  have h2 : dcF L ≤ dcF LM := dF_mono h
  unfold tgVB; gcongr

theorem tg_verC_wr_all : (wr (verC 1707 1701 1702 1 1704 1705)).all (fun y => y != 512 && y != 514) = true := by
  decide +kernel

theorem tg_verC_nwr (y : ℕ) (hy : y = 512 ∨ y = 514) : y ∉ wr (verC 1707 1701 1702 1 1704 1705) := fun h => by
  have := List.all_eq_true.mp tg_verC_wr_all y h; rcases hy with rfl | rfl <;> simp at this

section
variable {E : Env}

theorem tgFin_fail (σ : St) (hF : σ.reg cFl ≠ 1) (hFw : σ.reg cFl < 2 ^ E.w) (hw : 2 ≤ E.w) :
    ∃ c, den E tgFin σ = (.ok (σ.set tgO 0), c) ∧ c ≤ 14 := by
  have h3 : (1 : ℕ) < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have e1 : ev E (σ.set tgO 0) (.r cFl) = σ.reg cFl := by
    rw [ev_r' (by simp only [St.set_reg]; rw [if_neg (by decide)]) hFw]
  have e2 : ev E (σ.set tgO 0) (.k 1) = 1 := ev_k h3
  rw [tgFin, den_seq_ok (al_set0 (E := E) σ tgO)]
  by_cases h0 : σ.reg cFl < 1
  · rw [den_ite_lt (by simp [sf]) (by simp [sf]) e1 e2 h0]; simp [den, ecost]
  · have h2 : 1 < σ.reg cFl := by omega
    rw [den_ite_ge (by simp [sf]) (by simp [sf]) e1 e2 h0, den_ite_lt (by simp [sf]) (by simp [sf]) e2 e1 h2]
    simp [den, ecost]

theorem tgFin_ok (σ : St) (n P G : ℕ) [NeZero P] (φ : Fin n → ZMod P) (A : ℤ × ℤ) (Lacc : List ℕ)
    (rs : List (ℕ × TOut n)) (hF : σ.reg cFl = 1) (hy : rs.any (fun r => r.2.isYes) = false)
    (hfd : mset n Lacc = foundU rs) (hM : ArrL 1701 Lacc σ) (hcN : σ.reg tgL = Lacc.length)
    (hLn : ∀ x ∈ Lacc, x < 2 ^ n) (hcn : σ.reg svn = n) (hcG : σ.reg svF = G)
    (hcA1 : σ.reg cA1 = zenc E.w A.1) (hcA2 : σ.reg cA2 = zenc E.w A.2)
    (hcP : σ.reg fP = P) (hcH : σ.reg fH = 2 ^ (E.w - 1))
    (hφ : ∀ i (h : i < n), σ.arr 1 i = (φ ⟨i, h⟩).val)
    (hLw : Lacc.length < 2 ^ E.w) (hnw : n < 2 ^ E.w) (hGw : G < 2 ^ E.w)
    (hA : 1 ≤ E.A) (hw : 2 * dcF Lacc.length + 6 ≤ E.w)
    (hAw : E.A * (4 * Lacc.length + n + dcF Lacc.length + 4) ≤ 2 ^ (E.w - 1))
    (hPw : P * 2 ^ (G + dcF Lacc.length) < 2 ^ (E.w - 2))
    (hZ : (|A.1| + |A.2| + Lacc.length + 1) * 2 ^ (n + dcF Lacc.length + 2) < 2 ^ (E.w - 2)) :
    ∃ τ c, den E tgFin σ = (.ok τ, c) ∧ c ≤ tgVB n Lacc.length + 40 ∧
      τ.reg tgO = (if tVerdict (decR P) rs φ (scl n P * toC G A) then 1 else 0) ∧
      (∀ y, (y < 500 ∨ (615 < y ∧ y < 1500) ∨ (1599 < y ∧ y ≠ tgY ∧ y ≠ tgO) ∨ y = 512 ∨ y = 514) →
        τ.reg y = σ.reg y) ∧
      (∀ b, b ≠ 1701 → b ≠ 1702 → b ≠ 1704 → b ≠ 1705 → τ.arr b = σ.arr b) ∧ τ.pos = σ.pos := by
  have h3 : (1 : ℕ) < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  set σ0 := σ.set tgO 0 with hσ0
  have e1 : ev E σ0 (.r cFl) = 1 := ev_r' (by simp only [σ0, St.set_reg]; rw [if_neg (by decide), hF]) h3
  have e2 : ev E σ0 (.k 1) = 1 := ev_k h3
  have hz1 : zenc E.w A.1 < 2 ^ E.w := zenc_lt _ _
  have hz2 : zenc E.w A.2 < 2 ^ E.w := zenc_lt _ _
  -- the loads
  have d1 := al_mov (E := E) σ0 dcN tgL (by simp only [σ0, St.set_reg]; rw [if_neg (by decide), hcN]; exact hLw)
  set σ1 := σ0.set dcN (σ0.reg tgL)
  have d2 := al_mov (E := E) σ1 dn svn (by simp only [σ1, σ0, St.set_reg]; rw [if_neg (by decide), if_neg (by decide), hcn]; exact hnw)
  set σ2 := σ1.set dn (σ1.reg svn)
  have d3 := al_mov (E := E) σ2 dG svF (by
    simp only [σ2, σ1, σ0, St.set_reg]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), hcG]; exact hGw)
  set σ3 := σ2.set dG (σ2.reg svF)
  have d4 := al_mov (E := E) σ3 dA1 cA1 (by
    simp only [σ3, σ2, σ1, σ0, St.set_reg]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), hcA1]; exact hz1)
  set σ4 := σ3.set dA1 (σ3.reg cA1)
  have d5 := al_mov (E := E) σ4 dA2 cA2 (by
    simp only [σ4, σ3, σ2, σ1, σ0, St.set_reg]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), hcA2]; exact hz2)
  set σ5 := σ4.set dA2 (σ4.reg cA2)
  have d6 := al_set0 (E := E) σ5 tgY
  set σ6 := σ5.set tgY 0 with hσ6
  have fr6 : ∀ y, y ≠ tgO → y ≠ dcN → y ≠ dn → y ≠ dG → y ≠ dA1 → y ≠ dA2 → y ≠ tgY → σ6.reg y = σ.reg y := by
    intro y a1 a2 a3 a4 a5 a6 a7; simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, a1, a2, a3, a4, a5, a6, a7]
  have hσ6a : σ6.arr = σ.arr := by simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0]
  have hσ6p : σ6.pos = σ.pos := by simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0]
  obtain ⟨τ, cv, hdv, hcv, hO, hfv, hav, hpv⟩ := verC_den E σ6 tgY 1701 1702 1 1704 1705 n P G φ A Lacc rs
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    (by rw [hy]; simp [σ6]) hfd (fun i hi => by rw [hσ6a]; exact hM i hi)
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, hcN]) hLn (by simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, hcn])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, hcG]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, hcA1])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, hcA2])
    (by rw [fr6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcP])
    (by rw [fr6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcH])
    (fun i hi => by rw [hσ6a]; exact hφ i hi) hA hw hAw hPw hZ
  have hOw : τ.reg dO < 2 ^ E.w := by rw [hO]; split_ifs <;> omega
  have d8 := al_mov (E := E) τ tgO dO hOw
  have hVer : den E tgVer σ0 = (.ok (τ.set tgO (τ.reg dO)), 2 + (2 + (2 + (2 + (2 + (2 + (cv + 2))))))) := by
    rw [tgVer, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4, den_seq_ok d5, den_seq_ok d6,
      den_seq_ok hdv, d8]
  refine ⟨τ.set tgO (τ.reg dO), 2 + (1 + 3 + 2 + (3 + 1 + 2 + (2 + (2 + (2 + (2 + (2 + (2 + (cv + 2))))))))), ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [tgFin, den_seq_ok (al_set0 (E := E) σ tgO), den_ite_ge (by simp [sf]) (by simp [sf]) e1 e2 (lt_irrefl 1),
      den_ite_ge (by simp [sf]) (by simp [sf]) e2 e1 (lt_irrefl 1), hVer]
    simp [ecost]
  · unfold tgVB; omega
  · simp only [St.set_reg, if_true]; exact hO
  · intro y hy
    simp only [St.set_reg]
    have hyO : y ≠ tgO := by omega
    rw [if_neg hyO]
    rcases hy with hy | hy | hy | hy | hy
    · rw [hfv y (by omega), fr6 y hyO (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    · rw [hfv y (by omega), fr6 y hyO (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    · rw [hfv y (by omega), fr6 y hyO (by omega) (by omega) (by omega) (by omega) (by omega) hy.2.1]
    · rw [den_frame (E := E) _ σ6 τ (by rw [hdv]) y (tg_verC_nwr y (.inl hy)),
        fr6 y hyO (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    · rw [den_frame (E := E) _ σ6 τ (by rw [hdv]) y (tg_verC_nwr y (.inr hy)),
        fr6 y hyO (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  · intro b b1 b2 b3 b4; simp only [St.set_arr]; rw [hav b b1 b2 b3 b4, hσ6a]
  · simp only [St.set_pos]; rw [hpv, hσ6p]

end

end SS.Fast.Impl.HL
