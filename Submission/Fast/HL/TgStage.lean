import Submission.Fast.HL.TgCopy

/-!
# The carry stage on the machine, with the found count bounded

`tg_stageC_den` is `stageC_den` with one more conclusion: the stage leaves at most `N * capO` found masks.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
/-- The carry stage on the machine. -/
theorem tg_stageC_den {n : ℕ} (aE aFnd : ℕ) (oc : Cm) (out : Draw n → TOut n) (Cout capO Fmax : ℕ)
    (Keep : St → Prop) (m h L' k' : ℕ) (hO : OSpec E n m h L' k' oc aFnd out Cout capO Fmax Keep)
    (hFE : aFnd ≠ aE)
    (hKT : ∀ σ τ, Keep σ → (∀ y, y ∉ wr (trialC aE) → τ.reg y = σ.reg y) → (∀ a, a ≠ aE → τ.arr a = σ.arr a) →
      Keep τ)
    (hKS : ∀ σ v, Keep σ → Keep (σ.set asI v) ∧ Keep (σ.set asF v) ∧ Keep (σ.set asT v))
    (K Lc R N : ℕ) (σ : St) (hw : 2 ≤ E.w) (hnw : n < E.w) (hmn : m ≤ n)
    (hKw : K < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (hN : σ.reg apN = n) (hK : σ.reg apK = K) (hm : σ.reg apm = m) (hfN : σ.reg afN = n) (hH : σ.reg atH1 = h + 1)
    (hLc : σ.reg atLc = Lc) (hqA : σ.reg aqA = 2 ^ L') (hqB : σ.reg aqB = 2 ^ (L' + k')) (hqR : σ.reg aqR = R)
    (hhw : h + 1 < 2 ^ E.w) (hLcw : Lc < 2 ^ E.w) (hbh : bitsFor (h + 1) ≤ Lc + 1) (hbhw : bitsFor (h + 1) < E.w)
    (hL1 : 1 ≤ L') (hLk : L' + k' ≤ Lc + 1) (hLkw : L' + k' < E.w) (hBw : 2 ^ (L' + k') + 2 < 2 ^ E.w)
    (hRw : (R + 2) * (R + 2) < 2 ^ E.w) (hRB : 2 ^ (L' + k') < (R + 2) * (R + 2))
    (hNr : σ.reg asN = N) (hNw : N < 2 ^ E.w) (hcapF : N * capO ≤ Fmax) (hK0 : Keep σ) :
    ∃ τ c, den E (stageC aE oc) σ = (.ok τ, c) ∧
      c ≤ N * ((m * (50 * n + 23 * K + 203) + 40 * n + 2 * (15 * Lc + 23 * K + 40) + K * (40 * R + 63) + 200) +
        Cout + 7) + 10 ∧
      τ.pos = (runP (stage (w := E.w) n m h L' k' K N out) ρw σ.pos).2 ∧
      (runP (stage (w := E.w) n m h L' k' K N out) ρw σ.pos).1 = .found (fset n (τ.arr aFnd) 0 (τ.reg asF)) ∧
      τ.reg asT = 2 ∧ Keep τ ∧ (∀ y ∈ trIn, τ.reg y = σ.reg y) ∧ τ.reg asF ≤ N * capO := by
  have hw1 : 1 ≤ E.w := by omega
  set CT := m * (50 * n + 23 * K + 203) + 40 * n + 2 * (15 * Lc + 23 * K + 40) + K * (40 * R + 63) + 200 with hCT
  set tr := trialRun (w := E.w) n m h L' k' K out with htr
  set σ0 := σ.set asF 0 with hσ0
  have d0 : den E (.asg asF (.k 0)) σ = (.ok σ0, 2) := al_set0 σ asF
  let I : ℕ → St → Prop := fun j τ => τ.pos = (runP (iterP tr j) ρw σ.pos).2 ∧
    (∀ o ∈ (runP (iterP tr j) ρw σ.pos).1, o ≠ .yes) ∧
    foundT (runP (iterP tr j) ρw σ.pos).1 = fset n (τ.arr aFnd) 0 (τ.reg asF) ∧ τ.reg asF ≤ j * capO ∧
    (∀ y ∈ trIn, τ.reg y = σ.reg y) ∧ Keep τ
  have hI0 : I 0 σ0 := by
    refine ⟨rfl, by simp [iterP], ?_, by simp [σ0], ?_, (hKS σ 0 hK0).2.1⟩
    · simp [iterP, foundT, σ0, fset_empty]
    · intro y hy; simp only [σ0, St.set_reg]; rw [if_neg (by simp [trIn] at hy; omega)]
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := stBody aE oc) (c := asI) (n := asN) (σ := σ0)
    (by simp [σ0, hNr, hNw]) (CT + Cout + 4) I hI0 (by
      intro j hj τ hIj
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hIj
      have hjN : j < N := by simpa [σ0, hNr] using hj
      set τ' := τ.set asI j with hτ'
      have hin : ∀ y ∈ trIn, τ'.reg y = σ.reg y := by
        intro y hy; rw [hτ', St.set_reg, if_neg (by simp [trIn] at hy; omega)]; exact i5 y hy
      have K' : Keep τ' := (hKS τ j i6).1
      obtain ⟨τ1, c1, s1, hc1, hp1, hT1, ha1, hf1⟩ := trialC_den ρw hρ aE n m h L' k' K Lc R τ' hw1 hnw hmn hKw hA
        hρw ((hin _ (by decide)).trans hN) ((hin _ (by decide)).trans hK) ((hin _ (by decide)).trans hm)
        ((hin _ (by decide)).trans hfN) ((hin _ (by decide)).trans hH) ((hin _ (by decide)).trans hLc)
        ((hin _ (by decide)).trans hqA) ((hin _ (by decide)).trans hqB) ((hin _ (by decide)).trans hqR)
        hhw hLcw hbh hbhw hL1 hLk hLkw hBw hRw hRB
      have K1 : Keep τ1 := hKT τ' τ1 K' hf1 ha1
      have hF1 : τ1.reg asF = τ.reg asF := by rw [hf1 _ (asF_nwr aE), hτ', St.set_reg, if_neg (by decide)]
      have hA1 : τ1.arr aFnd = τ.arr aFnd := ha1 aFnd hFE
      have hin1 : ∀ y ∈ trIn, τ1.reg y = σ.reg y := fun y hy => (hf1 y (trIn_nwr aE y hy)).trans (hin y hy)
      have hpos' : τ'.pos = (runP (iterP tr j) ρw σ.pos).2 := i1
      have hIt := runP_iterP_succ' tr ρw j σ.pos
      rw [← hpos', htr, runP_trialRun] at hIt
      rw [← htr] at hIt
      rcases ho : (runP (trialDraw (w := E.w) n m h L' k' K) ρw τ'.pos).1 with _ | d
      · rw [ho] at hT1 hIt
        have hok : τ1.reg atOK = 0 := hT1
        refine ⟨τ1, c1 + (1 + 1 + 2 + 0), ?_, by omega, ?_, ?_, ?_, ?_, hin1, K1⟩
        · rw [stBody, den_seq_ok s1, al_ite0 hw1 hok]; simp [den]
        · rw [hIt]; exact hp1
        · rw [hIt]; intro o ho'; rw [List.mem_append] at ho'
          rcases ho' with ho' | ho'
          · exact i2 o ho'
          · simp at ho'; rw [ho']; simp
        · rw [hIt, foundU_append, i3, hF1, hA1]; simp [foundT]
        · rw [hF1]; calc τ.reg asF ≤ j * capO := i4
            _ ≤ (j + 1) * capO := Nat.mul_le_mul_right _ (by omega)
      · rw [ho] at hT1 hIt
        have hok : τ1.reg atOK = 1 := hT1.1
        have hcap1 : τ1.reg asF + capO ≤ Fmax := by
          rw [hF1]
          calc τ.reg asF + capO ≤ j * capO + capO := by omega
            _ = (j + 1) * capO := by ring
            _ ≤ N * capO := Nat.mul_le_mul_right _ (by omega)
            _ ≤ Fmax := hcapF
        obtain ⟨τ2, c2, s2, hc2, hp2, K2, hny, hF2a, hF2b, hpre, hfnd, hfail, hin2⟩ := hO d τ1 (trialDraw_ok ρw n m h L' k' K _ d ho) K1 hT1 hcap1
        refine ⟨τ2, c1 + (1 + 1 + 1 + c2), ?_, by omega, ?_, ?_, ?_, ?_, ?_, K2⟩
        · rw [stBody, den_seq_ok s1, al_ite1 hw1 hok, s2]
        · rw [hIt, hp2]; exact hp1
        · rw [hIt]; intro o ho'; rw [List.mem_append] at ho'
          rcases ho' with ho' | ho'
          · exact i2 o ho'
          · simp at ho'; rw [ho']; exact hny
        · rw [hIt, foundU_append, i3, fset_split (τ2.arr aFnd) 0 (τ1.reg asF) (τ2.reg asF) (Nat.zero_le _) hF2a,
            fset_congr (τ2.arr aFnd) (τ1.arr aFnd) 0 (τ1.reg asF) hpre, hA1, hF1]
          congr 1
          simp only
          rcases hod : out d with _ | _ | S
          · simp [foundT, hfail hod, hF1, fset_empty]
          · exact absurd hod hny
          · simp [foundT, ← hF1, ← hfnd S hod]
        · calc τ2.reg asF ≤ τ1.reg asF + capO := hF2b
            _ ≤ j * capO + capO := by rw [hF1]; omega
            _ = (j + 1) * capO := by ring
        · intro y hy; rw [hin2 y hy, hin1 y hy])
  rw [show σ0.reg asN = N by simp [σ0, hNr]] at hr hc hI
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
  have m2 : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hdT2 : den E (.asg asT (.k 2)) (τ.set asI N) = (.ok ((τ.set asI N).set asT 2), cc 2 + 1) := by
    simp [den, ev, sf, Nat.mod_eq_of_lt m2]
  have hstage : runP (stage (w := E.w) n m h L' k' K N out) ρw σ.pos =
      (combine (runP (iterP tr N) ρw σ.pos).1, (runP (iterP tr N) ρw σ.pos).2) := by
    unfold stage; rw [runP_bind]; rfl
  refine ⟨(τ.set asI N).set asT 2, 2 + (c' + (cc 2 + 1)), ?_, ?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
  · rw [stageC, den_seq_ok d0, den_seq_ok hr, hdT2]
  · rw [al_cc2]; nlinarith
  · rw [hstage]; exact i1
  · rw [hstage, combine_eq_foundU _ i2, i3]; simp
  · exact (hKS _ 2 (hKS τ N i6).1).2.2
  · intro y hy; simp only [St.set_reg]
    rw [if_neg (by simp [trIn] at hy; omega), if_neg (by simp [trIn] at hy; omega)]; exact i5 y hy
  · simp only [St.set_reg]; rw [if_neg (by decide), if_neg (by decide)]; exact i4

end


end SS.Fast.Impl.HL
