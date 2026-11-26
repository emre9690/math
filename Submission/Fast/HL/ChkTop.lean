import Submission.Fast.HL.ChkLoop
import Submission.Fast.HL.DrawOm

/-!
# The whole checksum stage on the machine, for any pattern step

`chkC aPhi aOm aPD aPA aPE patC`: the phase draws (`phiC`), the label draws (`omC`), then the pattern loop
(`patLoop patC`), each only while the flag is up. `chkC_run`: for a pattern step meeting `PatSpec`, it reads exactly
the words of `chkRun … out` with `out = scl n P * toC F (outSum …)`, its flag says whether that run succeeds, and
on success `aPhi` holds the phases and the accumulator the two's-complement codes of `outSum`.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum

namespace SS.Fast.Impl.HL

/-- Run `S` only when the draw flag `dF` is exactly `1`. -/
def guardF (S : Cm) : Cm := .ite (.k 0) (.r dF) (.ite (.r dF) (.k 2) S .skip) .skip

def chkC (aPhi aOm aPD aPA aPE : ℕ) (patC : Cm) : Cm :=
  .seq (.asg dN (.r cNC))
  (.seq (phiC aPhi)
  (.seq (.asg cFl (.k 0))
  (guardF
    (.seq (.asg dN (.r cNL))
    (.seq (omC aOm aPD aPA aPE)
    (guardF
      (.seq (.asg cFl (.k 1)) (.seq (.asg cA1 (.k 0)) (.seq (.asg cA2 (.k 0)) (patLoop patC))))))))))

theorem runs_guardF {E : Env} {S : Cm} {σ : St} {Q : St → ℕ → Prop} (hw : 2 ≤ E.w) (hdw : σ.reg dF < 2 ^ E.w)
    (h1 : σ.reg dF = 1 → Runs E S σ fun τ c => ∀ c0 ≤ 10, Q τ (c0 + c)) (h0 : σ.reg dF ≠ 1 → ∀ c ≤ 10, Q σ c) :
    Runs E (guardF S) σ Q := by
  have h4 : (4 : ℕ) ≤ 2 ^ E.w := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have cc2 : cc 2 = 4 := by rw [cc]; simp
  unfold guardF
  refine runs_ite (by okt []; omega) (by okt []; exact hdw) (fun ha => ?_) (fun ha => runs_skip ?_)
  · refine runs_ite (by okt []; exact hdw) (by okt []; omega) (fun hb => ?_) (fun hb => runs_skip ?_)
    · simp only [evn_r, evn_k] at ha hb
      exact (h1 (by omega)).mono fun τ c h => by
        simp only [ecost_k, ecost_r, cc_zero, cc2]; have h9 := h 9 (by norm_num)
        rw [show 9 + c = 1 + 1 + 1 + (1 + 4 + 1 + c) by omega] at h9; exact h9
    · simp only [evn_r, evn_k] at ha hb
      refine h0 (by omega) _ ?_; simp only [ecost_k, ecost_r, cc_zero, cc2]; omega
  · simp only [evn_r, evn_k] at ha
    refine h0 (by omega) _ ?_; simp only [ecost_k, ecost_r, cc_zero]; omega

section
variable (E : Env)

theorem repD_reg_lt (f : St → R × ℕ) (c y : ℕ)
    (hf : ∀ σ σ', (f σ).1 = .ok σ' → σ.reg y < 2 ^ E.w → σ'.reg y < 2 ^ E.w) :
    ∀ m k σ σ', (repD f c m k σ).1 = .ok σ' → k + m < 2 ^ E.w → σ.reg y < 2 ^ E.w → σ'.reg y < 2 ^ E.w
  | 0, k, σ, σ', h, hk, hy => by
    simp only [repD, R.ok.injEq] at h; subst h
    simp only [St.set_reg]; split_ifs <;> omega
  | m + 1, k, σ, σ', h, hk, hy => by
    simp only [repD] at h
    split at h
    · rename_i σ1 c1 hs
      refine repD_reg_lt f c y hf m (k + 1) σ1 σ' h (by omega) (hf _ _ (by rw [hs]) ?_)
      simp only [St.set_reg]; split_ifs <;> omega
    · simp at h
    · simp at h

/-- Registers stay below `2 ^ w`. -/
theorem den_reg_lt (hρw : ∀ p, E.ρ p < 2 ^ E.w) : ∀ (s : Cm) (σ σ' : St), (den E s σ).1 = .ok σ' →
    ∀ y, σ.reg y < 2 ^ E.w → σ'.reg y < 2 ^ E.w
  | .asg x e, σ, σ', h, y, hy => by
    simp only [den] at h; split_ifs at h
    · simp only [R.ok.injEq] at h; subst h; simp only [St.set_reg]; split_ifs
      · exact Nat.mod_lt _ (by positivity)
      · exact hy
  | .sto a i v, σ, σ', h, y, hy => by
    simp only [den] at h; split_ifs at h
    · simp only [R.ok.injEq] at h; subst h; exact hy
  | .rnd x, σ, σ', h, y, hy => by
    simp only [den, R.ok.injEq] at h; subst h; simp only [St.adv, St.set_reg]; split_ifs
    · exact hρw _
    · exact hy
  | .seq s t, σ, σ', h, y, hy => by
    simp only [den] at h
    split at h
    · rename_i σ1 c1 hs
      exact den_reg_lt hρw t σ1 σ' h y (den_reg_lt hρw s σ σ1 (by rw [hs]) y hy)
    · rename_i r hr; exact (hr σ' (den E s σ).2 (Prod.ext h rfl)).elim
  | .ite a b s t, σ, σ', h, y, hy => by
    simp only [den] at h; split_ifs at h
    · exact den_reg_lt hρw s σ σ' h y hy
    · exact den_reg_lt hρw t σ σ' h y hy
  | .rep c n s, σ, σ', h, y, hy => by
    simp only [den] at h; split_ifs at h with hn
    · exact repD_reg_lt E (den E s) c y (fun σ σ' h' => den_reg_lt hρw s σ σ' h' y) _ 0 σ σ' h
        (by omega) hy
  | .halt _, σ, σ', h, y, hy => by simp [den] at h
  | .skip, σ, σ', h, y, hy => by simp only [den, R.ok.injEq] at h; rw [← h]; exact hy

end

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)
variable {P : ℕ} [NeZero P] {q d s : ℕ} {n : ℕ} (e : Fin n ≃ Co q d s) (F L N MM : ℕ)
variable (ρ : ZMod P) (K CL CD : ℕ) (x0 : Fin MM)

/-- The deterministic part of the checksum stage. -/
noncomputable def outF (c : Fin n → ℤ) (φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P))
    (idx : Pat q d × Fin N → Fin MM) : Option ℂ :=
  some (Det.scl n P * Det.toC F (Det.outSum e F L N MM (bCo e c) φ ω ρ idx))

theorem accS_eq (b : Co q d s → ZMod P) (φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P))
    (f : Pat q d × Fin N → Fin MM) (l : List (Fin MM))
    (hl : ∀ i, l[((Det.eIdx q d N) i).val]? = some (f i)) :
    accS e F L N MM b ρ x0 φ ω l (Det.nPat q d) = Det.outSum e F L N MM b φ ω ρ f := by
  unfold accS Det.outSum
  rw [Finset.sum_range (fun p => if h : p < Det.nPat q d then Det.outPt e F L N MM b φ ω ρ
    ((Det.ePat q d).symm ⟨p, h⟩) (fun t => l.getD (p * N + t.val) x0) else 0)]
  rw [← (Det.ePat q d).symm.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [dif_pos p.isLt]
  congr 1
  funext t
  have h := hl ((Det.ePat q d).symm p, t)
  rw [eIdx_val, Equiv.apply_symm_apply] at h
  rw [List.getD_eq_getElem?_getD, h]; rfl

include hρ in
theorem chkC_run (c : Fin n → ℤ) (aPhi aOm aPD aPA aPE : ℕ) (patC : Cm)
    (Ctx : (Co q d s → ZMod P) → (LI q d → Option (ZMod P)) → St → Prop) (Cp : ℕ)
    (hS : PatSpec E ρw e F L N MM (bCo e c) ρ K CL CD x0 patC Ctx Cp) (hN : 0 < N)
    (hCset : ∀ φ ω τ v, Ctx φ ω τ → Ctx φ ω (τ.set cP v))
    (hCphi : ∀ φ ω τ, Ctx φ ω τ → ∀ x, τ.arr aPhi (e.symm x).val = (φ x).val)
    (σ : St) (Lc : ℕ)
    (hInit : ∀ φ ω (τ : St), (∀ x, τ.arr aPhi (e.symm x).val = (φ x).val) →
      (∀ l, τ.arr aOm (Det.eLI q d l).val = ocode (ω l)) →
      (∀ a, a ≠ aPhi → a ≠ aOm → a ≠ aPD → a ≠ aPA → a ≠ aPE → τ.arr a = σ.arr a) →
      (∀ y, (y < 400 ∨ (406 < y ∧ y < 703) ∨ (728 < y ∧ y < 900) ∨ (910 < y ∧ y ≠ cFl ∧ y ≠ cA1 ∧ y ≠ cA2) ∨
        y = dB ∨ y = dLc ∨ y = dP ∨ y = dK) → τ.reg y = σ.reg y) →
      τ.reg cFl = 1 → τ.reg cA1 = 0 → τ.reg cA2 = 0 → Ctx φ ω τ)
    (h12 : aPD ≠ aPA) (h13 : aPD ≠ aPE) (h23 : aPA ≠ aPE)
    (h01 : aOm ≠ aPD) (h02 : aOm ≠ aPA) (h03 : aOm ≠ aPE) (hφm : aPhi ≠ aOm) (hφD : aPhi ≠ aPD)
    (hφA : aPhi ≠ aPA) (hφE : aPhi ≠ aPE)
    (rNC : σ.reg cNC = n) (rNL : σ.reg cNL = Det.nLI q d) (rNP : σ.reg cNP = Det.nPat q d)
    (hQ : σ.reg rQ = q) (hD : σ.reg rD = d) (hNn : σ.reg rNn = nn (q := q) (d := d) s)
    (hBr : σ.reg dB = Rmax d * (q * d)) (hPr : σ.reg dP = P) (hLr : σ.reg dLc = Lc) (hKr : σ.reg dK = K)
    (hbPL : bitsFor P ≤ Lc + 1) (hbPw : bitsFor P < E.w) (hPw : P < 2 ^ E.w) (hKw : K < 2 ^ E.w)
    (hLcw : Lc < 2 ^ E.w) (hnw : n < 2 ^ E.w) (hnA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hlw : Det.nLI q d < 2 ^ E.w) (hlA : E.A * (Det.nLI q d + 1) ≤ 2 ^ (E.w - 1))
    (hBw : Rmax d * (q * d) < 2 ^ E.w) (hMw : M3 d < 2 ^ E.w)
    (hSw : q * Cc d + 2 ^ 25 * d + 2 ^ 20 * d + 567045 * d + 2 * Cc d < 2 ^ E.w) (hAq : E.A * q ≤ 2 ^ (E.w - 1))
    (hBig : 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) < 2 ^ E.w) (hdw : 2 ^ 25 * d < 2 ^ E.w)
    (hw : 34 ≤ E.w)
    (hbP : ∀ pt : Pat q d, Det.bQ s pt * P < 2 ^ E.w) (haP : ∀ pt : Pat q d, Det.aQ s pt * P < 2 ^ E.w)
    (hbL : ∀ pt : Pat q d, bitsFor (Det.bQ s pt * P) ≤ Lc + 1)
    (hbw : ∀ pt : Pat q d, bitsFor (Det.bQ s pt * P) < E.w)
    (hNPw : Det.nPat q d < 2 ^ E.w) (hdF0 : σ.reg dF < 2 ^ E.w) :
    ∃ τ cst, den E (chkC aPhi aOm aPD aPA aPE patC) σ = (.ok τ, cst) ∧
      cst ≤ n * (23 * K + 43) + 15 * Lc + Det.nLI q d * (q * 203 + 15 * Lc + 23 * K + 1503) +
        Det.nPat q d * (Cp + 7) + 100 ∧
      τ.pos = (runP (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c)) ρw σ.pos).2 ∧
      (τ.reg cFl = 1 ↔ (runP (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c)) ρw σ.pos).1.isSome) ∧
      ∀ φ z, (runP (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c)) ρw σ.pos).1 = some (φ, z) →
        (∀ x, τ.arr aPhi (e.symm x).val = (φ x).val) ∧
        ∃ A : ℤ × ℤ, z = Det.scl n P * Det.toC F A ∧ τ.reg cA1 = zenc E.w A.1 ∧ τ.reg cA2 = zenc E.w A.2 := by
  have h1w : (1 : ℕ) < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  set b := bCo e c with hb
  -- the program as nested draws
  set R1 := Fast.drawFun e.symm (fun _ => unifZ (w := E.w) P (bitsFor P) K) with hR1
  set R2 := Fast.drawFun (Det.eLI q d) (labOf (w := E.w) (P := P) s K) with hR2
  have hrun : ∀ r, runP (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c)) ρw r =
      match (runP R1 ρw r).1 with
      | none => (none, (runP R1 ρw r).2)
      | some φ => match (runP R2 ρw (runP R1 ρw r).2).1 with
        | none => (none, (runP R2 ρw (runP R1 ρw r).2).2)
        | some ω => match (runP (Fast.drawFun (Det.eIdx q d N) (pIdx (w := E.w) b K N MM CL CD φ ω)) ρw
              (runP R2 ρw (runP R1 ρw r).2).2).1 with
          | none => (none, (runP (Fast.drawFun (Det.eIdx q d N) (pIdx (w := E.w) b K N MM CL CD φ ω)) ρw
              (runP R2 ρw (runP R1 ρw r).2).2).2)
          | some idx => (some (φ, Det.scl n P * Det.toC F (Det.outSum e F L N MM b φ ω ρ idx)),
              (runP (Fast.drawFun (Det.eIdx q d N) (pIdx (w := E.w) b K N MM CL CD φ ω)) ρw
                (runP R2 ρw (runP R1 ρw r).2).2).2) := by
    intro r
    unfold chkRun chkProg
    rw [runP_obind]
    rcases (runP R1 ρw r).1 with _ | φ
    · rfl
    · simp only
      rw [runP_obind]
      rcases (runP R2 ρw (runP R1 ρw r).2).1 with _ | ω
      · rfl
      · simp only
        rw [runP_obind]
        rcases (runP (Fast.drawFun (Det.eIdx q d N) (pIdx (w := E.w) b K N MM CL CD φ ω)) ρw
          (runP R2 ρw (runP R1 ρw r).2).2).1 with _ | idx
        · rfl
        · rfl
  suffices hR : Runs E (chkC aPhi aOm aPD aPA aPE patC) σ fun τ cst =>
      cst ≤ n * (23 * K + 43) + 15 * Lc + Det.nLI q d * (q * 203 + 15 * Lc + 23 * K + 1503) +
        Det.nPat q d * (Cp + 7) + 100 ∧
      τ.pos = (runP (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c)) ρw σ.pos).2 ∧
      (τ.reg cFl = 1 ↔ (runP (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c)) ρw σ.pos).1.isSome) ∧
      ∀ φ z, (runP (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c)) ρw σ.pos).1 = some (φ, z) →
        (∀ x, τ.arr aPhi (e.symm x).val = (φ x).val) ∧
        ∃ A : ℤ × ℤ, z = Det.scl n P * Det.toC F A ∧ τ.reg cA1 = zenc E.w A.1 ∧ τ.reg cA2 = zenc E.w A.2 by
    obtain ⟨τ, cst, h1, h2⟩ := hR; exact ⟨τ, cst, h1, h2⟩
  rw [hrun σ.pos]
  unfold chkC
  refine runs_asg_seq' E n (by okt [rNC]; omega) (by simp [rNC]) fun σ1 h1N h1f h1a h1p => ?_
  have hf1 : ∀ y, y ≠ dN → σ1.reg y = σ.reg y := h1f
  obtain ⟨τ2, c2, hd2, hc2, hp2, hF2, hv2, ha2, hr2⟩ :=
    phiC_den E ρw hρ e.symm aPhi K Lc σ1 h1N (by rw [hf1 _ (by decide), hPr]) (by rw [hf1 _ (by decide), hKr])
      (by rw [hf1 _ (by decide), hLr]) hbPL hbPw hPw hKw hLcw hnw hnA
  rw [h1p] at hp2 hF2 hv2
  refine runs_seq ⟨τ2, c2, hd2, ?_⟩
  have hfr2 : ∀ y, (y < 400 ∨ (406 < y ∧ y < 900) ∨ 910 < y ∨ y = dB ∨ y = dLc ∨ y = dP ∨ y = dK) →
      τ2.reg y = σ.reg y := by
    intro y hy
    rw [hr2 y (by omega), hf1 y (by omega)]
  have hρw := hρw_of E ρw hρ
  have hdF2 : τ2.reg dF < 2 ^ E.w :=
    den_reg_lt E hρw _ σ1 τ2 (by rw [hd2]) dF (by rw [hf1 _ (by decide)]; exact hdF0)
  refine runs_asg_seq' E 0 (by okt []; omega) (by simp) fun σ3 h3F h3f h3a h3p => ?_
  have h3dF : σ3.reg dF = τ2.reg dF := h3f _ (by decide)
  refine runs_guardF (by omega) (by rw [h3dF]; exact hdF2) (fun hF1 => ?_) (fun hF0 c hc => ?_)
  swap
  · -- the phase draws failed
    have hn : (runP R1 ρw σ.pos).1 = none := by
      rcases h : (runP R1 ρw σ.pos).1 with _ | φ
      · rfl
      · exact absurd ((hF2.2 (by rw [h]; rfl))) (by rw [← h3dF]; exact hF0)
    simp only [hn]
    refine ⟨by simp only [ecost_k, ecost_r, cc_zero]; omega, by rw [h3p, hp2], by simp [h3F],
      fun φ z h => by simp at h⟩
  rw [h3dF] at hF1
  obtain ⟨φ, hφ⟩ : ∃ φ, (runP R1 ρw σ.pos).1 = some φ := Option.isSome_iff_exists.mp (hF2.1 hF1)
  simp only [hφ]
  have hφ3 : ∀ x, σ3.arr aPhi (e.symm x).val = (φ x).val := fun x => by rw [h3a]; exact hv2 φ hφ x
  have hfr3 : ∀ y, (y < 400 ∨ (406 < y ∧ y < 900) ∨ (910 < y ∧ y ≠ cFl) ∨ y = dB ∨ y = dLc ∨ y = dP ∨ y = dK) →
      σ3.reg y = σ.reg y := by
    intro y hy; rw [h3f y (by omega)]; exact hfr2 y (by omega)
  refine runs_asg_seq' E (Det.nLI q d) (by okt [hfr3 cNL (by omega), rNL]; omega)
    (by simp [hfr3 cNL (by omega), rNL]) fun σ4 h4N h4f h4a h4p => ?_
  have hfr4 : ∀ y, (y < 400 ∨ (406 < y ∧ y < 900) ∨ (910 < y ∧ y ≠ cFl) ∨ y = dB ∨ y = dLc ∨ y = dP ∨ y = dK) →
      σ4.reg y = σ.reg y := by
    intro y hy; rw [h4f y (by omega)]; exact hfr3 y hy
  obtain ⟨τ5, c5, hd5, hc5, hp5, hF5, hv5, ha5, hr5⟩ :=
    omC_den E ρw hρ s K Lc aOm aPD aPA aPE σ4 h12 h13 h23 h01 h02 h03
      (by rw [hfr4 _ (by omega), hQ]) (by rw [hfr4 _ (by omega), hD]) (by rw [hfr4 _ (by omega), hNn]) h4N
      (by rw [hfr4 _ (by omega), hBr]) (by rw [hfr4 _ (by omega), hPr]) (by rw [hfr4 _ (by omega), hLr])
      (by rw [hfr4 _ (by omega), hKr]) hlw hlA hBw hKw hLcw hMw hSw hAq hBig hdw hw hbP haP hbL hbw
  rw [h4p, h3p, hp2] at hp5 hF5 hv5
  refine runs_seq ⟨τ5, c5, hd5, ?_⟩
  have hdF5 : τ5.reg dF < 2 ^ E.w :=
    den_reg_lt E hρw _ σ4 τ5 (by rw [hd5]) dF (by rw [h4f _ (by decide), h3dF]; exact hdF2)
  have hfr5 : ∀ y, (y < 400 ∨ (406 < y ∧ y < 703) ∨ (728 < y ∧ y < 900) ∨ (910 < y ∧ y ≠ cFl) ∨ y = dB ∨
      y = dLc ∨ y = dP ∨ y = dK) → τ5.reg y = σ.reg y := by
    intro y hy; rw [hr5 y (by omega)]; exact hfr4 y (by omega)
  have h5Fl : τ5.reg cFl = 0 := by rw [hr5 _ (by omega), h4f _ (by decide), h3F]
  refine runs_guardF (by omega) hdF5 (fun hF1' => ?_) (fun hF0 c' hc' c0 hc0 => ?_)
  swap
  · have hn : (runP R2 ρw (runP R1 ρw σ.pos).2).1 = none := by
      rcases h : (runP R2 ρw (runP R1 ρw σ.pos).2).1 with _ | ω
      · rfl
      · exact absurd ((hF5.2 (by rw [h]; rfl))) hF0
    simp only [hn]
    refine ⟨by simp only [ecost_k, ecost_r, cc_zero]; omega, hp5, by simp [h5Fl], fun φ z h => by simp at h⟩
  obtain ⟨ω, hω⟩ := Option.isSome_iff_exists.mp (hF5.1 hF1')
  rw [hω]
  refine runs_asg_seq' E 1 (by okt []; omega) (by simp) fun σ6 h6F h6f h6a h6p => ?_
  refine runs_asg_seq' E 0 (by okt []; omega) (by simp) fun σ7 h7F h7f h7a h7p => ?_
  refine runs_asg_seq' E 0 (by okt []; omega) (by simp) fun σ8 h8F h8f h8a h8p => ?_
  have h8arr : σ8.arr = τ5.arr := by rw [h8a, h7a, h6a]
  have h8pos : σ8.pos = (runP R2 ρw (runP R1 ρw σ.pos).2).2 := by rw [h8p, h7p, h6p, hp5]
  have h8fr : ∀ y, y ≠ cFl → y ≠ cA1 → y ≠ cA2 → σ8.reg y = τ5.reg y := fun y a1 a2 a3 => by
    rw [h8f y a3, h7f y a2, h6f y a1]
  have hφ8 : ∀ x, σ8.arr aPhi (e.symm x).val = (φ x).val := fun x => by
    rw [h8arr, ha5 _ hφm hφD hφA hφE, h4a]; exact hφ3 x
  have hC8 : Ctx φ ω σ8 := by
    refine hInit φ ω σ8 hφ8 (fun l => by rw [h8arr]; exact hv5 ω hω l) (fun a a1 a2 a3 a4 a5 => ?_)
      (fun y hy => ?_) (by rw [h8f _ (by decide), h7f _ (by decide), h6F]) (by rw [h8f _ (by decide), h7F]) h8F
    · rw [h8arr, ha5 a a2 a3 a4 a5, h4a, h3a, ha2 a a1, h1a]
    · rw [h8fr y (by omega) (by omega) (by omega)]; exact hfr5 y (by omega)
  have hNP8 : σ8.reg cNP = Det.nPat q d := by
    rw [h8fr _ (by decide) (by decide) (by decide), hfr5 _ (by omega), rNP]
  obtain ⟨τ9, c9, hd9, hc9, hC9, hpos9, hFl9, hacc9⟩ :=
    patLoop_run E ρw e F L N MM b ρ K CL CD x0 patC Ctx Cp hS hN hCset φ ω σ8 hC8
      (by rw [h8f _ (by decide), h7f _ (by decide), h6F]) (by rw [h8f _ (by decide), h7F]) h8F hNP8 hNPw (by omega)
  refine ⟨τ9, c9, hd9, ?_⟩
  intro cz1 hz1 cz2 hz2
  rw [h8pos] at hpos9 hFl9 hacc9
  obtain ⟨hrun2, hall2, hget2⟩ := runP_drawFun_fold ρw (Det.eIdx q d N) (pIdx (w := E.w) b K N MM CL CD φ ω)
    (gIdx E N MM b K CL CD φ ω) (fun j => by unfold gIdx; rw [dif_pos j.isLt]) (runP R2 ρw (runP R1 ρw σ.pos).2).2
  rcases hI : (runP (Fast.drawFun (Det.eIdx q d N) (pIdx (w := E.w) b K N MM CL CD φ ω)) ρw
      (runP R2 ρw (runP R1 ρw σ.pos).2).2).1 with _ | idx
  · dsimp only
    rw [hI] at hall2 ⊢
    simp only [Option.isSome_none] at hall2
    refine ⟨by simp only [ecost_k, ecost_r, cc_zero, cc_one]; omega, by rw [hpos9, hrun2], by rw [hFl9, ← hall2]; simp, fun φ' z h => by simp at h⟩
  · dsimp only
    rw [hI] at hall2 ⊢
    simp only [Option.isSome_some] at hall2
    refine ⟨by simp only [ecost_k, ecost_r, cc_zero, cc_one]; omega, by rw [hpos9, hrun2], by rw [hFl9, ← hall2]; simp, fun φ' z h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hCphi φ ω τ9 hC9, Det.outSum e F L N MM b φ ω ρ idx, rfl, ?_⟩
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hall2.symm
    obtain ⟨a1, a2⟩ := hacc9 l hl
    rw [accS_eq e F L N MM ρ x0 b φ ω idx l (hget2 idx l hI hl)] at a1 a2
    exact ⟨a1, a2⟩
end

end SS.Fast.Impl.HL
