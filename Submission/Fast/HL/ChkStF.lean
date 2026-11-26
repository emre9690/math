import Submission.Fast.HL.ChkStE

/-!
# Pattern step, stage F: the whole pattern step `patC` meets `PatSpec`
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-- The cost bound of one pattern step. -/
def patB (q d n L N K Kb Lc CL HB : ℕ) : ℕ :=
  q * 203 + 410 + vtB q d n L N K Kb Lc CL HB + N * (23 * K + 43) + 15 * Lc + 100

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)
variable {P : ℕ} [NeZero P] {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b : Co q d s → ZMod P)
  (ρ : ZMod P)

include hρ in
open Classical in
set_option maxHeartbeats 1000000 in
/-- **The pattern step meets its specification.** -/
theorem patC_spec (A : GA) (N MM K Kb Lc CL CD HB : ℕ) (x0 : Fin MM)
    (G : GH E P q d s n e F L N MM K Kb Lc CL CD HB) (hlow : A.Low) :
    PatSpec E ρw e F L N MM b ρ K CL CD x0 (patC A)
      (fun φ ω τ => Ctx E e F L b ρ A N MM K Kb Lc CL CD φ ω τ) (patB q d n L N K Kb Lc CL HB) := by
  intro φ ω pt Ac σ HC hFl hcp hA1 hA2
  have hw := G.w34
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hpw : (ePat q d pt).val < 2 ^ E.w := lt_trans (ePat q d pt).isLt G.nPw
  unfold patC
  refine runs_seq ?_
  obtain ⟨σ1, c1, hd1, hc1, hSD, hSA, hSE, hVT, hPx, hOff, hPat, hf1, ha1, hp1⟩ :=
    prepC_run E A pt σ HC.xq HC.xd hcp G.M3w hpw G.Sw G.aq (by omega)
  refine ⟨σ1, c1, hd1, ?_⟩
  have hlow' := hlow
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hlow'
  have HC1 : Ctx E e F L b ρ A N MM K Kb Lc CL CD φ ω σ1 :=
    Ctx.congr E e F L b ρ A N MM K Kb Lc CL CD HC hlow
      (fun a ha => ha1 a (by simp only [GA.aPD]; omega) (by simp only [GA.aPA]; omega)
        (by simp only [GA.aPE]; omega))
      (fun y hy => hf1 y (by simp only [ctxR] at hy; omega) (by simp only [ctxR] at hy; omega)
        (by simp only [ctxR] at hy; omega))
  have hFl1 : σ1.reg cFl = 1 := by rw [hf1 _ (by decide) (by decide) (by decide)]; exact hFl
  have hA11 : σ1.reg cA1 = zenc E.w Ac.1 := by rw [hf1 _ (by decide) (by decide) (by decide)]; exact hA1
  have hA21 : σ1.reg cA2 = zenc E.w Ac.2 := by rw [hf1 _ (by decide) (by decide) (by decide)]; exact hA2
  have hVTw : σ1.reg cVT < 2 ^ E.w := by rw [hVT]; split_ifs <;> omega
  refine runs_ite (by okt []; omega) (by okt []; exact hVTw) (fun h => ?_) (fun h => ?_)
  · -- a valid pattern
    have hVT1 : Checksum.Valid pt ∧ TabOK pt := by
      by_contra hc; simp only [evn_k, evn_r, hVT, if_neg hc] at h; omega
    refine (vtC_run E ρw hρ e F L b φ ω ρ pt A N MM K Kb Lc CL CD HB x0 σ1 Ac G HC1 hlow hVT1.1 hVT1.2
      hSD hSA hSE (fun j => (hPx j).1) (fun j => (hPx j).2.1) (fun j => (hPx j).2.2) hOff hPat hFl1 hA11
      hA21).mono ?_
    rintro τ c ⟨hc, hC, hO, hNO⟩
    refine ⟨?_, hC, fun h' => by rw [← hp1]; exact hO h', fun h' => by rw [← hp1]; exact hNO h'⟩
    simp only [ecost_k, ecost_r, cc_zero, patB]; omega
  · -- an invalid pattern: one count, no output
    have hVT0 : ¬ (Checksum.Valid pt ∧ TabOK pt) := by
      intro hc; simp only [evn_k, evn_r, hVT, if_pos hc] at h; omega
    have hsc : sCnt b φ ω MM pt = 1 := by unfold sCnt; rw [if_neg hVT0]
    have hnO : ¬ Ovf b φ ω CL CD pt := fun h' => hVT0 ⟨h'.1, h'.2.1⟩
    have hout : ∀ u : Fin N → Fin MM, outPt e F L N MM b φ ω ρ pt u = 0 := fun u => by
      unfold outPt
      rw [if_neg (fun h' => hVT0 ⟨h'.1, h'.2.1⟩), if_neg hVT0]
    have hb1 : bitsFor 1 ≤ bitsFor MM := bitsFor_mono G.MM1
    refine runs_asg_seq' E 1 (by okt []; omega) (by simp) fun σ2 h21 h2f h2a h2p => ?_
    obtain ⟨τ, c, hdτ, hc, hp, hfl, -, har, hfr⟩ :=
      idxC_run E ρw hρ 1 MM K N Lc A.aU σ2 le_rfl G.MM1 (by rw [h2f _ (by decide)]; exact hFl1)
        (by rw [h2f _ (by decide)]; exact HC1.xn) h21 (by rw [h2f _ (by decide)]; exact HC1.xk)
        (by rw [h2f _ (by decide)]; exact HC1.xlc) (by have := G.bML; omega) (by have := G.bMw; omega)
        h1w G.Kw G.Lcw (lt_of_lt_of_le G.Nw (Nat.pow_le_pow_right (by norm_num) (by omega))) G.NA
    refine ⟨τ, c, hdτ, ?_⟩
    have hC : Ctx E e F L b ρ A N MM K Kb Lc CL CD φ ω τ :=
      Ctx.congr E e F L b ρ A N MM K Kb Lc CL CD HC1 hlow
        (fun a ha => by rw [har a (by simp only [GA.aU]; omega), h2a])
        (fun y hy => by
          simp only [ctxR] at hy
          rw [hfr y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega), h2f y (by omega)])
    have hpp : σ2.pos = σ.pos := by rw [h2p, hp1]
    refine ⟨?_, hC, fun h' => absurd h' hnO, fun _ => ⟨?_, ?_, fun u _ => ?_⟩⟩
    · simp only [ecost_k, ecost_r, cc_zero, cc_one, patB]; omega
    · rw [hp, hpp, hsc]; rfl
    · rw [hfl, hpp, hsc]; rfl
    · rw [hout, add_zero]
      have e1 : τ.reg cA1 = σ1.reg cA1 := by
        rw [hfr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), h2f _ (by decide)]
      have e2 : τ.reg cA2 = σ1.reg cA2 := by
        rw [hfr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), h2f _ (by decide)]
      exact ⟨by rw [e1, hA11], by rw [e2, hA21]⟩

end

end SS.Fast.Impl.HL
