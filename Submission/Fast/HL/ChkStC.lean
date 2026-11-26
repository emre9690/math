import Submission.Fast.HL.ChkStB

/-!
# Pattern step, stage C: the index draws and the output of a pattern that does not overflow (`drawC`)
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)
variable {P : ℕ} [NeZero P] {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b φ : Co q d s → ZMod P)
  (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)

theorem ctxR_sumFr (y : ℕ) (h : ctxR y) : sumFr y ∧ y ≠ sCt ∧ y ≠ vaC ∧ y ≠ cA1 ∧ y ≠ cA2 := by
  simp only [ctxR] at h; simp only [sumFr]; omega

include hρ in
open Classical in
/-- **Draws and output of a pattern that does not overflow.** -/
theorem drawC_run (A : GA) (HK LK : List ℕ) (N MM K Kb Lc : ℕ) (x0 : Fin MM) (σ : St) (Ac : ℤ × ℤ)
    (H : ValH E e F L b φ ω ρ pt A.aPhi A.aB A.aOm A.aF A.aG A.aD A.aA A.aE A.aPD A.aPA A.aPE A.aRZ A.aPhi A.aB
      A.aRe A.aIm σ)
    (HL : LkH E A.aHK A.aLK A.aPS HK LK (Bz s pt) (Rmax d ^ q) Kb σ)
    (hK : KeysOK b φ ω pt HK LK) (hV : Checksum.Valid pt) (hT : TabOK pt) (hlow : A.Low)
    (hSm : σ.reg rSmp = if Samp s pt then 1 else 0) (hFl : σ.reg cFl = 1)
    (hMc : σ.reg cMc = Mc b φ ω pt) (hN : σ.reg cN = N) (hN0 : 0 < N) (hMMr : σ.reg cMM = MM)
    (hKr : σ.reg cKK = K) (hLr : σ.reg dLc = Lc)
    (hA1 : σ.reg cA1 = zenc E.w Ac.1) (hA2 : σ.reg cA2 = zenc E.w Ac.2)
    (hMM1 : 1 ≤ MM) (hbL : bitsFor MM ≤ Lc + 1) (hbw : bitsFor MM < E.w) (hKw : K < 2 ^ E.w)
    (hLcw : Lc < 2 ^ E.w)
    (hMw : Mc b φ ω pt < 2 ^ E.w) (hNw : N < 2 ^ (E.w - 2)) (hNA : E.A * (N + 1) ≤ 2 ^ (E.w - 1))
    (hMMw : MM < 2 ^ E.w) (hxw : ∀ x ∈ allK (Bz s pt) (Rmax d ^ q) HK LK, x < 2 ^ E.w)
    (hBd : N * (Mc b φ ω pt * 2 ^ (F + 1)) < 2 ^ (E.w - 2)) :
    Runs E (drawC A) σ fun τ c =>
      c ≤ N * (23 * K + 43) + 15 * Lc + (N + (if Samp s pt then 0 else Mc b φ ω pt)) * (86 * Kb + cvB q d n L + 120) + 200 ∧
      τ.pos = (blkD E ρw N MM K (sCnt b φ ω MM pt) σ.pos).2 ∧
      τ.reg cFl = (if (blkD E ρw N MM K (sCnt b φ ω MM pt) σ.pos).1.isSome then 1 else 0) ∧
      (∀ u, (blkD E ρw N MM K (sCnt b φ ω MM pt) σ.pos).1 = some u →
        τ.reg cA1 = zenc E.w (Ac + outPt e F L N MM b φ ω ρ pt (fun t => u.getD t.val x0)).1 ∧
        τ.reg cA2 = zenc E.w (Ac + outPt e F L N MM b φ ω ρ pt (fun t => u.getD t.val x0)).2) ∧
      (∀ y, ctxR y → τ.reg y = σ.reg y) ∧ (∀ a, a ≠ A.aU → τ.arr a = σ.arr a) := by
  set M := Mc b φ ω pt with hM
  have hFx := H.fix
  have hw2 : 2 ≤ E.w := by have := hFx.hw; omega
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hsc : sCnt b φ ω MM pt = min (max M 1) MM := by
    unfold sCnt Mc1; rw [if_pos ⟨hV, hT⟩]
  set m := min (max M 1) MM with hm
  have hm1 : 1 ≤ m := by omega
  have hmM : m ≤ MM := by omega
  have hw22 : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsmw : (if Samp s pt then 1 else 0) < 2 ^ E.w := by split_ifs <;> omega
  unfold drawC
  refine runs_ite2A_seq (by okt []; omega) (by okt [hMc]; omega) (fun _ => by okt [hSm]; exact hsmw)
    (fun _ => by okt []; omega) ?_
  set σ1 := σ.set sMd (if evn σ (.k 0) < evn σ (.r cMc) then evn σ (.r rSmp) else evn σ (.k 0)) with hσ1
  have h1md : σ1.reg sMd = if Samp s pt ∧ 0 < M then 1 else 0 := by
    simp only [hσ1, St.set_reg, if_true, evn_k, evn_r, hMc, hSm]
    by_cases h1 : Samp s pt <;> by_cases h2 : 0 < M <;> simp [h1, h2]
  have f1 : ∀ y, y ≠ sMd → σ1.reg y = σ.reg y := fun y hy => by simp [hσ1, hy]
  refine runs_asg_seq' E M (by okt [f1 cMc (by decide), hMc]; omega) (by simp [f1 cMc (by decide), hMc])
    fun σ2 h2 h2f h2a h2p => ?_
  refine runs_iteA_seq (by okt [h2]; omega) (by okt []; omega) (fun _ => by okt []; omega) ?_
  set σ3 := σ2.set cM (if evn σ2 (.r cM) < evn σ2 (.k 1) then evn σ2 (.k 1) else σ2.reg cM) with hσ3
  have h3 : σ3.reg cM = max M 1 := by
    simp only [hσ3, St.set_reg, if_true, evn_k, evn_r, h2]; split_ifs <;> omega
  have h3MM : σ3.reg cMM = MM := by simp [hσ3, h2f cMM (by decide), f1 cMM (by decide), hMMr]
  refine runs_iteA_seq (by okt [h3MM]; omega) (by okt [h3]; omega) (fun _ => by okt [h3MM]; omega) ?_
  set σ4 := σ3.set cM (if evn σ3 (.r cMM) < evn σ3 (.r cM) then evn σ3 (.r cMM) else σ3.reg cM) with hσ4
  have h4 : σ4.reg cM = m := by
    simp only [hσ4, St.set_reg, if_true, evn_r, h3, h3MM]; split_ifs <;> omega
  have f4 : ∀ y, y ≠ sMd → y ≠ cM → σ4.reg y = σ.reg y := fun y a1 a2 => by
    simp only [hσ4, hσ3, St.set_reg, if_neg a2]; rw [h2f _ a2, f1 _ a1]
  have a4 : σ4.arr = σ.arr := by simp [hσ4, hσ3, h2a, hσ1]
  have p4 : σ4.pos = σ.pos := by simp [hσ4, hσ3, h2p, hσ1]
  refine runs_seq ?_
  have hbm : bitsFor m ≤ bitsFor MM := bitsFor_mono hmM
  obtain ⟨τ5, c5, hd5, hc5, hp5, hF5, hU5, ha5, hf5⟩ :=
    idxC_run E ρw hρ m MM K N Lc A.aU σ4 hm1 hmM (by rw [f4 cFl (by decide) (by decide), hFl])
      (by rw [f4 cN (by decide) (by decide), hN]) h4 (by rw [f4 cKK (by decide) (by decide), hKr])
      (by rw [f4 dLc (by decide) (by decide), hLr]) (by omega) (by omega) (by omega) hKw hLcw (by omega) hNA
  refine ⟨τ5, c5, hd5, ?_⟩
  -- the registers `idxC` writes
  have nI : ∀ y, (y < 400 ∨ (406 < y ∧ y < 905) ∨ (905 < y ∧ y < 909) ∨ (910 < y ∧ y < 1200) ∨
      1201 < y) → y ≠ sMd → y ≠ cM → τ5.reg y = σ.reg y := fun y hy a2 a3 => by
    rw [hf5 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), f4 y a2 a3]
  rw [hsc]
  rw [p4] at hp5 hF5 hU5
  have hdU : ∀ a, a < A.L → a ≠ A.aU := fun a ha => by simp [GA.aU]; omega
  by_cases hs : (blkD E ρw N MM K m σ.pos).1.isSome
  · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hs
    have hF5' : τ5.reg cFl = 1 := by rw [hF5]; simp only [blkD] at hl; rw [hl]; rfl
    have hll : l.length = N := dfold_length ρw _ N σ.pos l hl
    have hlt := blk_lt E ρw m MM K N σ.pos hmM l hl
    have hlow' := hlow
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hlow'
    have H5 : ValH E e F L b φ ω ρ pt A.aPhi A.aB A.aOm A.aF A.aG A.aD A.aA A.aE A.aPD A.aPA A.aPE A.aRZ A.aPhi
        A.aB A.aRe A.aIm τ5 := by
      refine H.congrA (fun a ha => ?_) (fun y hy => ?_)
      · rw [ha5 a ?_, a4]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        simp only [GA.aU, GA.aPD, GA.aPA, GA.aPE, GA.aRZ] at ha ⊢
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        exact nI y (by omega) (by omega) (by omega)
    have HL5 : LkH E A.aHK A.aLK A.aPS HK LK (Bz s pt) (Rmax d ^ q) Kb τ5 :=
      HL.congr (by rw [ha5 _ (by simp [GA.aHK, GA.aU]), a4]) (by rw [ha5 _ (by simp [GA.aLK, GA.aU]), a4])
        (by rw [ha5 _ (by simp [GA.aPS, GA.aU]), a4]) (fun y hy => nI y (by omega) (by omega) (by omega))
    refine runs_ite (by okt []; omega) (by okt [hF5']; omega) (fun _ => ?_) (fun h => by simp [hF5'] at h)
    obtain ⟨τ6, c6, hd6, hc6, hA61, hA62, ha6, hp6, hf6⟩ :=
      sumP_run e F L b φ ω ρ pt A HK LK N MM Kb x0 τ5 Ac H5 HL5 hK hV hT
        (by
          rw [hf5 sMd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)]
          simp only [hσ4, hσ3, St.set_reg, if_neg (show (sMd:ℕ) ≠ cM by decide)]
          rw [h2f _ (by decide)]; exact h1md)
        (by rw [nI _ (by decide) (by decide) (by decide), hMc])
        (by rw [nI _ (by decide) (by decide) (by decide), hN]) hN0 l hll (hU5 l hl)
        (fun x hx => by have := hlt x hx; omega)
        (by rw [nI _ (by decide) (by decide) (by decide), hA1])
        (by rw [nI _ (by decide) (by decide) (by decide), hA2]) hMw hNw hNA hMMw hxw hBd
    refine ⟨τ6, c6, hd6, fun c0 h0 c1 h1' c2 h2' => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [← hM] at hc6; simp only [ecost_r, ecost_k, cc_zero, cc_one] at h0 h1' h2' ⊢; omega
    · rw [hp6, hp5]; rfl
    · rw [hf6 _ (by simp [sumFr]) (by decide) (by decide) (by decide) (by decide), hF5', if_pos hs]
    · intro u hu
      simp only [blkD] at hl hu; rw [hl] at hu; cases hu
      exact ⟨hA61, hA62⟩
    · intro y hy
      obtain ⟨b1, b2, b3, b4, b5⟩ := ctxR_sumFr y hy
      rw [hf6 y b1 b2 b3 b4 b5]
      simp only [ctxR] at hy
      exact nI y (by omega) (by omega) (by omega)
    · intro a ha; rw [ha6, ha5 a ha, a4]
  · have hF5' : τ5.reg cFl = 0 := by
      have hs' := hs; simp only [blkD] at hs'; rw [hF5, if_neg hs']
    refine runs_ite (by okt []; omega) (by okt [hF5']; omega) (fun h => by simp [hF5'] at h) (fun _ => runs_skip ?_)
    intro c0 h0 c1 h1' c2 h2'
    refine ⟨?_, by rw [hp5]; rfl, by rw [hF5', if_neg hs], fun u hu => absurd (by rw [hu]; rfl) hs, ?_, ?_⟩
    · simp only [ecost_r, ecost_k, cc_zero, cc_one] at h0 h1' h2' ⊢; omega
    · intro y hy; simp only [ctxR] at hy; exact nI y (by omega) (by omega) (by omega)
    · intro a ha; rw [ha5 a ha, a4]

end

end SS.Fast.Impl.HL
