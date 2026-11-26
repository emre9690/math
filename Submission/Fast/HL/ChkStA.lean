import Submission.Fast.HL.ChkPre

/-!
# Pattern step, stage A: decode, the invalid branch, the parameters
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

section
variable (E : Env)

open Classical in
/-- Decode the pattern of index `cP`. -/
theorem prepC_run {q d : ℕ} (A : GA) (pt : Pat q d) (σ : St)
    (hq : σ.reg rQ = q) (hd : σ.reg rD = d) (hcp : σ.reg cP = (ePat q d pt).val)
    (hMw : M3 d < 2 ^ E.w) (hpw : (ePat q d pt).val < 2 ^ E.w)
    (hSw : q * Cc d + 2 ^ 25 * d + 2 ^ 20 * d + 567045 * d + 2 * Cc d < 2 ^ E.w) (hA : E.A * q ≤ 2 ^ (E.w - 1))
    (hw : 30 ≤ E.w) :
    Runs E (prepC A) σ fun τ c => c ≤ q * 203 + 410 ∧
      τ.reg rSD = ∑ j : Fin q, (pt j).1.val ∧ τ.reg rSA = ∑ j : Fin q, (pt j).2.1.val ∧
      τ.reg rSE = ∑ j : Fin q, (pt j).2.2.val ∧
      τ.reg cVT = (if Checksum.Valid pt ∧ TabOK pt then 1 else 0) ∧
      (∀ j : Fin q, τ.arr A.aPD j = (pt j).1.val ∧ τ.arr A.aPA j = (pt j).2.1.val ∧
        τ.arr A.aPE j = (pt j).2.2.val) ∧
      τ.reg rOff = 2 ^ 25 * d ∧ τ.reg rPat = (ePat q d pt).val ∧
      (∀ y, y ≠ rPat → y ≠ cVT → (y < 704 ∨ 720 < y) → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ A.aPD → a ≠ A.aPA → a ≠ A.aPE → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  have h12 : A.aPD ≠ A.aPA := by simp [GA.aPD, GA.aPA]
  have h13 : A.aPD ≠ A.aPE := by simp [GA.aPD, GA.aPE]
  have h23 : A.aPA ≠ A.aPE := by simp [GA.aPA, GA.aPE]
  unfold prepC
  refine runs_asg_seq' E ((ePat q d pt).val) (by okt [hcp]; exact hpw) (by simp [hcp]) fun σ1 h1 h1f h1a h1p => ?_
  refine runs_seq ?_
  obtain ⟨τ2, c2, hd2, hc2, hO⟩ := decC_run (E := E) A.aPD A.aPA A.aPE pt σ1 h12 h13 h23
    (by rw [h1f _ (by decide), hq]) (by rw [h1f _ (by decide), hd]) h1 hMw hpw hSw hA hw
  refine ⟨τ2, c2, hd2, ?_⟩
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hv := hO.val
  have ht := hO.tab
  have hvw : τ2.reg rVal < 2 ^ E.w := by rw [hv]; split_ifs <;> omega
  have htw : τ2.reg rTab < 2 ^ E.w := by rw [ht]; split_ifs <;> omega
  have hpw2 : τ2.reg rVal * τ2.reg rTab < 2 ^ E.w := by
    rw [hv, ht]; split_ifs <;> omega
  refine runs_asg' (τ2.reg rVal * τ2.reg rTab) (by okt []; exact ⟨hvw, htw, hpw2⟩) (by simp)
    fun σ3 h3 h3f h3a h3p => ?_
  refine ⟨?_, by rw [h3f _ (by decide)]; exact hO.sd, by rw [h3f _ (by decide)]; exact hO.sa,
    by rw [h3f _ (by decide)]; exact hO.se, ?_, fun j => by rw [h3a]; exact hO.arr j,
    by rw [h3f _ (by decide)]; exact hO.off, by rw [h3f _ (by decide), hO.frame _ (by decide)]; exact h1,
    fun y a1 a2 a3 => by rw [h3f _ a2, hO.frame _ a3, h1f _ a1],
    fun a b1 b2 b3 => by funext i; rw [h3a, hO.oth a i b1 b2 b3, h1a], by rw [h3p, hO.pos, h1p]⟩
  · simp only [ecost_bin, ecost_r]; omega
  · rw [h3, hv, ht]; by_cases h1 : Checksum.Valid pt <;> by_cases h2 : TabOK pt <;> simp [h1, h2]

end

end SS.Fast.Impl.HL

namespace SS.Fast.Impl.HL
section
variable (E : Env)

/-- The pattern parameters. -/
theorem parC_run {q d : ℕ} (s P : ℕ) (A : GA) (pt : Pat q d) (σ : St)
    (hq : σ.reg rQ = q) (hd : σ.reg rD = d) (hNn : σ.reg rNn = nn (q := q) (d := d) s)
    (hOff : σ.reg rOff = 2 ^ 25 * d)
    (hSD : σ.reg rSD = sDn pt) (hSA : σ.reg rSA = sAn pt) (hSE : σ.reg rSE = sEn pt)
    (hP : σ.reg 514 = P) (hmR : σ.reg mgR = Rmax d ^ q)
    (hPD : ∀ j : Fin q, σ.arr A.aPD j = (pt j).1.val)
    (hB : 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) < 2 ^ E.w) (hdw : 2 ^ 25 * d < 2 ^ E.w)
    (h2d : 2 * d < E.w) (hA : E.A * q ≤ 2 ^ (E.w - 1)) (hw : 34 ≤ E.w)
    (hBw : P + 2 ^ eB s pt < 2 ^ E.w) (hBR : Bz s pt * Rmax d ^ q < 2 ^ E.w) :
    Runs E (parC A) σ fun τ c => c ≤ q * 403 + 1030 ∧
      τ.reg rAQ = aQ s pt ∧ τ.reg rBQ = bQ s pt ∧ τ.reg rSmp = (if Samp s pt then 1 else 0) ∧
      τ.reg rBz = Bz s pt ∧ τ.reg rHc = Hc P (Bz s pt) ∧ τ.reg vaRB = Rmax d ^ q * Bz s pt ∧
      (∀ j : Fin q, τ.arr A.aRZ j = Rz s pt j) ∧
      (∀ y, (y < 711 ∨ y = 712 ∨ (713 < y ∧ y < 721) ∨ y = 724 ∨ 733 < y) → y ≠ vaRB → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ A.aER → a ≠ A.aRZ → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  unfold parC
  refine runs_seq ?_
  obtain ⟨τ1, c1, hd1, ⟨⟨⟨hc1, hAQ, hBQ, hSm, hEB⟩, ha1⟩, hp1⟩, hf1⟩ :=
    (((parB_run (E := E) s pt σ hq hNn hOff hSD hSA hSE hB hdw hw).arr noSto_parB).pos noRnd_parB).frame
  refine ⟨τ1, c1, hd1, ?_⟩
  have f1 : ∀ y, (y < 721 ∨ 728 < y ∨ y = 724) → τ1.reg y = σ.reg y := fun y h => hf1 y (by simp [wr, parB]; omega)
  refine runs_seq ?_
  obtain ⟨τ2, c2, hd2, hc2, hBz, hHc, hf2, ha2, hp2⟩ :=
    bzC_run (E := E) s pt P τ1 hEB (by rw [f1 _ (by decide), hP]) hBw
  refine ⟨τ2, c2, hd2, ?_⟩
  have f2 : ∀ y, (y < 721 ∨ 728 < y ∨ y = 724) → y ≠ rBz → y ≠ rHc → τ2.reg y = σ.reg y := fun y h a1 a2 => by
    rw [hf2 y a1 a2, f1 y h]
  have h12 : A.aPD ≠ A.aER := by simp [GA.aPD, GA.aER]
  have h13 : A.aPD ≠ A.aRZ := by simp [GA.aPD, GA.aRZ]
  have h23 : A.aER ≠ A.aRZ := by simp [GA.aER, GA.aRZ]
  refine runs_seq ?_
  obtain ⟨τ3, c3, hd3, hc3, hrz, hf3, ha3, hp3⟩ :=
    rzC_run (E := E) A.aPD A.aER A.aRZ s pt τ2 h12 h13 h23 (by rw [f2 _ (by decide) (by decide) (by decide), hq])
      (by rw [f2 _ (by decide) (by decide) (by decide), hd]) (by rw [f2 _ (by decide) (by decide) (by decide), hOff])
      (by rw [hf2 _ (by decide) (by decide)]; exact hAQ) (by rw [hf2 _ (by decide) (by decide)]; exact hBQ)
      (fun j => by rw [ha2, ha1]; exact hPD j) hB h2d hA hw
  refine ⟨τ3, c3, hd3, ?_⟩
  have nz : ∀ y, (y < 711 ∨ y = 712 ∨ (713 < y ∧ y < 721) ∨ 723 < y) → y ≠ 730 → y ∉ rzW := fun y h h' => by
    simp only [rzW, List.mem_cons, List.not_mem_nil, or_false]; omega
  have g3 : ∀ y, y ∉ rzW → τ3.reg y = τ2.reg y := hf3
  have h3R : τ3.reg mgR = Rmax d ^ q := by
    rw [g3 _ (nz _ (by decide) (by decide)), f2 _ (by decide) (by decide) (by decide), hmR]
  have h3B : τ3.reg rBz = Bz s pt := by rw [g3 _ (nz _ (by decide) (by decide)), hBz]
  have hRq1 : 1 ≤ Rmax d ^ q := Nat.one_le_pow _ _ (by unfold Rmax; positivity)
  have hBz1 : 1 ≤ Bz s pt := Nat.one_le_two_pow
  have hRqw : Rmax d ^ q < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hBz1) hBR
  have hBzw : Bz s pt < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hRq1) hBR
  refine runs_asg' (Rmax d ^ q * Bz s pt) (by okt [h3R, h3B]; exact ⟨hRqw, hBzw, by rw [Nat.mul_comm]; exact hBR⟩) (by simp [h3R, h3B])
    fun σ4 h4 h4f h4a h4p => ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h4, ?_, ?_, ?_, ?_⟩
  · simp only [ecost_bin, ecost_r]; omega
  · rw [h4f _ (by decide), g3 _ (nz _ (by decide) (by decide)), hf2 _ (by decide) (by decide)]; exact hAQ
  · rw [h4f _ (by decide), g3 _ (nz _ (by decide) (by decide)), hf2 _ (by decide) (by decide)]; exact hBQ
  · rw [h4f _ (by decide), g3 _ (nz _ (by decide) (by decide)), hf2 _ (by decide) (by decide)]; exact hSm
  · rw [h4f _ (by decide)]; exact h3B
  · rw [h4f _ (by decide), g3 _ (nz _ (by decide) (by decide)), hHc]
  · intro j; rw [h4a]; exact (hrz j).2
  · intro y hy hv
    rw [h4f _ hv, g3 _ (nz _ (by omega) (by omega)), f2 _ (by omega) (by omega) (by omega)]
  · intro a b1 b2; funext i; rw [h4a, ha3 a i b1 b2, ha2, ha1]
  · rw [h4p, hp3, hp2, hp1]

end
end SS.Fast.Impl.HL
