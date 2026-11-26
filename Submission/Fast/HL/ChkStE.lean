import Submission.Fast.HL.ChkStD

/-!
# Pattern step, stage E: a valid pattern (`vtC`): parameters, keys, groups, overflow test, draws
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-- The cost bound of `vtC`. -/
def vtB (q d n L N K Kb Lc CL HB : ℕ) : ℕ :=
  q * 403 + HB * (q * (Rmax d * (d * 253 + 363) + 23) + 40 * q + 50) + 80 * (q + 1) * (CL + 1) +
    350 * (CL * (Nat.log 2 CL + 1) + 1) + CL * (86 * Kb + 60) + N * (23 * K + 43) + 15 * Lc +
    (N + CL) * (86 * Kb + cvB q d n L + 120) + 2000

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)
variable {P : ℕ} [NeZero P] {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b φ : Co q d s → ZMod P)
  (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)

include hρ in
open Classical in
set_option maxHeartbeats 2000000 in
/-- **A valid pattern.** -/
theorem vtC_run (A : GA) (N MM K Kb Lc CL CD HB : ℕ) (x0 : Fin MM) (σ : St) (Ac : ℤ × ℤ)
    (G : GH E P q d s n e F L N MM K Kb Lc CL CD HB) (HC : Ctx E e F L b ρ A N MM K Kb Lc CL CD φ ω σ)
    (hlow : A.Low) (hV : Checksum.Valid pt) (hT : TabOK pt)
    (hSD : σ.reg rSD = ∑ j : Fin q, (pt j).1.val) (hSA : σ.reg rSA = ∑ j : Fin q, (pt j).2.1.val)
    (hSE : σ.reg rSE = ∑ j : Fin q, (pt j).2.2.val)
    (hPD : ∀ j : Fin q, σ.arr A.aPD j = (pt j).1.val) (hPA : ∀ j : Fin q, σ.arr A.aPA j = (pt j).2.1.val)
    (hPE : ∀ j : Fin q, σ.arr A.aPE j = (pt j).2.2.val)
    (hOff : σ.reg rOff = 2 ^ 25 * d) (hPat : σ.reg rPat = (ePat q d pt).val)
    (hFl : σ.reg cFl = 1) (hA1 : σ.reg cA1 = zenc E.w Ac.1) (hA2 : σ.reg cA2 = zenc E.w Ac.2) :
    Runs E (vtC A) σ fun τ c => c ≤ vtB q d n L N K Kb Lc CL HB ∧ Ctx E e F L b ρ A N MM K Kb Lc CL CD φ ω τ ∧
      (Ovf b φ ω CL CD pt → τ.pos = σ.pos ∧ τ.reg cFl = 0) ∧
      (¬ Ovf b φ ω CL CD pt →
        τ.pos = (blkD E ρw N MM K (sCnt b φ ω MM pt) σ.pos).2 ∧
        τ.reg cFl = (if (blkD E ρw N MM K (sCnt b φ ω MM pt) σ.pos).1.isSome then 1 else 0) ∧
        ∀ u, (blkD E ρw N MM K (sCnt b φ ω MM pt) σ.pos).1 = some u →
          τ.reg cA1 = zenc E.w (Ac + outPt e F L N MM b φ ω ρ pt (fun t => u.getD t.val x0)).1 ∧
          τ.reg cA2 = zenc E.w (Ac + outPt e F L N MM b φ ω ρ pt (fun t => u.getD t.val x0)).2) := by
  have hlow' := hlow
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hlow'
  have hw := G.w34
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.2 (NeZero.ne P)
  have hCLw : CL + 1 < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) G.Cw
  have hRq : 1 ≤ Rmax d ^ q := Nat.one_le_iff_ne_zero.2 (by unfold Rmax; positivity)
  have hB1 : 1 ≤ Bz s pt := Bz_pos pt
  have hH1 : 1 ≤ Hc P (Bz s pt) := Hc_pos' hP1 (Bz_pos pt)
  obtain ⟨p1, p2, p3, -, p5, p6⟩ := prod3_lt hH1 hRq hB1 (G.zK pt hV hT)
  unfold vtC
  refine runs_seq ?_
  obtain ⟨σ2, c2, hd2, hc2, hAQ, hBQ, hSm, hBz, hHc, hRB, hRZ, hf2, ha2, hp2⟩ :=
    parC_run E s P A pt σ HC.xq HC.xd HC.xnn hOff hSD hSA hSE HC.xp HC.xmr hPD G.bB G.hdw G.d2 G.aq hw
      (G.zB pt hV hT) (by rw [mul_comm]; exact p3)
  refine ⟨σ2, c2, hd2, ?_⟩
  have hr2 : ∀ y, ctxR y → σ2.reg y = σ.reg y := fun y hy => by
    simp only [ctxR] at hy; exact hf2 y (by omega) (by omega)
  have ha2' : ∀ a, a < A.L + 3 → σ2.arr a = σ.arr a := fun a ha =>
    ha2 a (by simp [GA.aER]; omega) (by simp [GA.aRZ]; omega)
  have HC2 := Ctx.congr E e F L b ρ A N MM K Kb Lc CL CD HC hlow (fun a ha => ha2' a (by omega)) hr2
  obtain ⟨KH, VH⟩ := mkKV E e F L b φ ω ρ pt A N MM K Kb Lc CL CD HB σ2 G HC2 hlow hV hT
    (fun j => by rw [ha2' _ (by simp only [GA.aPD]; omega)]; exact hPD j)
    (fun j => by rw [ha2' _ (by simp only [GA.aPA]; omega)]; exact hPA j)
    (fun j => by rw [ha2' _ (by simp only [GA.aPE]; omega)]; exact hPE j)
    (by rw [hf2 _ (by decide) (by decide)]; exact hOff) (by rw [hf2 _ (by decide) (by decide)]; exact hPat)
    hAQ hBQ hBz hHc hRB hRZ
  have hFl2 : σ2.reg cFl = 1 := by rw [hf2 _ (by decide) (by decide)]; exact hFl
  have hA12 : σ2.reg cA1 = zenc E.w Ac.1 := by rw [hf2 _ (by decide) (by decide)]; exact hA1
  have hA22 : σ2.reg cA2 = zenc E.w Ac.2 := by rw [hf2 _ (by decide) (by decide)]; exact hA2
  have hX := Nat.mul_le_mul_right (q * (Rmax d * (d * 253 + 363) + 23) + 40 * q + 50) (G.zH pt hV hT)
  refine runs_seq ?_
  obtain ⟨σ3, c3, hd3, hc3, hOv, hMH, hML, h600, hlH, hlL, hAHa, hALa, hf3, ha3, hp3⟩ :=
    keysC_den b φ ω pt A.aPhi A.aB A.aOm A.aF A.aG A.aPA A.aPE A.aRZ A.aCnt A.aLst A.aHK A.aSc CL σ2 KH
  refine ⟨σ3, c3, hd3, ?_⟩
  have pr3 : ∀ y, prot2 y → σ3.reg y = σ2.reg y := fun y hy => hf3 y (prot2_kW y hy)
  have ar3 : ∀ a, a < A.L + 5 → σ3.arr a = σ2.arr a := fun a ha =>
    ha3 a (by simp only [GA.aLst]; omega) (by simp only [GA.aCnt]; omega) (by simp only [GA.aHK]; omega)
      (by simp only [GA.aSc]; omega)
  have hkv : σ3.reg kOv < 2 ^ E.w := by rw [hOv]; split_ifs <;> omega
  -- the final context, from frames relative to `σ2`
  have fin : ∀ τ : St, (∀ y, ctxR y → τ.reg y = σ2.reg y) → (∀ a, a < A.L + 5 → τ.arr a = σ2.arr a) →
      Ctx E e F L b ρ A N MM K Kb Lc CL CD φ ω τ := fun τ h1 h2 =>
    Ctx.congr E e F L b ρ A N MM K Kb Lc CL CD HC2 hlow (fun a ha => h2 a (by omega)) h1
  refine runs_ite (by okt []; omega) (by okt []; exact hkv) (fun h => ?_) (fun h => ?_)
  · -- key overflow
    have hk1 : CL < nHi b φ ω pt ∨ CL < nLo b ω pt := by
      by_contra hc; simp only [evn_k, evn_r, hOv, if_neg hc] at h; omega
    have hO : Ovf b φ ω CL CD pt := ⟨hV, hT, by rcases hk1 with h | h <;> simp [h]⟩
    refine runs_asg' 0 (by okt []; omega) rfl fun τ t1 t2 t3 t4 => ⟨?_, fin τ (fun y hy => by
      rw [t2 y (by simp only [ctxR] at hy; omega), pr3 y (Or.inl hy)]) (fun a ha => by rw [t3, ar3 a ha]),
      fun _ => ⟨by rw [t4, hp3, hp2], t1⟩, fun hn => absurd hO hn⟩
    simp only [ecost_k, ecost_r, cc_zero, vtB]; omega
  · have hk0 : ¬ (CL < nHi b φ ω pt ∨ CL < nLo b ω pt) := by
      intro hc; simp only [evn_k, evn_r, hOv, if_pos hc] at h; omega
    have hnH : nHi b φ ω pt ≤ CL := by omega
    have hnL : nLo b ω pt ≤ CL := by omega
    have hHa3 := hAHa hnH
    obtain ⟨hSa3, h600'⟩ := hALa hnL
    have hlog : nLo b ω pt * (Nat.log 2 (nLo b ω pt) + 1) ≤ CL * (Nat.log 2 CL + 1) :=
      Nat.mul_le_mul hnL (by have := Nat.log_mono_right (b := 2) hnL; omega)
    have hCA := G.CA
    refine runs_seq ?_
    unfold grpC
    refine runs_seq ?_
    obtain ⟨σ4, c4, hd4, hc4, ⟨LK, hLa4, hoL, hLKl, hKOK⟩, hf4, ha4, hp4⟩ :=
      keysSort_den (E := E) b φ ω pt A.aSc A.aLK σ3 (by simp only [GA.aSc, GA.aLK]; omega) G.A0 (by omega)
        (le_trans (Nat.mul_le_mul_left _ (by omega)) hCA) hSa3 h600'
    refine ⟨σ4, c4, hd4, ?_⟩
    have pr4 : ∀ y, prot2 y → σ4.reg y = σ2.reg y := fun y hy => by
      rw [hf4 y (by simp only [prot2, ctxR] at hy; omega), pr3 y hy]
    have ar4 : ∀ a, a < A.L + 5 → σ4.arr a = σ2.arr a := fun a ha => by
      rw [ha4 a (by simp only [GA.aSc]; omega) (by simp only [GA.aLK]; omega), ar3 a ha]
    have hHa4 : ArrL A.aHK (KeysM.HKl b φ ω pt) σ4 := fun i hi => by
      rw [ha4 _ (by simp only [GA.aSc, GA.aHK]; omega) (by simp only [GA.aLK, GA.aHK]; omega)]; exact hHa3 i hi
    have hMH4 : σ4.reg kMH = (KeysM.HKl b φ ω pt).length := by
      rw [hf4 _ (by decide), hMH, hlH]; omega
    have hBz4 : σ4.reg rBz = Bz s pt := by rw [pr4 _ (by simp [prot2])]; exact hBz
    have hmR4 : σ4.reg mgR = Rmax d ^ q := by rw [pr4 _ (by simp [prot2, ctxR])]; exact HC2.xmr
    have hmK4 : σ4.reg mgK = Kb := by rw [pr4 _ (by simp [prot2, ctxR])]; exact HC2.xmk
    have hlHw : (KeysM.HKl b φ ω pt).length < 2 ^ E.w := by rw [hlH]; omega
    refine runs_asg_seq' E (KeysM.HKl b φ ω pt).length (by okt [hMH4]; exact hlHw) (by simp [hMH4])
      fun σa ha1 ha2 ha3 ha4' => ?_
    refine runs_asg_seq' E (Bz s pt) (by okt [ha2 rBz (by decide), hBz4]; omega)
      (by simp [ha2 rBz (by decide), hBz4]) fun σb hb1 hb2 hb3 hb4 => ?_
    have hLw : LK.length < 2 ^ E.w := by omega
    refine runs_asg_seq' E LK.length (by okt [hb2 oL (by decide), ha2 oL (by decide), hoL]; exact hLw)
      (by simp [hb2 oL (by decide), ha2 oL (by decide), hoL])
      fun σc hc1 hc2 hc3 hc4' => ?_
    have frc : ∀ y, y ≠ mgN → y ≠ mgB → y ≠ mgL → σc.reg y = σ4.reg y := fun y a1 a2 a3 => by
      rw [hc2 y a3, hb2 y a2, ha2 y a1]
    have arc : σc.arr = σ4.arr := by rw [hc3, hb3, ha3]
    have pc : σc.pos = σ4.pos := by rw [hc4', hb4, ha4']
    have hcN : σc.reg mgN = (KeysM.HKl b φ ω pt).length := by rw [hc2 mgN (by decide), hb2 mgN (by decide)]; exact ha1
    have hcB : σc.reg mgB = Bz s pt := by rw [hc2 mgB (by decide)]; exact hb1
    have hcR : σc.reg mgR = Rmax d ^ q := by rw [frc mgR (by decide) (by decide) (by decide)]; exact hmR4
    have hcK : σc.reg mgK = Kb := by rw [frc mgK (by decide) (by decide) (by decide)]; exact hmK4
    refine runs_seq ?_
    have hAK := allK_lt' b φ ω pt hKOK
    have hHK := hk_lt b φ ω pt hKOK
    have hLK := lk_lt b φ ω pt hKOK
    have hMcl : (allK (Bz s pt) (Rmax d ^ q) (KeysM.HKl b φ ω pt) LK).length ≤ CL * CL :=
      le_trans (allK_length_le _ _ _ _) (Nat.mul_le_mul (by omega) (by omega))
    have hCLK := G.CLK
    obtain ⟨σd, cd, hdd, hcd, hMg, hPS, -, hbd, hfd, hpd⟩ :=
      groupsC_den (E := E) A.aHK A.aLK A.aPS (KeysM.HKl b φ ω pt) LK (Bz s pt) (Rmax d ^ q) Kb σc
        (by simp only [GA.aPS, GA.aHK]; omega) (by simp only [GA.aPS, GA.aLK]; omega) G.A0 (by omega)
        (by omega) (Bz_pos pt) p3 (fun x hx => by have := hHK x hx; omega) hKOK.ls
        (le_trans (Nat.mul_le_mul_left _ (by omega)) hCA) (le_trans (Nat.mul_le_mul_left _ (by omega)) hCA)
        (by have := G.CCw; omega) (fun i hi => by rw [arc]; exact hHa4 i hi) (fun i hi => by rw [arc]; exact hLa4 i hi)
        hcN hcB hcR hc1 hcK G.Kbw (by omega)
    refine ⟨σd, cd, hdd, ?_⟩
    have LH : LkH E A.aHK A.aLK A.aPS (KeysM.HKl b φ ω pt) LK (Bz s pt) (Rmax d ^ q) Kb σd :=
      { hA := G.A0, hw := by omega, hB := Bz_pos pt, hRw := p5,
        hHw := fun x hx => by
          have h1 := Nat.mul_le_mul_right (Bz s pt) (hHK x hx)
          rw [add_mul, one_mul] at h1; have := G.zK pt hV hT; omega
        hLw := fun x hx => by have := hLK x hx; omega
        hL := hKOK.ls, hAH := le_trans (Nat.mul_le_mul_left _ (by omega)) hCA,
        hAL := le_trans (Nat.mul_le_mul_left _ (by omega)) hCA, hMw := by have := G.CCw; omega,
        hHa := fun i hi => by rw [hbd _ (by simp only [GA.aPS, GA.aHK]; omega), arc]; exact hHa4 i hi,
        hLa := fun i hi => by rw [hbd _ (by simp only [GA.aPS, GA.aLK]; omega), arc]; exact hLa4 i hi,
        hPS := hPS,
        xN := by rw [hfd mgN (by decide)]; exact hcN,
        xB := by rw [hfd mgB (by decide)]; exact hcB,
        xR := by rw [hfd mgR (by decide)]; exact hcR,
        xL := by rw [hfd mgL (by decide)]; exact hc1,
        xK := by rw [hfd mgK (by decide)]; exact hcK,
        hKw := G.Kbw, hLK := by omega, hHK := by omega }
    have hMcE : (allK (Bz s pt) (Rmax d ^ q) (KeysM.HKl b φ ω pt) LK).length = Mc b φ ω pt :=
      length_allK b φ ω pt _ _ hKOK
    have pr5 : ∀ y, prot2 y → σd.reg y = σ2.reg y := fun y hy => by
      rw [hfd y (prot2_grpW y hy), frc y (by simp only [prot2, ctxR] at hy; omega)
        (by simp only [prot2, ctxR] at hy; omega) (by simp only [prot2, ctxR] at hy; omega), pr4 y hy]
    have ar5 : ∀ a, a < A.L + 5 → σd.arr a = σ2.arr a := fun a ha => by
      rw [hbd a (by simp only [GA.aPS]; omega), arc, ar4 a ha]
    have hMcw : Mc b φ ω pt < 2 ^ E.w := by have := G.CCw; omega
    refine runs_asg' (Mc b φ ω pt) (by okt [hMg]; omega) (by simp [hMg, hMcE]) fun σe he1 he2 he3 he4 => ?_
    -- the overflow test
    have pr6 : ∀ y, prot2 y → σe.reg y = σ2.reg y := fun y hy => by
      rw [he2 y (by simp only [prot2, ctxR] at hy; omega), pr5 y hy]
    set sm : ℕ := if Samp s pt then 1 else 0 with hsm
    set ok : ℕ := if CD < Mc b φ ω pt then 1 else 0 with hok
    have hsm1 : sm ≤ 1 := by rw [hsm]; split_ifs <;> omega
    have hok1 : ok ≤ 1 := by rw [hok]; split_ifs <;> omega
    have hSm5 : σe.reg rSmp = sm := by rw [pr6 rSmp (by simp [prot2])]; exact hSm
    have hCD5 : σe.reg cCD = CD := by rw [pr6 cCD (by simp [prot2, ctxR])]; exact HC2.xcd
    have hCDw := G.CDw
    have hov1 : (1 - sm) * ok ≤ 1 := by
      interval_cases sm <;> interval_cases ok <;> simp
    refine runs_seq ?_
    unfold ovC
    refine runs_ite2A_seq (by okt [hCD5]; omega) (by okt [he1]; omega) (fun _ => by okt []; omega)
      (fun _ => by okt []; omega) ?_
    have hokv : (if evn σe (.r cCD) < evn σe (.r cMc) then evn σe (.k 1) else evn σe (.k 0)) = ok := by
      simp only [evn_r, evn_k, hCD5, he1, hok]
    rw [hokv]
    have hSm5' : (σe.set cOk ok).reg rSmp = sm := by simp only [St.set_reg]; exact hSm5
    have hOk5 : (σe.set cOk ok).reg cOk = ok := by simp
    refine runs_asg' ((1 - sm) * ok) (by okt [hSm5', hOk5, hSm5]; have := lt_of_le_of_lt hov1 h1w; omega) (by simp only [evn_mul, evn_sub, evn_k, evn_r, hSm5', hOk5])
      fun σf hf1 hf2 hf3 hf4 => ?_
    intro c0 hc0
    have prf : ∀ y, prot2 y → σf.reg y = σ2.reg y := fun y hy => by
      rw [hf2 y (by simp only [prot2, ctxR] at hy; omega), St.set_reg,
        if_neg (by simp only [prot2, ctxR] at hy; omega), pr6 y hy]
    have arf : ∀ a, a < A.L + 5 → σf.arr a = σ2.arr a := fun a ha => by
      rw [hf3, St.set_arr, he3, ar5 a ha]
    have pf : σf.pos = σ.pos := by rw [hf4, St.set_pos, he4, hpd, pc, hp4, hp3, hp2]
    have hMcB : Mc b φ ω pt ≤ CL * CL := by rw [← hMcE]; exact hMcl
    have hnHB : (KeysM.HKl b φ ω pt).length * (86 * Kb + 60) ≤ CL * (86 * Kb + 60) :=
      Nat.mul_le_mul_right _ (by omega)
    refine runs_ite (by okt []; omega) (by okt [hf1]; omega) (fun h => ?_) (fun h => ?_)
    · -- match-count overflow
      have hO : Ovf b φ ω CL CD pt := by
        refine ⟨hV, hT, Or.inr (Or.inr ?_)⟩
        simp only [evn_k, evn_r, hf1] at h
        have h1 : sm = 0 := by
          rcases Nat.lt_or_ge 0 sm with h' | h'
          · have : sm = 1 := by omega
            rw [this] at h; simp at h
          · omega
        have h2 : ok = 1 := by
          rcases Nat.lt_or_ge 0 ok with h' | h'
          · omega
          · have : ok = 0 := by omega
            rw [this] at h; simp at h
        refine ⟨fun hs => ?_, ?_⟩
        · have : sm = 1 := by rw [hsm, if_pos hs]
          omega
        · by_contra hc; have : ok = 0 := by rw [hok, if_neg hc]
          omega
      refine runs_asg' 0 (by okt []; omega) rfl fun τ t1 t2 t3 t4 => ⟨?_, fin τ (fun y hy => by
        rw [t2 y (by simp only [ctxR] at hy; omega), prf y (Or.inl hy)]) (fun a ha => by rw [t3, arf a ha]),
        fun _ => ⟨by rw [t4, pf], t1⟩, fun hn => absurd hO hn⟩
      simp only [ecost_k, ecost_r, ecost, cc_zero, cc_one, vtB] at hc0 ⊢
      omega
    · -- the draws
      have hnO : ¬ Ovf b φ ω CL CD pt := by
        rintro ⟨-, -, hc | hc | ⟨hs, hc⟩⟩
        · exact hk0 (Or.inl hc)
        · exact hk0 (Or.inr hc)
        · apply h
          simp only [evn_k, evn_r, hf1]
          have : sm = 0 := by rw [hsm, if_neg hs]
          have : ok = 1 := by rw [hok, if_pos hc]
          subst_vars; simp_all
      have Hf : ValH E e F L b φ ω ρ pt A.aPhi A.aB A.aOm A.aF A.aG A.aD A.aA A.aE A.aPD A.aPA A.aPE A.aRZ
          A.aPhi A.aB A.aRe A.aIm σf := by
        refine VH.congrA (fun a ha => ?_) (fun y hy => ?_)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          refine arf a ?_
          simp only [GA.aPD, GA.aPA, GA.aPE, GA.aRZ] at ha
          omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          refine prf y ?_
          rcases hy with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp [prot2, ctxR]
      have HLf : LkH E A.aHK A.aLK A.aPS (KeysM.HKl b φ ω pt) LK (Bz s pt) (Rmax d ^ q) Kb σf :=
        LH.congr (by rw [hf3, St.set_arr, he3]) (by rw [hf3, St.set_arr, he3]) (by rw [hf3, St.set_arr, he3])
          (fun y hy => by
            rcases hy with h|h|h|h|h <;> subst h <;> simp [hf2, he2])
      have HCf := fin σf (fun y hy => prf y (Or.inl hy)) arf
      have hBd : N * (Mc b φ ω pt * 2 ^ (F + 1)) < 2 ^ (E.w - 2) := by
        have := G.Bd
        have h3 : N * (Mc b φ ω pt * 2 ^ (F + 1)) ≤ N * (CL * CL * 2 ^ (F + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hMcB)
        omega
      have hzK := G.zK pt hV hT
      obtain ⟨τ, c, hdτ, hc, hp, hfl, hacc, hfr, har⟩ := drawC_run E ρw hρ e F L b φ ω ρ pt A (KeysM.HKl b φ ω pt) LK N MM K Kb Lc x0 σf Ac Hf HLf hKOK
        hV hT hlow (by rw [prf rSmp (by simp [prot2])]; exact hSm) (by rw [prf cFl (by simp [prot2])]; exact hFl2)
        (by rw [hf2 cMc (by decide), St.set_reg, if_neg (by decide)]; exact he1) HCf.xn G.N0 HCf.xmm HCf.xk HCf.xlc
        (by rw [prf cA1 (by simp [prot2])]; exact hA12) (by rw [prf cA2 (by simp [prot2])]; exact hA22)
        G.MM1 G.bML G.bMw G.Kw G.Lcw hMcw G.Nw G.NA G.MMw (fun x hx => (hAK x hx).trans hzK) hBd
      refine ⟨τ, c, hdτ, ?_⟩
      refine ⟨?_, Ctx.congr E e F L b ρ A N MM K Kb Lc CL CD HCf hlow
          (fun a ha => har a (by simp only [GA.aU]; omega)) hfr,
        fun hO => absurd hO hnO, fun _ => ⟨by rw [hp, pf], by rw [hfl, pf], fun u hu => hacc u (by rw [pf]; exact hu)⟩⟩
      have hY : (N + (if Samp s pt then 0 else Mc b φ ω pt)) * (86 * Kb + cvB q d n L + 120) ≤
          (N + CL) * (86 * Kb + cvB q d n L + 120) := by
        refine Nat.mul_le_mul_right _ (Nat.add_le_add_left ?_ _)
        have hCDL := G.CDL
        by_cases hs : Samp s pt
        · rw [if_pos hs]; omega
        · rw [if_neg hs]
          by_contra hc
          exact hnO ⟨hV, hT, Or.inr (Or.inr ⟨hs, by omega⟩)⟩
      simp only [ecost_k, ecost_r, ecost, cc_zero, cc_one, vtB] at hc0 ⊢
      omega

end

end SS.Fast.Impl.HL
