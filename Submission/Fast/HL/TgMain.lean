import Submission.Fast.HL.TgFin

/-!
# The per-target routine on the machine

`tgtC oc aFnd`: restore the constants the previous target overwrote and set the target residue, run the
checksum `chkM`, run the `n` carry stages (each with the output routine `oc`, carry target `t % P + r P`),
accumulating their found masks, then the verdict.  `tgtC_run`: from a state meeting `TgtPre` (which does not
depend on the target) with the target's residue in `tgTm` and `zenc t` in `tgt`, the routine reads exactly
the words of `targetRun chk st (· ∘ e) (decR P)`, leaves its verdict bit in `tgO`, keeps `TgtPre`, and leaves
registers `≥ 1709` and arrays `≥ 1706` alone.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-- Clear the checksum flag and the draw flag, restore `fF, fQ, fL, dLc`, and set `vaRo` to the residue. -/
def tgRst : Cm :=
  .seq (.asg cFl (.k 0)) (.seq (.asg 510 (.r svF)) (.seq (.asg 511 (.r svQ)) (.seq (.asg 513 (.r svL))
    (.seq (.asg 904 (.r svB)) (.seq (.asg 902 (.k 0)) (.asg vaRo (.r tgTm)))))))

/-- **The per-target routine.** -/
def tgtC (oc : Cm) (aFnd : ℕ) : Cm :=
  .seq tgRst (.seq (chkM tgA) (.seq (.asg tgL (.k 0)) (.seq (tgLp oc aFnd) tgFin)))

/-- Its cost bound. -/
def tgTB (q d n L N K Kb Lc CL HB m h Ka Lc2 R Ntr Cout Fmax : ℕ) : ℕ :=
  chkB q d n L N K Kb Lc CL HB + n * (tgSB n m h Ka Lc2 R Ntr Cout + Fmax * 15 + 33) + tgVB n (n * Fmax) + 60

instance : DecidablePred tgCkR := fun y => by unfold tgCkR; infer_instance

set_option maxRecDepth 100000 in
theorem tg_chkM_ck_all : (wr (chkM tgA)).all (fun y => decide (¬ tgCkR y)) = true := by
  decide +kernel

theorem tg_chkM_ck (y : ℕ) (h : y ∈ wr (chkM tgA)) : ¬ tgCkR y := by
  have := List.all_eq_true.mp tg_chkM_ck_all y h; simpa using this

theorem tg_runP_target {w n P : ℕ} [NeZero P] {Φ : Type} (chk : Prog (BitVec w) (Option (Φ × ℂ)))
    (st : ℕ → Prog (BitVec w) (TOut n)) (toφ : Φ → Fin n → ZMod P)
    (dec : (Fin n → ZMod P) → ℂ → Finset (Finset (Fin n)) → Bool) (ρw : ℕ → BitVec w) (p : ℕ) :
    runP (targetRun chk st toφ dec) ρw p =
      ((runP chk ρw p).1.elim false (fun r => tVerdict dec (runP (seqL (List.range n) st) ρw (runP chk ρw p).2).1
        (toφ r.1) r.2), (runP (seqL (List.range n) st) ρw (runP chk ρw p).2).2) := by
  simp [targetRun, runP_bind]

/-- **The target-independent precondition** of `tgtC`. -/
structure TgtPre (E : Env) (P : ℕ) [NeZero P] {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (c : Fin n → ℤ)
    (N MM K Kb Lc CL CD HB m h cap W L' k' Ka Lc2 R Ntr Fmax : ℕ) (σ : St) : Prop where
  G : GH E P q d s n e F L N MM K Kb Lc CL CD HB
  G2 : GH2 E P q d s n Lc
  ck : ∃ (ρ0 : ZMod P) (σ0 : St), ChkI E e F L (bCo e c) ρ0 tgA N MM K Kb Lc CL CD σ0 ∧
    (∀ y, tgCkR y → y ≠ 510 → y ≠ 511 → y ≠ 513 → y ≠ 904 → σ.reg y = σ0.reg y) ∧
    (∀ a, tgCkA a → σ.arr a = σ0.arr a)
  kp : ∃ t0 T0 : ℤ, oKeep E m h cap W c P t0 T0 σ
  p_N : σ.reg apN = n
  p_K : σ.reg apK = Ka
  p_m : σ.reg apm = m
  p_H : σ.reg atH1 = h + 1
  p_Lc : σ.reg atLc = Lc2
  p_qA : σ.reg aqA = 2 ^ L'
  p_qB : σ.reg aqB = 2 ^ (L' + k')
  p_qR : σ.reg aqR = R
  v_F : σ.reg svF = F
  v_Q : σ.reg svQ = 2 ^ F
  v_L : σ.reg svL = L
  v_B : σ.reg svB = Lc
  v_N : σ.reg svN = Ntr
  v_P : σ.reg svP = P
  v_n : σ.reg svn = n
  v_Mk : σ.reg svMk = 2 ^ n - 1
  v_Nn : σ.reg tgNn = n
  n_nw : n < E.w
  n_mn : m ≤ n
  n_Kw : Ka < 2 ^ E.w
  n_ρw : ∀ p, E.ρ p < 2 ^ E.w
  n_hw : h + 1 < 2 ^ E.w
  n_Lcw : Lc2 < 2 ^ E.w
  n_bh : bitsFor (h + 1) ≤ Lc2 + 1
  n_bhw : bitsFor (h + 1) < E.w
  n_L1 : 1 ≤ L'
  n_Lk : L' + k' ≤ Lc2 + 1
  n_Lkw : L' + k' < E.w
  n_Bw : 2 ^ (L' + k') + 2 < 2 ^ E.w
  n_Rw : (R + 2) * (R + 2) < 2 ^ E.w
  n_RB : 2 ^ (L' + k') < (R + 2) * (R + 2)
  n_Nw : Ntr < 2 ^ E.w
  n_capF : Ntr * cap ≤ Fmax
  n_nP : n * P < 2 ^ E.w
  n_nF : n * Fmax < 2 ^ E.w
  n_AM : E.A * (n * Fmax + 1) ≤ 2 ^ (E.w - 1)
  v_w : 2 * dcF (n * Fmax) + 6 ≤ E.w
  v_Aw : E.A * (4 * (n * Fmax) + n + dcF (n * Fmax) + 4) ≤ 2 ^ (E.w - 1)
  v_Pw : P * 2 ^ (F + dcF (n * Fmax)) < 2 ^ (E.w - 2)
  v_Z : ∀ (ρ' : ZMod P) (ρw' : ℕ → BitVec E.w) (p : ℕ) (φ : Co q d s → ZMod P) (z : ℂ),
    (runP (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ' c)) ρw' p).1 = some (φ, z) →
    ∀ Z : ℤ × ℤ, z = scl n P * toC F Z →
      (|Z.1| + |Z.2| + ((n * Fmax : ℕ) : ℤ) + 1) * 2 ^ (n + dcF (n * Fmax) + 2) < 2 ^ (E.w - 2)

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

theorem tgRst_den (σ : St) (hF : σ.reg svF < 2 ^ E.w) (hQ : σ.reg svQ < 2 ^ E.w) (hL : σ.reg svL < 2 ^ E.w)
    (hB : σ.reg svB < 2 ^ E.w) (hT : σ.reg tgTm < 2 ^ E.w) :
    ∃ σ1, den E tgRst σ = (.ok σ1, 14) ∧ σ1.reg cFl = 0 ∧ σ1.reg 510 = σ.reg svF ∧ σ1.reg 511 = σ.reg svQ ∧
      σ1.reg 513 = σ.reg svL ∧ σ1.reg 904 = σ.reg svB ∧ σ1.reg 902 = 0 ∧ σ1.reg vaRo = σ.reg tgTm ∧
      (∀ y, y ≠ cFl → y ≠ 510 → y ≠ 511 → y ≠ 513 → y ≠ 904 → y ≠ 902 → y ≠ vaRo → σ1.reg y = σ.reg y) ∧
      σ1.arr = σ.arr ∧ σ1.pos = σ.pos := by
  have d1 := al_set0 (E := E) σ cFl
  set s1 := σ.set cFl 0
  have d2 := al_mov (E := E) s1 510 svF (by simpa [s1] using hF)
  set s2 := s1.set 510 (s1.reg svF)
  have d3 := al_mov (E := E) s2 511 svQ (by simpa [s2, s1] using hQ)
  set s3 := s2.set 511 (s2.reg svQ)
  have d4 := al_mov (E := E) s3 513 svL (by simpa [s3, s2, s1] using hL)
  set s4 := s3.set 513 (s3.reg svL)
  have d5 := al_mov (E := E) s4 904 svB (by simpa [s4, s3, s2, s1] using hB)
  set s5 := s4.set 904 (s4.reg svB)
  have d6 := al_set0 (E := E) s5 902
  set s6 := s5.set 902 0
  have d7 := al_mov (E := E) s6 vaRo tgTm (by simpa [s6, s5, s4, s3, s2, s1] using hT)
  refine ⟨s6.set vaRo (s6.reg tgTm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tgRst, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4, den_seq_ok d5, den_seq_ok d6, d7]
    rfl
  all_goals first
    | (intro y a1 a2 a3 a4 a5 a6 a7; simp [s6, s5, s4, s3, s2, s1, a1, a2, a3, a4, a5, a6, a7])
    | simp [s6, s5, s4, s3, s2, s1]

set_option maxHeartbeats 4000000 in
include hρ in
/-- **The per-target routine on the machine.** -/
theorem tgtC_run {P : ℕ} [NeZero P] {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (c : Fin n → ℤ)
    (N MM K Kb Lc CL CD HB m h cap W L' k' Ka Lc2 R Ntr Fmax : ℕ)
    (oc : Cm) (aFnd : ℕ) (outA : ℕ → Draw n → TOut n) (Cout : ℕ) (t : ℤ) (ρ : ZMod P) (hρt : ρ = (t : ZMod P))
    (σ : St) (H : TgtPre E P e F L c N MM K Kb Lc CL CD HB m h cap W L' k' Ka Lc2 R Ntr Fmax σ)
    (hO : ∀ r < n, OSpec E n m h L' k' oc aFnd (outA r) Cout cap Fmax (oKeep E m h cap W c P t (t % P + r * P)))
    (hwO : ∀ y ∈ wr oc, tgOR y) (hsO : ∀ a ∈ sa oc, tgOR a) (hFE : aFnd ≠ 1440) (hF1 : aFnd ≠ 1701)
    (h_Tm : σ.reg tgTm = (t % P).toNat) (h_t : σ.reg tgt = zenc E.w t) :
    ∃ τ cst, den E (tgtC oc aFnd) σ = (.ok τ, cst) ∧
      cst ≤ tgTB q d n L N K Kb Lc CL HB m h Ka Lc2 R Ntr Cout Fmax ∧
      τ.pos = (runP (targetRun (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c))
        (fun r => stage (w := E.w) n m h L' k' Ka Ntr (outA r)) (fun φ => φ ∘ e) (decR P)) ρw σ.pos).2 ∧
      τ.reg tgO = (if (runP (targetRun (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c))
        (fun r => stage (w := E.w) n m h L' k' Ka Ntr (outA r)) (fun φ => φ ∘ e) (decR P)) ρw σ.pos).1
          then 1 else 0) ∧
      TgtPre E P e F L c N MM K Kb Lc CL CD HB m h cap W L' k' Ka Lc2 R Ntr Fmax τ ∧
      (∀ y, (y = tgNn ∨ 1709 ≤ y) → τ.reg y = σ.reg y) ∧ (∀ a, 1706 ≤ a → τ.arr a = σ.arr a) := by
  obtain ⟨ρ0, σ0, I0, hr0, ha0⟩ := H.ck
  have G := H.G
  have G2 := H.G2
  have hw := G.w34
  have hFix := I0.fix
  have hFw : F < 2 ^ E.w := lt_trans (show F < E.w by have := hFix.hw; omega) Nat.lt_two_pow_self
  have hQw : 2 ^ F < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by have := hFix.hw; omega)
  have hLw : L < 2 ^ E.w := lt_of_le_of_lt hFix.hLF hFw
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hn2 : n < 2 ^ E.w := lt_trans H.n_nw Nat.lt_two_pow_self
  have htmP : (t % P).toNat < P := by
    have h1 : t % (P : ℤ) < P := Int.emod_lt_of_pos _ (by exact_mod_cast hP0)
    have h2 : 0 ≤ t % (P : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hP0.ne')
    omega
  have hρv : ρ.val = (t % P).toNat := by
    have h1 := ZMod.val_intCast (n := P) t
    rw [← hρt] at h1
    generalize t % (P : ℤ) = u at h1 ⊢; omega
  -- restore
  obtain ⟨σ1, d1, s_Fl, s_510, s_511, s_513, s_904, s_902, s_Ro, fr1, ar1, po1⟩ := tgRst_den (E := E) σ
    (by rw [H.v_F]; exact hFw) (by rw [H.v_Q]; exact hQw) (by rw [H.v_L]; exact hLw)
    (by rw [H.v_B]; exact G.Lcw) (by rw [h_Tm]; exact lt_trans htmP G2.Pw)
  have I1 : ChkI E e F L (bCo e c) ρ tgA N MM K Kb Lc CL CD σ1 := by
    refine I0.tg ρ (fun y hy => ?_) (fun a ha => by rw [ar1, ha0 a ha]) (by rw [s_Ro, h_Tm, hρv])
      (by rw [s_902]; positivity)
    by_cases e1 : y = 510
    · subst e1; rw [s_510, H.v_F, hFix.rF]
    by_cases e2 : y = 511
    · subst e2; rw [s_511, H.v_Q, hFix.rQ]
    by_cases e3 : y = 513
    · subst e3; rw [s_513, H.v_L, hFix.rL]
    by_cases e4 : y = 904
    · subst e4; rw [s_904, H.v_B, I0.xlc]
    have hy' := hy; unfold tgCkR at hy'
    rw [fr1 y (by omega) e1 e2 e3 e4 (by omega) (by omega), hr0 y hy e1 e2 e3 e4]
  -- the checksum
  obtain ⟨τ2, c2, d2, hc2, hp2, hf2, hz2, fr2, fa2⟩ :=
    chkM_run E ρw hρ e F L ρ c tgA N MM K Kb Lc CL CD HB σ1 G G2 tgA_low tgA_dis I1
  rw [po1] at hp2 hf2 hz2
  have hFl2 : τ2.reg cFl < 2 ^ E.w :=
    tg_den_lt E H.n_ρw cFl (chkM tgA) σ1 τ2 (by rw [d2]) (by rw [s_Fl]; positivity)
  have d3 := al_set0 (E := E) τ2 tgL
  set σ3 := τ2.set tgL 0 with hσ3
  have fr2' : ∀ y, 1300 ≤ y → τ2.reg y = σ.reg y := fun y h1 => by
    rw [fr2 y (fun hm => by have := tg_chkM_wr y hm; omega),
      fr1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have frA : ∀ y, 1300 ≤ y → y ≠ tgL → σ3.reg y = σ.reg y := fun y h1 h2 => by
    simp only [σ3, St.set_reg]
    rw [if_neg h2, fr2 y (fun hm => by have := tg_chkM_wr y hm; omega),
      fr1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have faA : ∀ a, a ≠ 1 → a ≠ 3 → (a < 20 ∨ 32 ≤ a) → σ3.arr a = σ.arr a := fun a h1 h2 h3 => by
    simp only [σ3, St.set_arr]
    rw [fa2 a (fun hm => by have := tg_chkM_sa a hm; omega), ar1]
  have hK3 : ∃ t0 T0 : ℤ, oKeep E m h cap W c P t0 T0 σ3 := by
    obtain ⟨t0, T0, K0⟩ := H.kp
    exact ⟨t0, T0, K0.tg t0 T0 (fun y hy => frA y (by omega) (by omega)) (fun a ha => faA a (by omega) (by omega)
      (by omega)) (by rw [frA _ (by omega) (by omega)]; exact K0.2.2.2.1)
      (by rw [frA _ (by omega) (by omega)]; exact K0.2.2.2.2.1)⟩
  -- the carry stages
  obtain ⟨τ4, c4, Lacc, d4, hc4, hp4, hfd4, hy4, hL4, hLl4, hLk4, hLb4, hK4, hin4, hfr4, har4⟩ :=
    tg_loop_den ρw hρ oc aFnd outA Cout cap Fmax m h W L' k' Ka Lc2 R Ntr c P t σ3 hO hwO hsO hFE hF1 hK3
      (by rw [frA _ (by omega) (by omega), H.p_N]) (by rw [frA _ (by omega) (by omega), H.p_K])
      (by rw [frA _ (by omega) (by omega), H.p_m]) (by rw [frA _ (by omega) (by omega), H.p_H])
      (by rw [frA _ (by omega) (by omega), H.p_Lc]) (by rw [frA _ (by omega) (by omega), H.p_qA])
      (by rw [frA _ (by omega) (by omega), H.p_qB]) (by rw [frA _ (by omega) (by omega), H.p_qR])
      (by rw [frA _ (by omega) (by omega), H.v_N]) (by rw [frA _ (by omega) (by omega), H.v_P])
      (by rw [frA _ (by omega) (by omega), H.v_Mk]) (by rw [frA _ (by omega) (by omega), H.v_Nn])
      (by rw [frA _ (by omega) (by omega), h_Tm]) (by rw [frA _ (by omega) (by omega), h_t]) (by simp [σ3])
      (by omega) H.n_nw H.n_mn H.n_Kw G.AN H.n_ρw H.n_hw H.n_Lcw H.n_bh H.n_bhw H.n_L1 H.n_Lk H.n_Lkw H.n_Bw
      H.n_Rw H.n_RB H.n_Nw H.n_capF hP0 H.n_nP H.n_nF H.n_AM
  have hp3 : σ3.pos = τ2.pos := by simp [σ3]
  rw [hp3, hp2] at hp4 hfd4 hy4
  -- the verdict
  set chk := chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c) with hchk
  set st : ℕ → Prog (BitVec E.w) (TOut n) := fun r => stage (w := E.w) n m h L' k' Ka Ntr (outA r) with hst
  have h4 : ∀ y, tgFr y → y ≠ tgR → y ≠ tgL → τ4.reg y = τ2.reg y := fun y a b c' => by
    rw [hfr4 y a b]; simp only [σ3, St.set_reg]; rw [if_neg c']
  have hFl4 : τ4.reg cFl = τ2.reg cFl := h4 _ (by simp [tgFr]) (by decide) (by decide)
  have hLM : Lacc.length ≤ n * Fmax := hLk4
  have hfin : ∃ τ5 c5, den E tgFin τ4 = (.ok τ5, c5) ∧ c5 ≤ tgVB n (n * Fmax) + 40 ∧
      τ5.reg tgO = (if (runP chk ρw σ.pos).1.elim false (fun r => tVerdict (decR P)
        (runP (seqL (List.range n) st) ρw (runP chk ρw σ.pos).2).1 (r.1 ∘ e) r.2) then 1 else 0) ∧
      (∀ y, (y < 500 ∨ (615 < y ∧ y < 1500) ∨ (1599 < y ∧ y ≠ tgY ∧ y ≠ tgO) ∨ y = 512 ∨ y = 514) →
        τ5.reg y = τ4.reg y) ∧
      (∀ b, b ≠ 1701 → b ≠ 1702 → b ≠ 1704 → b ≠ 1705 → τ5.arr b = τ4.arr b) ∧ τ5.pos = τ4.pos := by
    rcases hR : (runP chk ρw σ.pos).1 with _ | ⟨φ, z⟩
    · have hne : τ4.reg cFl ≠ 1 := by rw [hFl4]; intro h1; have := hf2.mp h1; rw [hR] at this; simp at this
      obtain ⟨c5, d5, hc5⟩ := tgFin_fail (E := E) τ4 hne (by rw [hFl4]; exact hFl2) (by omega)
      refine ⟨_, c5, d5, by omega, by simp, fun y hy => ?_, fun b _ _ _ _ => rfl, rfl⟩
      simp only [St.set_reg]; rw [if_neg (by omega)]
    · have he1 : τ4.reg cFl = 1 := by rw [hFl4]; exact hf2.mpr (by rw [hR]; rfl)
      obtain ⟨hφ2, Z, hzZ, hA1, hA2⟩ := hz2 φ z hR
      have hφ4 : ∀ i (hi : i < n), τ4.arr 1 i = ((φ ∘ e) ⟨i, hi⟩).val := fun i hi => by
        rw [har4 1 (by simp [tgOR]) (by decide)]
        simp only [σ3, St.set_arr]
        have := hφ2 (e ⟨i, hi⟩); simp only [Equiv.symm_apply_apply] at this; exact this
      have hreg : ∀ y, tgCkR y → y ≠ 510 → y ≠ 511 → y ≠ 513 → y ≠ 904 → τ4.reg y = σ0.reg y := by
        intro y hy a1 a2 a3 a4
        have hy' := hy; unfold tgCkR at hy'
        rw [h4 y (by unfold tgFr; omega) (by omega) (by omega), fr2 y (fun hm => tg_chkM_ck y hm hy),
          fr1 y (by omega) a1 a2 a3 a4 (by omega) (by omega), hr0 y hy a1 a2 a3 a4]
      have hdF := dF_mono hLM
      have hZ := H.v_Z ρ ρw σ.pos φ z hR Z hzZ
      have hZ' : (|Z.1| + |Z.2| + ((Lacc.length : ℕ) : ℤ) + 1) * 2 ^ (n + dcF Lacc.length + 2) < 2 ^ (E.w - 2) := by
        have e1 : ((Lacc.length : ℕ) : ℤ) ≤ ((n * Fmax : ℕ) : ℤ) := by exact_mod_cast hLM
        have e2 : (2 : ℤ) ^ (n + dcF Lacc.length + 2) ≤ 2 ^ (n + dcF (n * Fmax) + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have e3 : (0 : ℤ) ≤ 2 ^ (n + dcF Lacc.length + 2) := by positivity
        have e4 : (0 : ℤ) ≤ |Z.1| + |Z.2| + ((n * Fmax : ℕ) : ℤ) + 1 := by
          have := abs_nonneg Z.1; have := abs_nonneg Z.2; have : (0 : ℤ) ≤ ((n * Fmax : ℕ) : ℤ) := Int.natCast_nonneg _
          linarith
        have e5 : |Z.1| + |Z.2| + ((Lacc.length : ℕ) : ℤ) + 1 ≤ |Z.1| + |Z.2| + ((n * Fmax : ℕ) : ℤ) + 1 := by linarith
        exact lt_of_le_of_lt (Int.mul_le_mul e5 e2 e3 e4) hZ
      obtain ⟨τ5, c5, d5, hc5, hO5, hf5, ha5, hp5⟩ := tgFin_ok (E := E) τ4 n P F (φ ∘ e) Z Lacc
        (runP (seqL (List.range n) st) ρw (runP chk ρw σ.pos).2).1 he1 hy4 hfd4.symm hL4 hLl4 hLb4
        (by rw [h4 _ (by simp [tgFr]) (by decide) (by decide), fr2' _ (by omega), H.v_n])
        (by rw [h4 _ (by simp [tgFr]) (by decide) (by decide), fr2' _ (by omega), H.v_F])
        (by rw [h4 _ (by simp [tgFr]) (by decide) (by decide)]; exact hA1)
        (by rw [h4 _ (by simp [tgFr]) (by decide) (by decide)]; exact hA2)
        (by rw [hreg _ (by simp [tgCkR]) (by decide) (by decide) (by decide) (by decide)]; exact I0.xp)
        (by rw [hreg _ (by simp [tgCkR]) (by decide) (by decide) (by decide) (by decide)]; exact hFix.rH)
        hφ4 (lt_of_le_of_lt hLM H.n_nF) hn2 hFw G.A0 (by have := H.v_w; omega)
        (le_trans (Nat.mul_le_mul_left _ (by omega)) H.v_Aw)
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) H.v_Pw)
        hZ'
      refine ⟨τ5, c5, d5, le_trans hc5 (by have := tgVB_mono n hLM; omega), ?_, hf5, ha5, hp5⟩
      rw [hO5, hzZ]; simp only [Option.elim]; exact if_congr Iff.rfl rfl rfl
  obtain ⟨τ5, c5, d5, hc5, hO5, hf5, ha5, hp5⟩ := hfin
  -- the whole
  have hden : den E (tgtC oc aFnd) σ = (.ok τ5, 14 + (c2 + (2 + (c4 + c5)))) := by
    rw [tgtC, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4, d5]
  have hrun := tg_runP_target (n := n) chk st (fun φ => φ ∘ e) (decR P) ρw σ.pos
  -- frames
  have fA : ∀ y, (y = tgNn ∨ 1709 ≤ y) → τ5.reg y = σ.reg y := fun y hy => by
    rw [hf5 y (by omega), hfr4 y (by unfold tgFr; omega) (by omega), frA y (by omega) (by omega)]
  have fT : ∀ y ∈ trIn, τ5.reg y = σ.reg y := fun y hy => by
    have hy' := hy; simp only [trIn, List.mem_cons, List.not_mem_nil, or_false] at hy'
    rw [hf5 y (by omega), hin4 y hy, frA y (by omega) (by omega)]
  have fC : ∀ y, tgCkR y → y ≠ 510 → y ≠ 511 → y ≠ 513 → y ≠ 904 → τ5.reg y = σ.reg y := by
    intro y hy a1 a2 a3 a4
    have hy' := hy; unfold tgCkR at hy'
    rw [hf5 y (by omega), h4 y (by unfold tgFr; omega) (by omega) (by omega), fr2 y (fun hm => tg_chkM_ck y hm hy),
      fr1 y (by omega) a1 a2 a3 a4 (by omega) (by omega)]
  have fAr : ∀ a, (tgCkA a ∨ 1706 ≤ a) → τ5.arr a = σ.arr a := by
    intro a ha; have ha' := ha; unfold tgCkA at ha'
    rw [ha5 a (by omega) (by omega) (by omega) (by omega), har4 a (by unfold tgOR; omega) (by omega),
      faA a (by omega) (by omega) (by omega)]
  have hK5 : ∃ t0 T0 : ℤ, oKeep E m h cap W c P t0 T0 τ5 := by
    obtain ⟨t0, T0, K0⟩ := hK4
    exact ⟨t0, T0, K0.tg t0 T0 (fun y hy => hf5 y (by omega)) (fun a ha => ha5 a (by omega) (by omega) (by omega)
      (by omega)) (by rw [hf5 _ (by omega)]; exact K0.2.2.2.1) (by rw [hf5 _ (by omega)]; exact K0.2.2.2.2.1)⟩
  refine ⟨τ5, _, hden, ?_, ?_, ?_, ?_, fA, fun a ha => fAr a (.inr ha)⟩
  · unfold tgTB; omega
  · rw [hrun, hp5, hp4]
  · rw [hrun, hO5]
  · exact
    { G := G, G2 := G2
      ck := ⟨ρ0, σ0, I0, fun y hy a1 a2 a3 a4 => by rw [fC y hy a1 a2 a3 a4, hr0 y hy a1 a2 a3 a4],
        fun a ha => by rw [fAr a (.inl ha), ha0 a ha]⟩
      kp := hK5
      p_N := by rw [fT _ (by simp [trIn])]; exact H.p_N
      p_K := by rw [fT _ (by simp [trIn])]; exact H.p_K
      p_m := by rw [fT _ (by simp [trIn])]; exact H.p_m
      p_H := by rw [fT _ (by simp [trIn])]; exact H.p_H
      p_Lc := by rw [fT _ (by simp [trIn])]; exact H.p_Lc
      p_qA := by rw [fT _ (by simp [trIn])]; exact H.p_qA
      p_qB := by rw [fT _ (by simp [trIn])]; exact H.p_qB
      p_qR := by rw [fT _ (by simp [trIn])]; exact H.p_qR
      v_F := by rw [fA _ (by omega)]; exact H.v_F
      v_Q := by rw [fA _ (by omega)]; exact H.v_Q
      v_L := by rw [fA _ (by omega)]; exact H.v_L
      v_B := by rw [fA _ (by omega)]; exact H.v_B
      v_N := by rw [fA _ (by omega)]; exact H.v_N
      v_P := by rw [fA _ (by omega)]; exact H.v_P
      v_n := by rw [fA _ (by omega)]; exact H.v_n
      v_Mk := by rw [fA _ (by omega)]; exact H.v_Mk
      v_Nn := by rw [fA _ (by omega)]; exact H.v_Nn
      n_nw := H.n_nw, n_mn := H.n_mn, n_Kw := H.n_Kw, n_ρw := H.n_ρw, n_hw := H.n_hw, n_Lcw := H.n_Lcw
      n_bh := H.n_bh, n_bhw := H.n_bhw, n_L1 := H.n_L1, n_Lk := H.n_Lk, n_Lkw := H.n_Lkw, n_Bw := H.n_Bw
      n_Rw := H.n_Rw, n_RB := H.n_RB, n_Nw := H.n_Nw, n_capF := H.n_capF, n_nP := H.n_nP, n_nF := H.n_nF
      n_AM := H.n_AM, v_w := H.v_w, v_Aw := H.v_Aw, v_Pw := H.v_Pw, v_Z := H.v_Z }

end

end SS.Fast.Impl.HL
