import Submission.Fast.HL.SuLoop

/-!
# The setup routine meets `hSu` of `main_code`

`SuIn`: what the state handed to `main_code` must already hold (tables, constants, saved copies): the parts of
`TgtPre` that depend neither on the prime nor on the tie vector.  `SuNP`: the numeric parts of `TgtPre`, for one
prime and one weight vector.  `su_hSu`: from the state after the prime draw, `suCode` establishes `suPre`.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-- What `main_code`'s initial state must hold for the setup. -/
structure SuIn (E : Env) {n q d s : ℕ} (e : Fin n ≃ Co q d s) (k : SuK) (Nv cs : ℕ) (σ : St) : Prop where
  tF : ArrL tgA.aF SS.Fast.Score.kFn σ
  tG : ArrL tgA.aG SS.Fast.Score.kGn σ
  tD : ArrL tgA.aD SS.Fast.Score.Dtnn σ
  tA : ArrL tgA.aA SS.Fast.Score.Atnn σ
  tE : ArrL tgA.aE SS.Fast.Score.Etnn σ
  tab : TabP E tgA.aRe tgA.aIm k.F k.L σ
  fix : FixH E σ k.F k.L
  xq : σ.reg rQ = q
  xd : σ.reg rD = d
  xnn : σ.reg rNn = nn (q := q) (d := d) s
  xcl : σ.reg kCL = k.CL
  xvn : σ.reg vaN = n
  xmr : σ.reg mgR = Rmax d ^ q
  xmk : σ.reg mgK = k.Kb
  xn : σ.reg cN = k.N
  xk : σ.reg cKK = k.K
  xlc : σ.reg dLc = k.Lc
  xmm : σ.reg cMM = k.MM
  xcd : σ.reg cCD = k.CD
  nc : σ.reg cNC = n
  nl : σ.reg cNL = nLI q d
  np : σ.reg cNP = nPat q d
  br : σ.reg dB = Rmax d * (q * d)
  kr : σ.reg dK = k.K
  o_cap : σ.reg zqCap = k.cap
  o_H : σ.reg zqH = k.h
  o_T : σ.reg zqT < 2 ^ E.w
  o_t : σ.reg zqt < 2 ^ E.w
  o_N : σ.reg afN = n
  o_bal : ∀ i ≤ k.h, σ.arr zaBal i = bal n k.m k.h i
  p_N : σ.reg apN = n
  p_K : σ.reg apK = k.Ka
  p_m : σ.reg apm = k.m
  p_H : σ.reg atH1 = k.h + 1
  p_Lc : σ.reg atLc = k.Lc2
  sA : σ.reg suA = 2 ^ k.L'
  sB : σ.reg suB = 2 ^ (k.L' + k.k')
  sR : σ.reg suR = k.R
  sW1 : σ.reg suW1 = k.W1
  sW2 : σ.reg suW2 = k.W2
  sCw : σ.reg suCw = n * Nv + 1
  sCs : σ.reg suCs = cs
  v_F : σ.reg svF = k.F
  v_Q : σ.reg svQ = 2 ^ k.F
  v_L : σ.reg svL = k.L
  v_B : σ.reg svB = k.Lc
  v_N : σ.reg svN = k.Ntr
  v_n : σ.reg svn = n
  v_Mk : σ.reg svMk = 2 ^ n - 1
  v_Nn : σ.reg tgNn = n

/-- The numeric parts of `TgtPre` for the prime `P` and the weights `c`. -/
structure SuNP (E : Env) (P : ℕ) [NeZero P] {n q d s : ℕ} (e : Fin n ≃ Co q d s) (k : SuK) (c : Fin n → ℤ) :
    Prop where
  G : GH E P q d s n e k.F k.L k.N k.MM k.K k.Kb k.Lc k.CL k.CD k.HB
  G2 : GH2 E P q d s n k.Lc
  n_nw : n < E.w
  n_mn : k.m ≤ n
  n_Kw : k.Ka < 2 ^ E.w
  n_ρw : ∀ p, E.ρ p < 2 ^ E.w
  n_hw : k.h + 1 < 2 ^ E.w
  n_Lcw : k.Lc2 < 2 ^ E.w
  n_bh : bitsFor (k.h + 1) ≤ k.Lc2 + 1
  n_bhw : bitsFor (k.h + 1) < E.w
  n_L1 : 1 ≤ k.L'
  n_Lk : k.L' + k.k' ≤ k.Lc2 + 1
  n_Lkw : k.L' + k.k' < E.w
  n_Bw : 2 ^ (k.L' + k.k') + 2 < 2 ^ E.w
  n_Rw : (k.R + 2) * (k.R + 2) < 2 ^ E.w
  n_RB : 2 ^ (k.L' + k.k') < (k.R + 2) * (k.R + 2)
  n_Nw : k.Ntr < 2 ^ E.w
  n_capF : k.Ntr * k.cap ≤ k.Fmax
  n_nP : n * P < 2 ^ E.w
  n_nF : n * k.Fmax < 2 ^ E.w
  n_AM : E.A * (n * k.Fmax + 1) ≤ 2 ^ (E.w - 1)
  v_w : 2 * dcF (n * k.Fmax) + 6 ≤ E.w
  v_Aw : E.A * (4 * (n * k.Fmax) + n + dcF (n * k.Fmax) + 4) ≤ 2 ^ (E.w - 1)
  v_Pw : P * 2 ^ (k.F + dcF (n * k.Fmax)) < 2 ^ (E.w - 2)
  v_Z : ∀ (ρ' : ZMod P) (ρw' : ℕ → BitVec E.w) (p : ℕ) (φ : Co q d s → ZMod P) (z : ℂ),
    (runP (chkRun (w := E.w) e c k.K k.N k.MM k.CL k.CD (outF e k.F k.L k.N k.MM ρ' c)) ρw' p).1 = some (φ, z) →
    ∀ Z : ℤ × ℤ, z = scl n P * toC k.F Z →
      (|Z.1| + |Z.2| + ((n * k.Fmax : ℕ) : ℤ) + 1) * 2 ^ (n + dcF (n * k.Fmax) + 2) < 2 ^ (E.w - 2)
  sWw : P * k.W1 + k.W2 < 2 ^ E.w

/-- Registers that keep their value from `main_code`'s initial state to the end of the setup. -/
def suSt (y : ℕ) : Prop := y ∉ tpW ∧ y ∉ tmW ∧ y ∉ [aqA, aqB, aqR, svP, 514, dP, zqW, suI, suX, suU, suV, suM]

instance : DecidablePred suSt := fun y => by unfold suSt; infer_instance

/-- The registers read from `main_code`'s initial state. -/
def suSL : List ℕ := [rQ, rD, rNn, kCL, vaN, mgR, mgK, cN, cKK, dLc, cMM, cCD, cNC, cNL, cNP, dB, dK, fF, fQ, fH, fL,
    zqCap, zqH, zqT, zqt, afN, apN, apK, apm, atH1, atLc, suA, suB, suR, suW1, suW2, suCw, suCs, svF, svQ, svL, svB,
    svN, svn, svMk, tgNn]

set_option maxRecDepth 100000 in
theorem suSt_all : (suSL.all fun y => decide (suSt y ∧ y ≠ dF ∧ y ≠ vaRo)) = true := by
  decide +kernel

theorem suSt_mem {y : ℕ} (h : y ∈ suSL) : suSt y ∧ y ≠ dF ∧ y ≠ vaRo := by
  have := List.all_eq_true.mp suSt_all y h; simpa using this

theorem su_cv (n Nv x u : ℕ) : Cw n Nv * (x : ℤ) + ((u : ℕ) : ℤ) = (((n * Nv + 1) * x + u : ℕ) : ℤ) := by
  unfold Cw; push_cast; ring

section
variable {E : Env}

/-- **The setup** meets the hypothesis `hSu` of `main_code` (with `Pre := suPre`). -/
theorem su_hSu {n q d s : ℕ} (e : Fin n ≃ Co q d s) (k : SuK) (Nv : ℕ) (a : Fin n → ℤ) (aN : ℕ → ℕ) (cs : ℕ)
    (aIn ag a0S a0T a1S a1T au L0 k0 : ℕ) (σ : St)
    (hIn : SuIn E e k Nv cs σ) (hin : ∀ j < n, σ.arr aIn j = aN j) (ha : ∀ i : Fin n, a i = (aN i : ℤ))
    (hNP : ∀ u P (hP : NeZero P), P ∈ primeSet L0 k0 → @SuNP E P hP n q d s e k (cOf Nv a u))
    (hAin : aIn ∉ [ag, a0S, a0T, a1S, a1T, au]) (hdA : ∀ b ∈ [ag, a0S, a0T, a1S, a1T, au], ¬ suPA b)
    (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (hcv : ∀ i < n, (n * Nv + 1) * aN i + Nv < 2 ^ E.w)
    (hW1 : k.W1 < 2 ^ E.w) (hW2 : k.W2 < 2 ^ E.w) (hNw : n * Nv + 1 < 2 ^ E.w) :
    ∀ u P τ, P ∈ primeSet L0 k0 → (∀ i : Fin n, τ.arr au i = (u i).val) → τ.reg tpP = P →
      (∀ y, y ∉ tpW → y ∉ tmW → τ.reg y = σ.reg y) → (∀ b, b ∉ [ag, a0S, a0T, a1S, a1T, au] → τ.arr b = σ.arr b) →
      ∃ τ' c, den E (suCode aIn au) τ = (.ok τ', c) ∧ c ≤ 38 * n + 21 ∧ τ'.pos = τ.pos ∧
        suPre E e k Nv a cs u P τ' := by
  intro u P τ hPS hu hP hr har
  have hP0 : P ≠ 0 := (mem_primeSet hPS).1.ne_zero
  have hNZ : NeZero P := ⟨hP0⟩
  have N := hNP u P hNZ hPS
  have hPw : P < 2 ^ E.w := N.G2.Pw
  have hnw : n < 2 ^ E.w := lt_trans N.n_nw Nat.lt_two_pow_self
  have hS : ∀ y ∈ suSL, τ.reg y = σ.reg y := fun y hy => hr y (suSt_mem hy).1.1 (suSt_mem hy).1.2.1
  have hLw : 2 ^ k.L' < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right k.L' k.k'))
    (by have := N.n_Bw; omega)
  have hRw : k.R < 2 ^ E.w := by have := N.n_Rw; nlinarith
  have d1 := suPfx_den (E := E) τ (2 ^ k.L') (2 ^ (k.L' + k.k')) k.R P k.W1 k.W2
    (by rw [hS _ (by decide), hIn.sA]) (by rw [hS _ (by decide), hIn.sB]) (by rw [hS _ (by decide), hIn.sR]) hP
    (by rw [hS _ (by decide), hIn.sW1]) (by rw [hS _ (by decide), hIn.sW2]) hLw (by have := N.n_Bw; omega) hRw hPw
    hW1 hW2 N.sWw
  set τ1 := (((((((τ.set aqA (2 ^ k.L')).set aqB (2 ^ (k.L' + k.k'))).set aqR k.R).set svP P).set 514 P).set dP
    P).set zqW (P * k.W1 + k.W2)) with hτ1
  have r1 : ∀ y ∈ suSL, τ1.reg y = σ.reg y := by
    intro y hy
    have h3 := (suSt_mem hy).1.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h3
    simp only [hτ1, St.set_reg, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1,
      h3.2.2.2.2.2.2.1, if_false]
    exact hS y hy
  have a1 : τ1.arr = τ.arr := by simp [hτ1]
  have hx : ∀ i < n, τ1.arr aIn i = aN i := fun i hi => by rw [a1, har _ hAin, hin i hi]
  have hy : ∀ i (hi : i < n), τ1.arr au i = (u ⟨i, hi⟩).val := fun i hi => by rw [a1]; exact hu ⟨i, hi⟩
  have hub : ∀ i (hi : i < n), (u ⟨i, hi⟩).val ≤ Nv := fun i hi => Nat.lt_succ_iff.mp (u ⟨i, hi⟩).isLt
  obtain ⟨τL, cL, dL, hcL, IL⟩ := suLoop_den (E := E) aIn au τ1 n (n * Nv + 1) P
    (by rw [r1 _ (by decide), hIn.v_n]) hnw hA (by rw [r1 _ (by decide), hIn.sCw])
    hNw (by simp [hτ1, hP]) hPw
    (fun i hi => by
      rw [hx i hi]; have := hcv i hi; have := Nat.le_mul_of_pos_left (aN i) (by omega : 0 < n * Nv + 1); omega)
    (fun i hi => by rw [hy i hi]; have := hcv i hi; have := hub i hi; omega)
    (fun i hi => by rw [hx i hi, hy i hi]; have := hcv i hi; have := hub i hi; omega)
  obtain ⟨pL, rL, aL, vL⟩ := IL
  set τ' := τL.set suI n with hτ'
  -- registers
  have r' : ∀ y ∈ suSL, τ'.reg y = σ.reg y := by
    intro y hy
    have h3 := (suSt_mem hy).1.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h3
    rw [hτ', St.set_reg, if_neg h3.2.2.2.2.2.2.2.1, rL y h3.2.2.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2.2.2.1
      h3.2.2.2.2.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2.2.2.2.2 h3.2.2.2.2.2.2.2.1]
    exact r1 y hy
  have v' : ∀ y v, τ1.reg y = v → y ≠ suI → y ≠ suX → y ≠ suU → y ≠ suV → y ≠ suM → τ'.reg y = v :=
    fun y v h a1 a2 a3 a4 a5 => by rw [hτ', St.set_reg, if_neg a1, rL y a2 a3 a4 a5 a1, h]
  have vA := v' aqA (2 ^ k.L') (by simp [hτ1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  have vB := v' aqB (2 ^ (k.L' + k.k')) (by simp [hτ1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  have vR := v' aqR k.R (by simp [hτ1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  have vP := v' svP P (by simp [hτ1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  have v514 := v' 514 P (by simp [hτ1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  have vdP := v' dP P (by simp [hτ1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  have vW := v' zqW (P * k.W1 + k.W2) (by simp [hτ1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- arrays
  have aS : ∀ b, suPA b → ¬ suWA b → τ'.arr b = σ.arr b := fun b h1 h2 => by
    funext i
    rw [hτ', St.set_arr, aL b i (Or.inl h2), a1, har b (fun hm => hdA b hm h1)]
  have cvN : ∀ i (hi : i < n), cOf Nv a u ⟨i, hi⟩ = (((n * Nv + 1) * aN i + (u ⟨i, hi⟩).val : ℕ) : ℤ) := by
    intro i hi; rw [cOf, ha, su_cv]
  have cvw : ∀ i (hi : i < n), (n * Nv + 1) * aN i + (u ⟨i, hi⟩).val < 2 ^ E.w := fun i hi => by
    have := hcv i hi; have := hub i hi; omega
  have wc : ∀ i (hi : i < n), τ'.arr zaWc i = (n * Nv + 1) * aN i + (u ⟨i, hi⟩).val := fun i hi => by
    rw [hτ', St.set_arr, (vL i hi).1, hx i hi, hy i hi]
  have w2 : ∀ i (hi : i < n), τ'.arr 2 i = ((n * Nv + 1) * aN i + (u ⟨i, hi⟩).val) % P := fun i hi => by
    rw [hτ', St.set_arr, (vL i hi).2.1, hx i hi, hy i hi]
  have wb : ∀ i (hi : i < n), τ'.arr zaWb i = ((n * Nv + 1) * aN i + (u ⟨i, hi⟩).val) % P := fun i hi => by
    rw [hτ', St.set_arr, (vL i hi).2.2, hx i hi, hy i hi]
  -- the checker's state
  set σ0 := (τ'.set vaRo 0).set dF 0 with hσ0
  have r0 : ∀ y ∈ suSL, σ0.reg y = σ.reg y := fun y hy => by
    rw [hσ0, St.set_reg, if_neg (suSt_mem hy).2.1, St.set_reg, if_neg (suSt_mem hy).2.2]; exact r' y hy
  have a0 : σ0.arr = τ'.arr := rfl
  have nv : ∀ y, y ≠ dF → y ≠ vaRo → σ0.reg y = τ'.reg y := fun y h1 h2 => by
    rw [hσ0, St.set_reg, if_neg h1, St.set_reg, if_neg h2]
  have CK : ChkI E e k.F k.L (bCo e (cOf Nv a u)) (0 : ZMod P) tgA k.N k.MM k.K k.Kb k.Lc k.CL k.CD σ0 :=
    { bb := fun x => by
        show σ0.arr 2 _ = _
        rw [a0]
        have hi := (e.symm x).isLt
        rw [w2 _ hi, bCo]
        simp only [Fin.eta]
        rw [cvN _ hi, Int.cast_natCast, ZMod.val_natCast]
      tF := fun i hi => by show σ0.arr 4 i = _; rw [a0, aS 4 (by decide) (by decide)]; exact hIn.tF i hi
      tG := fun i hi => by show σ0.arr 5 i = _; rw [a0, aS 5 (by decide) (by decide)]; exact hIn.tG i hi
      tD := fun i hi => by show σ0.arr 6 i = _; rw [a0, aS 6 (by decide) (by decide)]; exact hIn.tD i hi
      tA := fun i hi => by show σ0.arr 7 i = _; rw [a0, aS 7 (by decide) (by decide)]; exact hIn.tA i hi
      tE := fun i hi => by show σ0.arr 8 i = _; rw [a0, aS 8 (by decide) (by decide)]; exact hIn.tE i hi
      tab := fun m hm => by
        show σ0.arr 9 m = _ ∧ σ0.arr 10 m = _
        rw [a0, aS 9 (by decide) (by decide), aS 10 (by decide) (by decide)]; exact hIn.tab m hm
      fix := ⟨hIn.fix.hF, hIn.fix.hL, hIn.fix.hLF, hIn.fix.hw, by rw [r0 _ (by decide)]; exact hIn.fix.rF,
        by rw [r0 _ (by decide)]; exact hIn.fix.rQ, by rw [r0 _ (by decide)]; exact hIn.fix.rH,
        by rw [r0 _ (by decide)]; exact hIn.fix.rL⟩
      xq := by rw [r0 _ (by decide)]; exact hIn.xq
      xd := by rw [r0 _ (by decide)]; exact hIn.xd
      xnn := by rw [r0 _ (by decide)]; exact hIn.xnn
      xp := by rw [nv _ (by decide) (by decide), v514]
      xcl := by rw [r0 _ (by decide)]; exact hIn.xcl
      xvn := by rw [r0 _ (by decide)]; exact hIn.xvn
      xvr := by rw [hσ0, St.set_reg, if_neg (by decide), St.set_reg, if_pos rfl, ZMod.val_zero]
      xmr := by rw [r0 _ (by decide)]; exact hIn.xmr
      xmk := by rw [r0 _ (by decide)]; exact hIn.xmk
      xn := by rw [r0 _ (by decide)]; exact hIn.xn
      xk := by rw [r0 _ (by decide)]; exact hIn.xk
      xlc := by rw [r0 _ (by decide)]; exact hIn.xlc
      xmm := by rw [r0 _ (by decide)]; exact hIn.xmm
      xcd := by rw [r0 _ (by decide)]; exact hIn.xcd
      nc := by rw [r0 _ (by decide)]; exact hIn.nc
      nl := by rw [r0 _ (by decide)]; exact hIn.nl
      np := by rw [r0 _ (by decide)]; exact hIn.np
      br := by rw [r0 _ (by decide)]; exact hIn.br
      pr := by rw [nv _ (by decide) (by decide), vdP]
      kr := by rw [r0 _ (by decide)]; exact hIn.kr
      df := by rw [hσ0, St.set_reg, if_pos rfl]; positivity }
  have zw : ∀ x : ℕ, x < 2 ^ E.w → zenc E.w (x : ℤ) = x := su_zenc_nat E.w
  have hT' : τ'.reg zqT < 2 ^ E.w := by rw [r' _ (by decide)]; exact hIn.o_T
  have ht' : τ'.reg zqt < 2 ^ E.w := by rw [r' _ (by decide)]; exact hIn.o_t
  have KP : oKeep E k.m k.h k.cap (P * k.W1 + k.W2) (cOf Nv a u) P (τ'.reg zqt : ℤ) (τ'.reg zqT : ℤ) τ' := by
    refine ⟨vW, by rw [r' _ (by decide)]; exact hIn.o_cap, by rw [r' _ (by decide)]; exact hIn.o_H,
      (zw _ hT').symm, (zw _ ht').symm, by rw [r' _ (by decide)]; exact hIn.o_N, ?_, ?_, ?_⟩
    · intro i hi
      rw [wb i hi, extF, dif_pos hi, bred, cvN i hi, ← Int.natCast_mod, zw _ (lt_of_le_of_lt (Nat.mod_le _ _)
        (cvw i hi))]
    · intro i hi
      rw [wc i hi, extF, dif_pos hi, cvN i hi, zw _ (cvw i hi)]
    · intro i hi; rw [aS zaBal (by decide) (by decide)]; exact hIn.o_bal i hi
  refine ⟨τ', 18 + cL, ?_, by omega, ?_, hNZ, ?_, by rw [r' _ (by decide)]; exact hIn.sCs⟩
  · rw [suCode, den_seq_ok d1, dL]
  · rw [hτ', St.set_pos, pL, hτ1]; simp
  exact
    { G := N.G
      G2 := N.G2
      ck := ⟨0, σ0, CK, fun y hy h1 h2 h3 h4 => by
          have e1 : y ≠ dF := by unfold tgCkR at hy; omega
          have e2 : y ≠ vaRo := by unfold tgCkR at hy; omega
          rw [nv y e1 e2], fun _ _ => rfl⟩
      kp := ⟨_, _, KP⟩
      p_N := by rw [r' _ (by decide)]; exact hIn.p_N
      p_K := by rw [r' _ (by decide)]; exact hIn.p_K
      p_m := by rw [r' _ (by decide)]; exact hIn.p_m
      p_H := by rw [r' _ (by decide)]; exact hIn.p_H
      p_Lc := by rw [r' _ (by decide)]; exact hIn.p_Lc
      p_qA := vA
      p_qB := vB
      p_qR := vR
      v_F := by rw [r' _ (by decide)]; exact hIn.v_F
      v_Q := by rw [r' _ (by decide)]; exact hIn.v_Q
      v_L := by rw [r' _ (by decide)]; exact hIn.v_L
      v_B := by rw [r' _ (by decide)]; exact hIn.v_B
      v_N := by rw [r' _ (by decide)]; exact hIn.v_N
      v_P := vP
      v_n := by rw [r' _ (by decide)]; exact hIn.v_n
      v_Mk := by rw [r' _ (by decide)]; exact hIn.v_Mk
      v_Nn := by rw [r' _ (by decide)]; exact hIn.v_Nn
      n_nw := N.n_nw
      n_mn := N.n_mn
      n_Kw := N.n_Kw
      n_ρw := N.n_ρw
      n_hw := N.n_hw
      n_Lcw := N.n_Lcw
      n_bh := N.n_bh
      n_bhw := N.n_bhw
      n_L1 := N.n_L1
      n_Lk := N.n_Lk
      n_Lkw := N.n_Lkw
      n_Bw := N.n_Bw
      n_Rw := N.n_Rw
      n_RB := N.n_RB
      n_Nw := N.n_Nw
      n_capF := N.n_capF
      n_nP := N.n_nP
      n_nF := N.n_nF
      n_AM := N.n_AM
      v_w := N.v_w
      v_Aw := N.v_Aw
      v_Pw := N.v_Pw
      v_Z := N.v_Z }

end

end SS.Fast.Impl.HL
