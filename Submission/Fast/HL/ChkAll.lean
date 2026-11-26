import Submission.Fast.HL.ChkStF

/-!
# The whole checksum stage on the machine

`chkM A`: the checksum program (draw `φ`, draw `ω`, then the pattern loop with the pattern step `patC A`).
`chkM_run`: from a state meeting `ChkI` (the tables, constants and counts in place) under the numeric
hypotheses `GH`, `GH2`, the program reads exactly the words of `chkRun … (outF …)`, raises the flag iff that run
succeeds, and on success holds the drawn `φ` and the signed output sum `A` with `z = scl n P * toC F A`.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-- The checksum program. -/
def chkM (A : GA) : Cm := chkC A.aPhi A.aOm A.aPD A.aPA A.aPE (patC A)

/-- The global arrays read across patterns are apart from the two drawn ones. -/
def GA.Dis (A : GA) : Prop :=
  A.aPhi ≠ A.aOm ∧ A.aB ≠ A.aPhi ∧ A.aB ≠ A.aOm ∧ A.aF ≠ A.aPhi ∧ A.aF ≠ A.aOm ∧ A.aG ≠ A.aPhi ∧
    A.aG ≠ A.aOm ∧ A.aD ≠ A.aPhi ∧ A.aD ≠ A.aOm ∧ A.aA ≠ A.aPhi ∧ A.aA ≠ A.aOm ∧ A.aE ≠ A.aPhi ∧
    A.aE ≠ A.aOm ∧ A.aRe ≠ A.aPhi ∧ A.aRe ≠ A.aOm ∧ A.aIm ≠ A.aPhi ∧ A.aIm ≠ A.aOm

/-- The numeric hypotheses of the two phase draws (beyond `GH`). -/
structure GH2 (E : Env) (P q d s n Lc : ℕ) : Prop where
  bPL : bitsFor P ≤ Lc + 1
  bPw : bitsFor P < E.w
  Pw : P < 2 ^ E.w
  nw : n < 2 ^ E.w
  Bw : Rmax d * (q * d) < 2 ^ E.w
  bP : ∀ pt : Pat q d, bQ s pt * P < 2 ^ E.w
  aP : ∀ pt : Pat q d, aQ s pt * P < 2 ^ E.w
  bL : ∀ pt : Pat q d, bitsFor (bQ s pt * P) ≤ Lc + 1
  bw : ∀ pt : Pat q d, bitsFor (bQ s pt * P) < E.w

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)
variable {P : ℕ} [NeZero P] {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b : Co q d s → ZMod P)
  (ρ : ZMod P) (A : GA) (N MM K Kb Lc CL CD : ℕ)

/-- **The initial state** of the checksum stage: everything of `Ctx` but the two draws, and the counts. -/
structure ChkI (σ : St) : Prop where
  bb : ∀ x, σ.arr A.aB (e.symm x).val = (b x).val
  tF : ArrL A.aF SS.Fast.Score.kFn σ
  tG : ArrL A.aG SS.Fast.Score.kGn σ
  tD : ArrL A.aD SS.Fast.Score.Dtnn σ
  tA : ArrL A.aA SS.Fast.Score.Atnn σ
  tE : ArrL A.aE SS.Fast.Score.Etnn σ
  tab : TabP E A.aRe A.aIm F L σ
  fix : FixH E σ F L
  xq : σ.reg rQ = q
  xd : σ.reg rD = d
  xnn : σ.reg rNn = nn (q := q) (d := d) s
  xp : σ.reg 514 = P
  xcl : σ.reg kCL = CL
  xvn : σ.reg vaN = n
  xvr : σ.reg vaRo = ρ.val
  xmr : σ.reg mgR = Rmax d ^ q
  xmk : σ.reg mgK = Kb
  xn : σ.reg cN = N
  xk : σ.reg cKK = K
  xlc : σ.reg dLc = Lc
  xmm : σ.reg cMM = MM
  xcd : σ.reg cCD = CD
  nc : σ.reg cNC = n
  nl : σ.reg cNL = nLI q d
  np : σ.reg cNP = nPat q d
  br : σ.reg dB = Rmax d * (q * d)
  pr : σ.reg dP = P
  kr : σ.reg dK = K
  df : σ.reg dF < 2 ^ E.w

theorem ChkI.ctx {σ τ : St} (H : ChkI E e F L b ρ A N MM K Kb Lc CL CD σ) (hlow : A.Low) (hdis : A.Dis)
    (φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P))
    (hφ : ∀ x, τ.arr A.aPhi (e.symm x).val = (φ x).val) (hω : ∀ l, τ.arr A.aOm (eLI q d l).val = ocode (ω l))
    (ha : ∀ a, a < A.L → a ≠ A.aPhi → a ≠ A.aOm → τ.arr a = σ.arr a)
    (hr : ∀ y, ctxR y → τ.reg y = σ.reg y) : Ctx E e F L b ρ A N MM K Kb Lc CL CD φ ω τ := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hlow
  obtain ⟨-, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16⟩ := hdis
  have r : ∀ y, ctxR y → τ.reg y = σ.reg y := hr
  exact
  { phi := hφ
    om := hω
    bb := fun x => by rw [ha _ l2 d1 d2]; exact H.bb x
    tF := fun i hi => by rw [ha _ l4 d3 d4]; exact H.tF i hi
    tG := fun i hi => by rw [ha _ l5 d5 d6]; exact H.tG i hi
    tD := fun i hi => by rw [ha _ l6 d7 d8]; exact H.tD i hi
    tA := fun i hi => by rw [ha _ l7 d9 d10]; exact H.tA i hi
    tE := fun i hi => by rw [ha _ l8 d11 d12]; exact H.tE i hi
    tab := fun m hm => by rw [ha _ l9 d13 d14, ha _ l10 d15 d16]; exact H.tab m hm
    fix := H.fix.of (r _ (by simp [ctxR])) (r _ (by simp [ctxR])) (r _ (by simp [ctxR])) (r _ (by simp [ctxR]))
    xq := by rw [r _ (by simp [ctxR])]; exact H.xq
    xd := by rw [r _ (by simp [ctxR])]; exact H.xd
    xnn := by rw [r _ (by simp [ctxR])]; exact H.xnn
    xp := by rw [r _ (by simp [ctxR])]; exact H.xp
    xcl := by rw [r _ (by simp [ctxR])]; exact H.xcl
    xvn := by rw [r _ (by simp [ctxR])]; exact H.xvn
    xvr := by rw [r _ (by simp [ctxR])]; exact H.xvr
    xmr := by rw [r _ (by simp [ctxR])]; exact H.xmr
    xmk := by rw [r _ (by simp [ctxR])]; exact H.xmk
    xn := by rw [r _ (by simp [ctxR])]; exact H.xn
    xk := by rw [r _ (by simp [ctxR])]; exact H.xk
    xlc := by rw [r _ (by simp [ctxR])]; exact H.xlc
    xmm := by rw [r _ (by simp [ctxR])]; exact H.xmm
    xcd := by rw [r _ (by simp [ctxR])]; exact H.xcd }

end

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)
variable {P : ℕ} [NeZero P] {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (ρ : ZMod P)

/-- The cost bound of the whole checksum stage. -/
def chkB (q d n L N K Kb Lc CL HB : ℕ) : ℕ :=
  n * (23 * K + 43) + 15 * Lc + nLI q d * (q * 203 + 15 * Lc + 23 * K + 1503) +
    nPat q d * (patB q d n L N K Kb Lc CL HB + 7) + 100

include hρ in
/-- **The whole checksum stage on the machine.** -/
theorem chkM_run (c : Fin n → ℤ) (A : GA) (N MM K Kb Lc CL CD HB : ℕ) (σ : St)
    (G : GH E P q d s n e F L N MM K Kb Lc CL CD HB) (G2 : GH2 E P q d s n Lc) (hlow : A.Low) (hdis : A.Dis)
    (I : ChkI E e F L (bCo e c) ρ A N MM K Kb Lc CL CD σ) :
    ∃ τ cst, den E (chkM A) σ = (.ok τ, cst) ∧ cst ≤ chkB q d n L N K Kb Lc CL HB ∧
      τ.pos = (runP (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c)) ρw σ.pos).2 ∧
      (τ.reg cFl = 1 ↔ (runP (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c)) ρw σ.pos).1.isSome) ∧
      (∀ φ z, (runP (chkRun (w := E.w) e c K N MM CL CD (outF e F L N MM ρ c)) ρw σ.pos).1 = some (φ, z) →
        (∀ x, τ.arr A.aPhi (e.symm x).val = (φ x).val) ∧
        ∃ Z : ℤ × ℤ, z = scl n P * toC F Z ∧ τ.reg cA1 = zenc E.w Z.1 ∧ τ.reg cA2 = zenc E.w Z.2) ∧
      (∀ y, y ∉ wr (chkM A) → τ.reg y = σ.reg y) ∧ (∀ a, a ∉ sa (chkM A) → τ.arr a = σ.arr a) := by
  unfold chkM
  have hlow' := hlow
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hlow'
  have hφm := hdis.1
  have x0 : Fin MM := ⟨0, G.MM1⟩
  have hw := G.w34
  obtain ⟨τ, cst, hd, hc, hp, hf, hz⟩ :=
    chkC_run E ρw hρ e F L N MM ρ K CL CD x0 c A.aPhi A.aOm A.aPD A.aPA A.aPE (patC A)
      (fun φ ω τ => Ctx E e F L (bCo e c) ρ A N MM K Kb Lc CL CD φ ω τ) (patB q d n L N K Kb Lc CL HB)
      (patC_spec E ρw hρ e F L (bCo e c) ρ A N MM K Kb Lc CL CD HB x0 G hlow) G.N0
      (fun φ ω τ v H => Ctx.congr E e F L (bCo e c) ρ A N MM K Kb Lc CL CD H hlow (fun a _ => by simp)
        (fun y hy => by simp only [ctxR] at hy; simp only [St.set_reg]; rw [if_neg (by omega)]))
      (fun φ ω τ H => H.phi) σ Lc
      (fun φ ω τ hφ hω ha hr _ _ _ => I.ctx E e F L (bCo e c) ρ A N MM K Kb Lc CL CD hlow hdis φ ω hφ hω
        (fun a ha' h1 h2 => ha a h1 h2 (by simp only [GA.aPD]; omega) (by simp only [GA.aPA]; omega)
          (by simp only [GA.aPE]; omega))
        (fun y hy => hr y (by simp only [ctxR] at hy; omega)))
      (by simp [GA.aPD, GA.aPA]) (by simp [GA.aPD, GA.aPE]) (by simp [GA.aPA, GA.aPE])
      (by simp only [GA.aPD]; omega) (by simp only [GA.aPA]; omega) (by simp only [GA.aPE]; omega) hφm
      (by simp only [GA.aPD]; omega) (by simp only [GA.aPA]; omega) (by simp only [GA.aPE]; omega)
      I.nc I.nl I.np I.xq I.xd I.xnn I.br I.pr I.xlc I.kr G2.bPL G2.bPw G2.Pw G.Kw G.Lcw G2.nw G.AN G.liw G.lia
      G2.Bw G.M3w G.Sw G.aq G.bB G.hdw G.w34 G2.bP G2.aP G2.bL G2.bw G.nPw I.df
  refine ⟨τ, cst, hd, hc, hp, hf, hz, den_frame (E := E) _ σ τ (by rw [hd]), den_arrF E _ σ τ (by rw [hd])⟩

end

end SS.Fast.Impl.HL
