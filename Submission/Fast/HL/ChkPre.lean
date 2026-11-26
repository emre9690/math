import Submission.Fast.HL.ChkMath
import Submission.Fast.HL.ChkTop
import Submission.Fast.HL.Keys
import Submission.Fast.HL.KeysSort
import Submission.Fast.HL.MatchGrp
import Submission.Fast.HL.Int

/-!
# The pattern step of the checksum stage: programs, context, the decode stage

Arrays: the global ones (`GA`) are below `A.L`; the pattern-local ones are `A.L + i`.
`Ctx`: what holds across patterns (the draws `φ, ω`, the coefficient and the tables, the constants).
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

scoped notation "cVT" => (1216 : ℕ)
scoped notation "cMc" => (1217 : ℕ)
scoped notation "cMM" => (1218 : ℕ)
scoped notation "cCD" => (1219 : ℕ)
scoped notation "cOk" => (1221 : ℕ)
scoped notation "cOv" => (1222 : ℕ)

/-- The global arrays and the base of the local ones. -/
structure GA where
  aPhi : ℕ
  aB : ℕ
  aOm : ℕ
  aF : ℕ
  aG : ℕ
  aD : ℕ
  aA : ℕ
  aE : ℕ
  aRe : ℕ
  aIm : ℕ
  L : ℕ

namespace GA
variable (A : GA)
def aPD : ℕ := A.L
def aPA : ℕ := A.L + 1
def aPE : ℕ := A.L + 2
def aER : ℕ := A.L + 3
def aRZ : ℕ := A.L + 4
def aCnt : ℕ := A.L + 5
def aLst : ℕ := A.L + 6
def aHK : ℕ := A.L + 7
def aSc : ℕ := A.L + 8
def aLK : ℕ := A.L + 9
def aPS : ℕ := A.L + 10
def aU : ℕ := A.L + 11

/-- All global arrays are below the base. -/
def Low : Prop :=
  A.aPhi < A.L ∧ A.aB < A.L ∧ A.aOm < A.L ∧ A.aF < A.L ∧ A.aG < A.L ∧ A.aD < A.L ∧ A.aA < A.L ∧ A.aE < A.L ∧
    A.aRe < A.L ∧ A.aIm < A.L

def V : VArr := ⟨A.aPhi, A.aB, A.aOm, A.aF, A.aG, A.aD, A.aA, A.aE, A.aPD, A.aPA, A.aPE, A.aRZ, A.aPhi, A.aB,
  A.aRe, A.aIm⟩
end GA

/-! ## The programs -/

def prepC (A : GA) : Cm :=
  .seq (.asg rPat (.r cP)) (.seq (decC A.aPD A.aPA A.aPE) (.asg cVT (.bin .mul (.r rVal) (.r rTab))))

def parC (A : GA) : Cm :=
  .seq parB (.seq bzC (.seq (rzC A.aPD A.aER A.aRZ) (.asg vaRB (.bin .mul (.r mgR) (.r rBz)))))

def sumP (A : GA) : Cm :=
  .seq (.ite (.r sMd) (.k 1) (.seq (.asg sCt (.r cMc)) (.asg vaC (.k 1)))
      (.seq (.asg sCt (.r cN)) (.asg vaC (.r cMc))))
  (.seq (sumC A.V A.aU A.aHK A.aLK A.aPS)
  (.seq (.ite (.r sMd) (.k 1) .skip (.seq (sdivC sS1 sS1 cN fH) (sdivC sS2 sS2 cN fH)))
  (.seq (.asg cA1 (.bin .add (.r cA1) (.r sS1))) (.asg cA2 (.bin .add (.r cA2) (.r sS2))))))

def drawC (A : GA) : Cm :=
  .seq (.ite (.k 0) (.r cMc) (.asg sMd (.r rSmp)) (.asg sMd (.k 0)))
  (.seq (.asg cM (.r cMc)) (.seq (.ite (.r cM) (.k 1) (.asg cM (.k 1)) .skip)
  (.seq (.ite (.r cMM) (.r cM) (.asg cM (.r cMM)) .skip)
  (.seq (idxC A.aU) (.ite (.k 0) (.r cFl) (sumP A) .skip)))))

def grpC (A : GA) : Cm :=
  .seq (sortDD A.aSc A.aLK) (.seq (.asg mgN (.r kMH)) (.seq (.asg mgB (.r rBz)) (.seq (.asg mgL (.r oL))
  (.seq (groupsC A.aHK A.aLK A.aPS) (.asg cMc (.r mgM))))))

def ovC : Cm :=
  .seq (.ite (.r cCD) (.r cMc) (.asg cOk (.k 1)) (.asg cOk (.k 0)))
    (.asg cOv (.bin .mul (.bin .sub (.k 1) (.r rSmp)) (.r cOk)))

def vtC (A : GA) : Cm :=
  .seq (parC A) (.seq (keysC A.aPhi A.aB A.aOm A.aF A.aG A.aPA A.aPE A.aRZ A.aCnt A.aLst A.aHK A.aSc)
    (.ite (.k 0) (.r kOv) (.asg cFl (.k 0))
      (.seq (grpC A) (.seq ovC (.ite (.k 0) (.r cOv) (.asg cFl (.k 0)) (drawC A))))))

/-- **One pattern step.** -/
def patC (A : GA) : Cm :=
  .seq (prepC A) (.ite (.k 0) (.r cVT) (vtC A) (.seq (.asg cM (.k 1)) (idxC A.aU)))


/-! ## Arrays a program stores to -/

def sa : Cm → List ℕ
  | .sto a _ _ => [a]
  | .seq s t => sa s ++ sa t
  | .ite _ _ s t => sa s ++ sa t
  | .rep _ _ s => sa s
  | _ => []

section
variable (E : Env)

theorem repD_arrF (f : St → R × ℕ) (c : ℕ) (l : List ℕ)
    (hf : ∀ σ σ', (f σ).1 = .ok σ' → ∀ a, a ∉ l → σ'.arr a = σ.arr a) :
    ∀ r k σ σ', (repD f c r k σ).1 = .ok σ' → ∀ a, a ∉ l → σ'.arr a = σ.arr a
  | 0, k, σ, σ', h => by simp only [repD, R.ok.injEq] at h; intro a _; rw [← h]; rfl
  | r + 1, k, σ, σ', h => by
    simp only [repD] at h
    split at h
    · rename_i σ1 c1 hfe
      intro a ha
      rw [repD_arrF f c l hf r (k + 1) σ1 σ' h a ha, hf _ _ (by rw [hfe]) a ha]; rfl
    · simp at h
    · simp at h

theorem den_arrF : ∀ (s : Cm) (σ σ' : St), (den E s σ).1 = .ok σ' → ∀ a, a ∉ sa s → σ'.arr a = σ.arr a
  | .asg x e, σ, σ', h, a, _ => by
    simp only [den] at h; split_ifs at h; simp only [R.ok.injEq] at h; subst h; rfl
  | .sto b i v, σ, σ', h, a, ha => by
    simp only [den] at h; split_ifs at h; simp only [R.ok.injEq] at h; subst h
    simp only [sa, List.mem_singleton] at ha
    funext k; simp [ha]
  | .rnd x, σ, σ', h, a, _ => by simp only [den, R.ok.injEq] at h; subst h; rfl
  | .seq s t, σ, σ', h, a, ha => by
    simp only [sa, List.mem_append, not_or] at ha
    simp only [den] at h
    split at h
    · rename_i σ1 c1 hs
      rw [den_arrF t σ1 σ' h a ha.2, den_arrF s σ σ1 (by rw [hs]) a ha.1]
    · rename_i r hr; exact (hr σ' (den E s σ).2 (Prod.ext h rfl)).elim
  | .ite x y s t, σ, σ', h, a, ha => by
    simp only [sa, List.mem_append, not_or] at ha
    simp only [den] at h; split_ifs at h
    · exact den_arrF s σ σ' h a ha.1
    · exact den_arrF t σ σ' h a ha.2
  | .rep c n s, σ, σ', h, a, ha => by
    simp only [sa] at ha
    simp only [den] at h; split_ifs at h
    exact repD_arrF (den E s) c (sa s) (fun σ σ' h' => den_arrF s σ σ' h') _ _ _ _ h a ha
  | .halt _, σ, σ', h, _, _ => by simp [den] at h
  | .skip, σ, σ', h, a, _ => by simp only [den, R.ok.injEq] at h; rw [h]

variable {E}

/-- Register and array frames of a run. -/
theorem Runs.fr {s : Cm} {σ : St} {Q : St → ℕ → Prop} (h : Runs E s σ Q) :
    Runs E s σ fun τ c => Q τ c ∧ (∀ y, y ∉ wr s → τ.reg y = σ.reg y) ∧ (∀ a, a ∉ sa s → τ.arr a = σ.arr a) := by
  obtain ⟨τ, c, h1, h3⟩ := h
  exact ⟨τ, c, h1, h3, den_frame s σ τ (by rw [h1]), den_arrF E s σ τ (by rw [h1])⟩

/-- A final assignment. -/
theorem runs_asg' {x : ℕ} {e : Ex} {σ : St} {Q : St → ℕ → Prop} (v : ℕ) (he : okE E σ e) (hv : evn σ e = v)
    (h : ∀ σ' : St, σ'.reg x = v → (∀ y, y ≠ x → σ'.reg y = σ.reg y) → σ'.arr = σ.arr → σ'.pos = σ.pos →
      Q σ' (ecost e + 1)) : Runs E (.asg x e) σ Q :=
  runs_asg he (hv ▸ h _ (by simp) (fun y hy => by simp [hy]) (by simp) (by simp))

end

/-! ## The context -/

/-- The registers the context reads. -/
def ctxR (y : ℕ) : Prop :=
  y = 700 ∨ y = 701 ∨ y = 702 ∨ (510 ≤ y ∧ y ≤ 514) ∨ y = 1009 ∨ y = 1122 ∨ y = 1123 ∨ y = 1102 ∨ y = 1106 ∨
    y = 1202 ∨ y = 1204 ∨ y = 904 ∨ y = 1218 ∨ y = 1219

section
variable (E : Env) {P : ℕ} [NeZero P] {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b : Co q d s → ZMod P)
  (ρ : ZMod P) (A : GA) (N MM K Kb Lc CL CD : ℕ)

/-- What holds across the patterns. -/
structure Ctx (φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (τ : St) : Prop where
  phi : ∀ x, τ.arr A.aPhi (e.symm x).val = (φ x).val
  om : ∀ l, τ.arr A.aOm (eLI q d l).val = ocode (ω l)
  bb : ∀ x, τ.arr A.aB (e.symm x).val = (b x).val
  tF : ArrL A.aF SS.Fast.Score.kFn τ
  tG : ArrL A.aG SS.Fast.Score.kGn τ
  tD : ArrL A.aD SS.Fast.Score.Dtnn τ
  tA : ArrL A.aA SS.Fast.Score.Atnn τ
  tE : ArrL A.aE SS.Fast.Score.Etnn τ
  tab : TabP E A.aRe A.aIm F L τ
  fix : FixH E τ F L
  xq : τ.reg rQ = q
  xd : τ.reg rD = d
  xnn : τ.reg rNn = nn (q := q) (d := d) s
  xp : τ.reg 514 = P
  xcl : τ.reg kCL = CL
  xvn : τ.reg vaN = n
  xvr : τ.reg vaRo = ρ.val
  xmr : τ.reg mgR = Rmax d ^ q
  xmk : τ.reg mgK = Kb
  xn : τ.reg cN = N
  xk : τ.reg cKK = K
  xlc : τ.reg dLc = Lc
  xmm : τ.reg cMM = MM
  xcd : τ.reg cCD = CD

theorem Ctx.congr {φ : Co q d s → ZMod P} {ω : LI q d → Option (ZMod P)} {σ τ : St}
    (H : Ctx E e F L b ρ A N MM K Kb Lc CL CD φ ω σ) (hlow : A.Low) (ha : ∀ a, a < A.L → τ.arr a = σ.arr a)
    (hr : ∀ y, ctxR y → τ.reg y = σ.reg y) : Ctx E e F L b ρ A N MM K Kb Lc CL CD φ ω τ := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hlow
  have r : ∀ y, ctxR y → τ.reg y = σ.reg y := hr
  exact
  { phi := fun x => by rw [ha _ l1]; exact H.phi x
    om := fun l => by rw [ha _ l3]; exact H.om l
    bb := fun x => by rw [ha _ l2]; exact H.bb x
    tF := fun i hi => by rw [ha _ l4]; exact H.tF i hi
    tG := fun i hi => by rw [ha _ l5]; exact H.tG i hi
    tD := fun i hi => by rw [ha _ l6]; exact H.tD i hi
    tA := fun i hi => by rw [ha _ l7]; exact H.tA i hi
    tE := fun i hi => by rw [ha _ l8]; exact H.tE i hi
    tab := fun m hm => by rw [ha _ l9, ha _ l10]; exact H.tab m hm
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

end SS.Fast.Impl.HL
