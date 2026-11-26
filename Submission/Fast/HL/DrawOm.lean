import Submission.Fast.HL.Draw

/-!
# The label draws of the checksum stage on the machine

`omC aOm aPD aPA aPE` runs the label draws `drawFun (eLI q d) (labOf s K)` over the machine indices
`i < nLI q d` (register `dN`). At the first index of each pattern block (`i % B = 0`, `B = Rmax d * (q * d)`
in `dB`) it decodes the pattern `i / B` (`decC`), computes `aQ`, `bQ` (`parB`) and sets up the sampler for
`unifCapped (bQ * P) (bitsFor (bQ * P)) K`; it then stores `ocode` of each label at `aOm[i]`.
Like `phiC`, it stops drawing at the first failure.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-! ## Label numbering -/

theorem eLI_div_B {q d : ℕ} (x : LI q d) :
    (eLI q d x).val / (Rmax d * (q * d)) = (ePat q d x.1).val := by
  obtain ⟨pt, r, j, i⟩ := x
  rw [eLI_val]
  have hji : j.val * d + i.val < q * d := by
    have := j.isLt; have := i.isLt
    calc j.val * d + i.val < j.val * d + d := by omega
      _ = (j.val + 1) * d := by ring
      _ ≤ q * d := Nat.mul_le_mul_right _ (by omega)
  have hlt : j.val * d + i.val + q * d * r.val < Rmax d * (q * d) := by
    have := r.isLt
    calc j.val * d + i.val + q * d * r.val < q * d + q * d * r.val := by omega
      _ = q * d * (r.val + 1) := by ring
      _ ≤ q * d * Rmax d := Nat.mul_le_mul_left _ (by omega)
      _ = Rmax d * (q * d) := by ring
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]

theorem ePat_lab {q d : ℕ} (k : ℕ) (hk : k < nLI q d) :
    (ePat q d ((eLI q d).symm ⟨k, hk⟩).1).val = k / (Rmax d * (q * d)) := by
  rw [← eLI_div_B]; simp

/-! ## The programs -/

/-- Set up the sampler for the pattern of index `dI`. -/
def setP (aPD aPA aPE : ℕ) : Cm :=
  .seq (.asg rPat (.bin .div (.r dI) (.r dB))) (.seq (decC aPD aPA aPE) (.seq parB
  (.seq (.asg dM (.bin .mul (.r rBQ) (.r dP))) (.seq p2C (.seq (.asg sP (.r dT)) (.seq (.asg sM (.r dM))
  (.asg dAP (.bin .mul (.r rAQ) (.r dP)))))))))

/-- Draw one label and store its code. -/
def labB (aOm : ℕ) : Cm :=
  .seq unifC (.ite (.r sF) (.k 1) (.asg dF (.k 0))
    (.ite (.r sV) (.r dAP) (.sto aOm (.r dI) (.bin .add (.bin .rem (.r sV) (.r dP)) (.k 1)))
      (.sto aOm (.r dI) (.k 0))))

def omB (aOm aPD aPA aPE : ℕ) : Cm :=
  .ite (.k 0) (.r dF) (.seq (.ite (.bin .rem (.r dI) (.r dB)) (.k 1) (setP aPD aPA aPE) .skip) (labB aOm)) .skip

def omC (aOm aPD aPA aPE : ℕ) : Cm :=
  .seq (.asg sK (.r dK)) (.seq (.asg dF (.k 1)) (.rep dI dN (omB aOm aPD aPA aPE)))

theorem noSto_parB : noSto parB := by simp [noSto, parB]
theorem noRnd_parB : noRnd parB := by simp [noRnd, parB]

section
variable (E : Env)

/-- The sampler set-up for pattern `pt`. -/
theorem setP_run {q d : ℕ} (s P Lc : ℕ) (aPD aPA aPE : ℕ) (pt : Pat q d) (σ : St)
    (h12 : aPD ≠ aPA) (h13 : aPD ≠ aPE) (h23 : aPA ≠ aPE)
    (hQ : σ.reg rQ = q) (hD : σ.reg rD = d) (hNn : σ.reg rNn = nn (q := q) (d := d) s)
    (hpt : (ePat q d pt).val = σ.reg dI / σ.reg dB) (hIw : σ.reg dI < 2 ^ E.w) (hBw : σ.reg dB < 2 ^ E.w)
    (hPr : σ.reg dP = P) (hLr : σ.reg dLc = Lc) (hP0 : 0 < P)
    (hMw : M3 d < 2 ^ E.w)
    (hSw : q * Cc d + 2 ^ 25 * d + 2 ^ 20 * d + 567045 * d + 2 * Cc d < 2 ^ E.w) (hA : E.A * q ≤ 2 ^ (E.w - 1))
    (hBig : 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) < 2 ^ E.w) (hdw : 2 ^ 25 * d < 2 ^ E.w)
    (hw : 34 ≤ E.w)
    (hbP : bQ s pt * P < 2 ^ E.w) (haP : aQ s pt * P < 2 ^ E.w) (hLcw : Lc < 2 ^ E.w)
    (hbL : bitsFor (bQ s pt * P) ≤ Lc + 1) (hbw : bitsFor (bQ s pt * P) < E.w) :
    Runs E (setP aPD aPA aPE) σ fun τ c => c ≤ q * 203 + 15 * Lc + 1450 ∧
      τ.reg sP = 2 ^ bitsFor (bQ s pt * P) ∧ τ.reg sM = bQ s pt * P ∧ τ.reg dAP = aQ s pt * P ∧
      (∀ b, b ≠ aPD → b ≠ aPA → b ≠ aPE → τ.arr b = σ.arr b) ∧ τ.pos = σ.pos := by
  have hTw : 2 ^ bitsFor (bQ s pt * P) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hbw
  have hpw : (ePat q d pt).val < 2 ^ E.w := by rw [hpt]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hIw
  have hb1 : bQ s pt ≤ bQ s pt * P := Nat.le_mul_of_pos_right _ hP0
  have hP1 : P ≤ bQ s pt * P := Nat.le_mul_of_pos_left _ (Det.bQ_pos s pt)
  have ha1 : aQ s pt ≤ aQ s pt * P := Nat.le_mul_of_pos_right _ hP0
  refine runs_asg_seq' E (σ.reg dI / σ.reg dB) (by okt []; omega) (by simp) fun σ1 h1 h1f h1a h1p => ?_
  refine runs_seq ?_
  obtain ⟨τ2, c2, hd2, hc2, hO⟩ := decC_run (E := E) aPD aPA aPE pt σ1 h12 h13 h23
    (by rw [h1f _ (by decide), hQ]) (by rw [h1f _ (by decide), hD]) (by rw [h1, hpt]) hMw hpw hSw
    (by have := hA; exact this) (by omega)
  refine ⟨τ2, c2, hd2, ?_⟩
  have f2 : ∀ y, y ≠ rPat → (y < 704 ∨ 720 < y) → τ2.reg y = σ.reg y := fun y h h' => by
    rw [hO.frame y h', h1f y h]
  refine runs_seq ?_
  obtain ⟨τ3, c3, hd3, ⟨⟨⟨hc3, hAQ, hBQ, -, -⟩, ha3⟩, hp3⟩, hf3⟩ :=
    (((parB_run (E := E) s pt τ2 (by rw [f2 _ (by decide) (by decide), hQ])
      (by rw [f2 _ (by decide) (by decide), hNn]) hO.off hO.sd hO.sa hO.se hBig hdw hw).arr noSto_parB).pos
      noRnd_parB).frame
  refine ⟨τ3, c3, hd3, ?_⟩
  have f3 : ∀ y, y ≠ rPat → (y < 704 ∨ 728 < y) → τ3.reg y = σ.reg y := fun y h h' => by
    rw [hf3 y (by simp [wr, parB]; omega), f2 y h (by omega)]
  have h3P : τ3.reg dP = P := by rw [f3 _ (by decide) (by decide), hPr]
  refine runs_asg_seq' E (bQ s pt * P) (by okt [hBQ, h3P]; omega) (by simp [hBQ, h3P])
    fun σ4 h4 h4f h4a h4p => ?_
  refine runs_seq ?_
  obtain ⟨τ5, c5, hd5, hc5, hT5, hf5, ha5, hp5⟩ :=
    p2C_run σ4 (bQ s pt * P) Lc h4 (by rw [h4f _ (by decide), f3 _ (by decide) (by decide), hLr])
      hbP hLcw hbL hbw
  refine ⟨τ5, c5, hd5, ?_⟩
  refine runs_asg_seq' E (2 ^ bitsFor (bQ s pt * P)) (by okt [hT5]; omega) (by simp [hT5]) fun σ6 h6 h6f h6a h6p => ?_
  have h6M : σ6.reg dM = bQ s pt * P := by rw [h6f _ (by decide), hf5 _ (by decide) (by decide), h4]
  refine runs_asg_seq' E (bQ s pt * P) (by okt [h6M]; omega) (by simp [h6M]) fun σ7 h7 h7f h7a h7p => ?_
  have h7A : σ7.reg rAQ = aQ s pt := by
    rw [h7f _ (by decide), h6f _ (by decide), hf5 _ (by decide) (by decide), h4f _ (by decide), hAQ]
  have h7P : σ7.reg dP = P := by
    rw [h7f _ (by decide), h6f _ (by decide), hf5 _ (by decide) (by decide), h4f _ (by decide), h3P]
  refine runs_asg (by okt [h7A, h7P]; omega) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ecost, cc] at *; omega
  · simp only [St.set_reg]; rw [if_neg (by decide), h7f _ (by decide), h6]
  · simp only [St.set_reg]; rw [if_neg (by decide), h7]
  · simp [h7A, h7P]
  · intro b hb1 hb2 hb3
    funext i
    simp only [St.set_arr]; rw [h7a, h6a, ha5, h4a, ha3]; exact hO.oth b i hb1 hb2 hb3 ▸ by rw [h1a]
  · simp only [St.set_pos]; rw [h7p, h6p, hp5, h4p, hp3, hO.pos, h1p]


section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
/-- One label draw: index `k`, sampler `labSamp P a b (bitsFor (b * P)) K` set up in the registers. -/
theorem labB_step {P : ℕ} [NeZero P] (g : ℕ → Prog (BitVec E.w) (Option (Option (ZMod P))))
    (aOm a b K p0 k : ℕ) (l : List (Option (ZMod P))) (τ : St)
    (hg : g k = labSamp (w := E.w) P a b (bitsFor (b * P)) K)
    (hI : DInv E ρw g ocode aOm p0 k τ) (hDo : (dfold ρw g k (some [], p0)).1 = some l)
    (hP : τ.reg sP = 2 ^ bitsFor (b * P)) (hL : bitsFor (b * P) < E.w) (hM : τ.reg sM = b * P)
    (hMw : b * P < 2 ^ E.w) (hK : τ.reg sK = K) (hKw : K < 2 ^ E.w) (hAP : τ.reg dAP = a * P)
    (hAPw : a * P < 2 ^ E.w) (hPr : τ.reg dP = P) (hPw : P < 2 ^ E.w)
    (hdI : τ.reg dI = k) (hkw : k < 2 ^ E.w) (hkA : E.A * (k + 1) ≤ 2 ^ (E.w - 1)) :
    Runs E (labB aOm) τ fun τ' c => c ≤ 23 * K + 30 ∧
      DInv E ρw g ocode aOm p0 (k + 1) τ' ∧ (∀ b, b ≠ aOm → τ'.arr b = τ.arr b) := by
  obtain ⟨hpos, hF, harr⟩ := hI
  have hρw := hρw_of E ρw hρ
  have hw1 : 1 ≤ E.w := by omega
  have h1w : (1 : ℕ) < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  set D := dfold ρw g k (some [], p0) with hD
  have hD1 : dfold ρw g (k + 1) (some [], p0) = dstep ρw g D k := dfold_succ _ _ _ _
  rw [hDo] at hF
  simp only [Option.isSome_some, if_true] at hF
  have hlen : l.length = k := dfold_length ρw _ k p0 l (by rw [← hD, hDo])
  obtain ⟨τ1, c1, hd1, hc1, hp1, hF1, hV1⟩ :=
    unifC_den E ρw hρ τ (b * P) (bitsFor (b * P)) K hP hL hM hMw hK hKw hρw
  have hfr1 := den_frame unifC τ τ1 (by rw [hd1])
  have har1 := den_arr unifC τ τ1 noSto_unifC (by rw [hd1])
  have hdF1 : τ1.reg dF = 1 := by rw [hfr1 dF (by decide), hF]
  have hdI1 : τ1.reg dI = k := by rw [hfr1 dI (by decide), hdI]
  have hAP1 : τ1.reg dAP = a * P := by rw [hfr1 dAP (by decide), hAP]
  have hP1 : τ1.reg dP = P := by rw [hfr1 dP (by decide), hPr]
  refine runs_seq ⟨τ1, c1, hd1, ?_⟩
  have hstep : dstep ρw g D k =
      ((runP (unifCapped (w := E.w) (b * P) (bitsFor (b * P)) K) ρw τ.pos).1.map
          (fun v => l ++ [if v < a * P then some (v : ZMod P) else none]),
        (runP (unifCapped (w := E.w) (b * P) (bitsFor (b * P)) K) ρw τ.pos).2) := by
    unfold dstep; rw [hDo]; simp only; rw [hg, runP_labSamp, ← hpos]; simp [Function.comp_def]
  rcases hu : (runP (unifCapped (w := E.w) (b * P) (bitsFor (b * P)) K) ρw τ.pos) with ⟨_ | v, r'⟩
  · rw [hu] at hF1 hp1
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at hF1
    refine runs_ite (by okt [hF1]; omega) (by okt []; omega) (fun _ => ?_) (fun h => by simp [hF1] at h)
    refine runs_asg (by okt []; omega) ⟨by simp; omega, ?_, fun b _ => by simp [har1]⟩
    unfold DInv; rw [hD1, hstep, hu]
    refine ⟨by simpa using hp1, by simp, fun l' hl' => by simp at hl'⟩
  · rw [hu] at hF1 hp1
    simp only [Option.isSome_some, if_true] at hF1
    have hV : τ1.reg sV = v := hV1 v (by rw [hu])
    have hvP : v < b * P := runP_unifCapped_lt E ρw (b * P) (bitsFor (b * P)) K τ.pos v (by rw [hu])
    have hmod : v % P + 1 ≤ P := Nat.mod_lt _ hP0
    refine runs_ite (by okt [hF1]; omega) (by okt []; omega) (fun h => by simp [hF1] at h) (fun _ => ?_)
    have post : ∀ cv, cv = ocode (if v < a * P then some (v : ZMod P) else none) →
        DInv E ρw g ocode aOm p0 (k + 1) (τ1.setA aOm k cv) := by
      intro cv hcv
      unfold DInv; rw [hD1, hstep, hu]
      refine ⟨by simpa using hp1, by simpa using hdF1, ?_⟩
      intro l' hl' i hi
      simp at hl'
      subst hl'
      simp only [St.setA_arr, true_and]
      rw [List.length_append, List.length_singleton] at hi
      by_cases hik : i < l.length
      · rw [if_neg (by omega), List.getElem_append_left hik, har1]
        exact harr l hDo i hik
      · have hik' : i = k := by omega
        subst hik'
        rw [if_pos rfl]
        simp only [← hlen, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        exact hcv
    refine runs_ite (by okt [hV]; omega) (by okt [hAP1]; omega) (fun hlt => ?_) (fun hlt => ?_)
    · simp only [evn_r, hV, hAP1] at hlt
      refine runs_sto (by okt [hdI1]; omega) (by okt [hV, hP1]; omega)
        (by simp only [evn_r, hdI1]; exact hkA) ?_
      simp only [evn_r, evn_add, evn_rem, evn_k, hdI1, hV, hP1]
      refine ⟨by simp [ecost]; omega, post _ ?_, fun b hb => by funext j; simp [St.setA_arr, hb, har1]⟩
      rw [if_pos hlt]; simp [ocode, ZMod.val_natCast]
    · simp only [evn_r, hV, hAP1] at hlt
      refine runs_sto (by okt [hdI1]; omega) (by okt []; omega)
        (by simp only [evn_r, hdI1]; exact hkA) ?_
      simp only [evn_r, evn_k, hdI1]
      refine ⟨by simp [ecost]; omega, post _ ?_, fun b hb => by funext j; simp [St.setA_arr, hb, har1]⟩
      rw [if_neg hlt]; rfl

end

/-! ## The loop -/

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

/-- The label sampler of machine index `k`. -/
def gLab (P : ℕ) [NeZero P] (q d s K : ℕ) : ℕ → Prog (BitVec E.w) (Option (Option (ZMod P))) :=
  fun k => if h : k < nLI q d then labOf (w := E.w) (P := P) s K ((eLI q d).symm ⟨k, h⟩) else .ret none

theorem DInv_congr {Ω : Type} (g : ℕ → Prog (BitVec E.w) (Option Ω)) (enc : Ω → ℕ) (a p0 k : ℕ)
    (τ τ' : St) (hp : τ'.pos = τ.pos) (hF : τ'.reg dF = τ.reg dF) (ha : τ'.arr a = τ.arr a)
    (h : DInv E ρw g enc a p0 k τ) : DInv E ρw g enc a p0 k τ' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [hp, h1], by rw [hF, h2], fun l hl i hi => by rw [ha]; exact h3 l hl i hi⟩

/-- The registers that stay put during the label loop. -/
def OCR (q d s B P Lc K : ℕ) (τ : St) : Prop :=
  τ.reg rQ = q ∧ τ.reg rD = d ∧ τ.reg rNn = nn (q := q) (d := d) s ∧ τ.reg dB = B ∧ τ.reg dP = P ∧
    τ.reg dLc = Lc ∧ τ.reg sK = K

theorem OCR_of {q d s B P Lc K : ℕ} {τ τ' : St}
    (h : ∀ y, (y = rQ ∨ y = rD ∨ y = rNn ∨ y = dB ∨ y = dP ∨ y = dLc ∨ y = sK) → τ'.reg y = τ.reg y)
    (hC : OCR q d s B P Lc K τ) : OCR q d s B P Lc K τ' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hC
  exact ⟨by rw [h _ (by simp), a1], by rw [h _ (by simp), a2], by rw [h _ (by simp), a3],
    by rw [h _ (by simp), a4], by rw [h _ (by simp), a5], by rw [h _ (by simp), a6], by rw [h _ (by simp), a7]⟩

/-- The sampler parameters of the pattern block of `k`. -/
def PInv (q d s P : ℕ) (k : ℕ) (τ : St) : Prop :=
  ∃ pt : Pat q d, (ePat q d pt).val = k / (Rmax d * (q * d)) ∧ τ.reg sP = 2 ^ bitsFor (bQ s pt * P) ∧
    τ.reg sM = bQ s pt * P ∧ τ.reg dAP = aQ s pt * P

/-- The label-loop invariant. -/
def OI (P : ℕ) [NeZero P] (q d s K Lc aOm aPD aPA aPE p0 : ℕ) (σ0 : St) (k : ℕ) (τ : St) : Prop :=
  DInv E ρw (gLab E P q d s K) ocode aOm p0 k τ ∧
    ((dfold ρw (gLab E P q d s K) k (some [], p0)).1.isSome → k % (Rmax d * (q * d)) ≠ 0 → PInv q d s P k τ) ∧
    OCR q d s (Rmax d * (q * d)) P Lc K τ ∧
    (∀ b, b ≠ aOm → b ≠ aPD → b ≠ aPA → b ≠ aPE → τ.arr b = σ0.arr b)

theorem wr_labB (aOm y : ℕ) (hy : y ∈ wr (labB aOm)) : y = sF ∨ y = sI ∨ y = sX ∨ y = sV ∨ y = dF := by
  simp [wr, labB, unifC, unifB] at hy; omega

theorem wr_setP (aPD aPA aPE y : ℕ) (hy : y ∈ wr (setP aPD aPA aPE)) :
    y = rPat ∨ (704 ≤ y ∧ y ≤ 728) ∨ y = dM ∨ y = dT ∨ y = dW ∨ y = sP ∨ y = sM ∨ y = dAP := by
  simp [wr, setP, decC, setupC, decB, parB, p2C] at hy; omega

include hρ in
/-- The draw half of one loop pass. -/
theorem labPart {P : ℕ} [NeZero P] {q d s K Lc aOm aPD aPA aPE p0 k : ℕ} {σ0 τ : St} (l : List (Option (ZMod P)))
    (hk : k < nLI q d) (hD : DInv E ρw (gLab E P q d s K) ocode aOm p0 k τ)
    (hDo : (dfold ρw (gLab E P q d s K) k (some [], p0)).1 = some l)
    (hC : OCR q d s (Rmax d * (q * d)) P Lc K τ) (hPI : PInv q d s P k τ)
    (hA : ∀ b, b ≠ aOm → b ≠ aPD → b ≠ aPA → b ≠ aPE → τ.arr b = σ0.arr b)
    (hdI : τ.reg dI = k) (hkw : k < 2 ^ E.w) (hkA : E.A * (k + 1) ≤ 2 ^ (E.w - 1)) (hKw : K < 2 ^ E.w)
    (hbP : ∀ pt : Pat q d, bQ s pt * P < 2 ^ E.w) (haP : ∀ pt : Pat q d, aQ s pt * P < 2 ^ E.w)
    (hbw : ∀ pt : Pat q d, bitsFor (bQ s pt * P) < E.w) :
    Runs E (labB aOm) τ fun τ' c => c ≤ 23 * K + 30 ∧
      OI E ρw P q d s K Lc aOm aPD aPA aPE p0 σ0 (k + 1) τ' := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  obtain ⟨pt', hpt', hsP, hsM, hAP⟩ := hPI
  set lab := (eLI q d).symm ⟨k, hk⟩ with hlab
  have hpe : pt' = lab.1 := (ePat q d).injective (Fin.ext (by rw [hpt', hlab, ePat_lab]))
  subst hpe
  have hPw : P < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Det.bQ_pos s lab.1)) (hbP lab.1)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hC
  refine ((labB_step E ρw hρ (gLab E P q d s K) aOm (aQ s lab.1) (bQ s lab.1) K p0 k l τ
    (by simp only [gLab, dif_pos hk]; rfl) hD hDo hsP (hbw _) hsM (hbP _) c7 hKw hAP (haP _) c5 hPw hdI hkw
    hkA).frame).mono ?_
  rintro τ' c ⟨⟨hc, hD', ha'⟩, hfr⟩
  refine ⟨hc, hD', ?_, OCR_of (fun y hy => hfr y fun hm => by have := wr_labB aOm y hm; omega)
    ⟨c1, c2, c3, c4, c5, c6, c7⟩, fun b h1 h2 h3 h4 => by rw [ha' b h1, hA b h1 h2 h3 h4]⟩
  intro _ hk1
  have hdiv : (k + 1) / (Rmax d * (q * d)) = k / (Rmax d * (q * d)) :=
    Nat.succ_div_of_not_dvd (fun h => hk1 (Nat.mod_eq_zero_of_dvd h))
  have hnw : ∀ y, (y = sP ∨ y = sM ∨ y = dAP) → τ'.reg y = τ.reg y := fun y hy =>
    hfr y fun hm => by have := wr_labB aOm y hm; omega
  exact ⟨lab.1, by rw [hdiv, hpt'], by rw [hnw _ (by simp), hsP], by rw [hnw _ (by simp), hsM],
    by rw [hnw _ (by simp), hAP]⟩

end

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
theorem omB_step {P : ℕ} [NeZero P] {q d s K Lc aOm aPD aPA aPE p0 k : ℕ} {σ0 τ : St}
    (h12 : aPD ≠ aPA) (h13 : aPD ≠ aPE) (h23 : aPA ≠ aPE)
    (h01 : aOm ≠ aPD) (h02 : aOm ≠ aPA) (h03 : aOm ≠ aPE)
    (hk : k < nLI q d) (hI : OI E ρw P q d s K Lc aOm aPD aPA aPE p0 σ0 k τ)
    (hnw : nLI q d < 2 ^ E.w) (hnA : E.A * (nLI q d + 1) ≤ 2 ^ (E.w - 1))
    (hBw : Rmax d * (q * d) < 2 ^ E.w) (hKw : K < 2 ^ E.w) (hLcw : Lc < 2 ^ E.w)
    (hMw : M3 d < 2 ^ E.w)
    (hSw : q * Cc d + 2 ^ 25 * d + 2 ^ 20 * d + 567045 * d + 2 * Cc d < 2 ^ E.w) (hAq : E.A * q ≤ 2 ^ (E.w - 1))
    (hBig : 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) < 2 ^ E.w) (hdw : 2 ^ 25 * d < 2 ^ E.w)
    (hw : 34 ≤ E.w)
    (hbP : ∀ pt : Pat q d, bQ s pt * P < 2 ^ E.w) (haP : ∀ pt : Pat q d, aQ s pt * P < 2 ^ E.w)
    (hbL : ∀ pt : Pat q d, bitsFor (bQ s pt * P) ≤ Lc + 1) (hbw : ∀ pt : Pat q d, bitsFor (bQ s pt * P) < E.w) :
    Runs E (omB aOm aPD aPA aPE) (τ.set dI k) fun τ' c => c ≤ q * 203 + 15 * Lc + 23 * K + 1500 ∧
      OI E ρw P q d s K Lc aOm aPD aPA aPE p0 σ0 (k + 1) τ' := by
  obtain ⟨hD, hPI, hC, hA⟩ := hI
  have hkw : k < 2 ^ E.w := by omega
  have hkA : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hnA
  have hB0 : 0 < Rmax d * (q * d) := by
    rcases Nat.eq_zero_or_pos (Rmax d * (q * d)) with h | h
    · simp [nLI, h] at hk
    · exact h
  have h1w : (1 : ℕ) < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hC0 : OCR q d s (Rmax d * (q * d)) P Lc K (τ.set dI k) :=
    OCR_of (fun y hy => by simp only [St.set_reg]; rw [if_neg (by omega)]) hC
  have hD0 : DInv E ρw (gLab E P q d s K) ocode aOm p0 k (τ.set dI k) :=
    DInv_set E ρw _ _ _ _ _ τ _ _ (by decide) hD
  have hA0 : ∀ b, b ≠ aOm → b ≠ aPD → b ≠ aPA → b ≠ aPE → (τ.set dI k).arr b = σ0.arr b :=
    fun b a1 a2 a3 a4 => by simp only [St.set_arr]; exact hA b a1 a2 a3 a4
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hC0
  have d4 : τ.reg dB = Rmax d * (q * d) := hC.2.2.2.1
  have hF0 := hD.2.1
  set D := dfold ρw (gLab E P q d s K) k (some [], p0) with hDD
  rcases hDo : D.1 with _ | l
  · rw [hDo] at hF0
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at hF0
    refine runs_ite (by okt []; omega) (by okt [hF0]; omega) (fun h => by simp [hF0] at h) (fun _ => ?_)
    have hs : dstep ρw (gLab E P q d s K) D k = D := by unfold dstep; rw [hDo]
    have hD1 : dfold ρw (gLab E P q d s K) (k + 1) (some [], p0) = D := by rw [dfold_succ, hs]
    refine runs_skip ⟨by simp, ?_, ?_, ⟨c1, c2, c3, c4, c5, c6, c7⟩, hA0⟩
    · obtain ⟨e1, e2, e3⟩ := hD0
      refine ⟨by rw [hD1, e1], by rw [hD1, e2], fun l' hl' => by rw [hD1] at hl'; rw [hDo] at hl'; cases hl'⟩
    · intro hs'; rw [hD1, hDo] at hs'; simp at hs'
  · rw [hDo] at hF0
    simp only [Option.isSome_some, if_true] at hF0
    refine runs_ite (by okt []; omega) (by okt [hF0]; omega) (fun _ => ?_) (fun h => by simp [hF0] at h)
    refine runs_seq ?_
    have hdI0 : (τ.set dI k).reg dI = k := by simp
    refine runs_ite (by okt [d4]; omega) (by okt []; omega) (fun hm => ?_) (fun hm => ?_)
    · -- first index of a pattern block: set up
      set lab := (eLI q d).symm ⟨k, hk⟩ with hlab
      obtain ⟨τ2, cs, hd2, ⟨hcs, hsP, hsM, hAP, har2, hp2⟩, hfr2⟩ :=
        (setP_run E s P Lc aPD aPA aPE lab.1 (τ.set dI k) h12 h13 h23 c1 c2 c3
          (by rw [ePat_lab, hdI0, c4]) (by omega) (by omega) c5 c6 (Nat.pos_of_ne_zero (NeZero.ne P)) hMw hSw
          hAq hBig hdw hw (hbP _) (haP _) hLcw (hbL _) (hbw _)).frame
      refine ⟨τ2, cs, hd2, ?_⟩
      have hnw2 : ∀ y, ¬ (y = rPat ∨ (704 ≤ y ∧ y ≤ 728) ∨ y = dM ∨ y = dT ∨ y = dW ∨ y = sP ∨ y = sM ∨
          y = dAP) → τ2.reg y = (τ.set dI k).reg y := fun y hy => hfr2 y fun hm => hy (wr_setP _ _ _ y hm)
      have hD2 : DInv E ρw (gLab E P q d s K) ocode aOm p0 k τ2 :=
        DInv_congr E ρw _ _ _ _ _ _ _ hp2 (hnw2 _ (by omega)) (har2 _ h01 h02 h03) hD0
      refine (labPart E ρw hρ (σ0 := σ0) l hk hD2 hDo
        (OCR_of (fun y hy => hnw2 y (by omega)) ⟨c1, c2, c3, c4, c5, c6, c7⟩)
        ⟨lab.1, ePat_lab k hk, hsP, hsM, hAP⟩
        (fun b a1 a2 a3 a4 => by rw [har2 b a2 a3 a4, hA0 b a1 a2 a3 a4])
        (by rw [hnw2 _ (by omega), hdI0]) hkw hkA hKw hbP haP hbw).mono ?_
      rintro τ' c ⟨hc, hO⟩
      refine ⟨?_, hO⟩
      simp only [ecost, cc_zero, cc_one]; omega
    · -- inside a block: the parameters are already there
      simp only [evn_rem, evn_r, evn_k, hdI0, c4] at hm
      refine runs_skip ?_
      refine (labPart E ρw hρ (σ0 := σ0) l hk hD0 hDo ⟨c1, c2, c3, c4, c5, c6, c7⟩ ?_ hA0 hdI0 hkw hkA hKw hbP haP
        hbw).mono ?_
      · obtain ⟨pt, h1, h2, h3, h4⟩ := hPI (by rw [hDo]; rfl) (by omega)
        exact ⟨pt, h1, by simp only [St.set_reg]; rw [if_neg (by decide), h2],
          by simp only [St.set_reg]; rw [if_neg (by decide), h3],
          by simp only [St.set_reg]; rw [if_neg (by decide), h4]⟩
      rintro τ' c ⟨hc, hO⟩
      refine ⟨?_, hO⟩
      simp only [ecost, cc_zero, cc_one]; omega

end

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
/-- **The label draws.** `omC` reads exactly the words of `drawFun (eLI q d) (labOf s K)`, raises `dF` iff that
draw succeeds, and then stores `ocode (ω l)` at `aOm[(eLI q d l).val]`. -/
theorem omC_runs {P : ℕ} [NeZero P] {q d : ℕ} (s K Lc aOm aPD aPA aPE : ℕ) (σ : St)
    (h12 : aPD ≠ aPA) (h13 : aPD ≠ aPE) (h23 : aPA ≠ aPE)
    (h01 : aOm ≠ aPD) (h02 : aOm ≠ aPA) (h03 : aOm ≠ aPE)
    (hQ : σ.reg rQ = q) (hD : σ.reg rD = d) (hNn : σ.reg rNn = nn (q := q) (d := d) s)
    (hN : σ.reg dN = nLI q d) (hBr : σ.reg dB = Rmax d * (q * d)) (hPr : σ.reg dP = P)
    (hLr : σ.reg dLc = Lc) (hKr : σ.reg dK = K)
    (hnw : nLI q d < 2 ^ E.w) (hnA : E.A * (nLI q d + 1) ≤ 2 ^ (E.w - 1))
    (hBw : Rmax d * (q * d) < 2 ^ E.w) (hKw : K < 2 ^ E.w) (hLcw : Lc < 2 ^ E.w)
    (hMw : M3 d < 2 ^ E.w)
    (hSw : q * Cc d + 2 ^ 25 * d + 2 ^ 20 * d + 567045 * d + 2 * Cc d < 2 ^ E.w) (hAq : E.A * q ≤ 2 ^ (E.w - 1))
    (hBig : 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) < 2 ^ E.w) (hdw : 2 ^ 25 * d < 2 ^ E.w)
    (hw : 34 ≤ E.w)
    (hbP : ∀ pt : Pat q d, bQ s pt * P < 2 ^ E.w) (haP : ∀ pt : Pat q d, aQ s pt * P < 2 ^ E.w)
    (hbL : ∀ pt : Pat q d, bitsFor (bQ s pt * P) ≤ Lc + 1) (hbw : ∀ pt : Pat q d, bitsFor (bQ s pt * P) < E.w) :
    Runs E (omC aOm aPD aPA aPE) σ fun τ c => c ≤ nLI q d * (q * 203 + 15 * Lc + 23 * K + 1503) + 10 ∧
      τ.pos = (runP (Fast.drawFun (eLI q d) (labOf (w := E.w) (P := P) s K)) ρw σ.pos).2 ∧
      (τ.reg dF = 1 ↔ (runP (Fast.drawFun (eLI q d) (labOf (w := E.w) (P := P) s K)) ρw σ.pos).1.isSome) ∧
      (∀ f, (runP (Fast.drawFun (eLI q d) (labOf (w := E.w) (P := P) s K)) ρw σ.pos).1 = some f →
        ∀ x, τ.arr aOm (eLI q d x).val = ocode (f x)) ∧
      (∀ b, b ≠ aOm → b ≠ aPD → b ≠ aPA → b ≠ aPE → τ.arr b = σ.arr b) := by
  have h1w : (1 : ℕ) < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  obtain ⟨hrun, hall, hget⟩ := runP_drawFun_fold ρw (eLI q d) (labOf (w := E.w) (P := P) s K)
    (gLab E P q d s K) (fun j => by simp only [gLab, dif_pos j.isLt]) σ.pos
  refine runs_asg_seq' E K (by okt [hKr]; omega) (by simp [hKr]) fun σ1 h1K h1f h1a h1p => ?_
  refine runs_asg_seq' E 1 (by okt []; omega) (by simp) fun σ2 h2F h2f h2a h2p => ?_
  have hc2 : ∀ y, y ≠ dF → y ≠ sK → σ2.reg y = σ.reg y := fun y a b => by rw [h2f y a, h1f y b]
  have hN2 : σ2.reg dN = nLI q d := by rw [hc2 _ (by decide) (by decide), hN]
  refine runs_rep (by rw [hN2]; exact hnw) (q * 203 + 15 * Lc + 23 * K + 1500)
    (fun k τ => OI E ρw P q d s K Lc aOm aPD aPA aPE σ.pos σ k τ) ⟨⟨by simp [dfold, h2p, h1p],
      by simp [dfold, h2F], fun l hl i hi => by simp [dfold] at hl; subst hl; simp at hi⟩,
      fun _ h => by simp at h,
      ⟨by rw [hc2 _ (by decide) (by decide), hQ], by rw [hc2 _ (by decide) (by decide), hD],
        by rw [hc2 _ (by decide) (by decide), hNn], by rw [hc2 _ (by decide) (by decide), hBr],
        by rw [hc2 _ (by decide) (by decide), hPr], by rw [hc2 _ (by decide) (by decide), hLr],
        by rw [h2f _ (by decide), h1K]⟩,
      fun b _ _ _ _ => by rw [h2a, h1a]⟩ ?_ ?_
  · intro k hk τ hI
    rw [hN2] at hk
    exact omB_step E ρw hρ h12 h13 h23 h01 h02 h03 hk hI hnw hnA hBw hKw hLcw hMw hSw hAq hBig hdw hw
      hbP haP hbL hbw
  · intro τ c' hc' ⟨⟨hpos, hF, harr⟩, _, _, har⟩
    simp only [hN2] at hc' hpos hF harr ⊢
    have e1 : nLI q d * (q * 203 + 15 * Lc + 23 * K + 1500 + 3) =
        nLI q d * (q * 203 + 15 * Lc + 23 * K + 1503) := by ring
    refine ⟨by simp only [ecost, cc_one]; omega, by simp only [St.set_pos]; rw [hpos, hrun], ?_, ?_, ?_⟩
    · simp only [St.set_reg, show dF ≠ dI from by decide, if_false, hF]
      rw [← hall]; split_ifs with h <;> simp [h]
    · intro f hf x
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (by rw [← hall, hf]; rfl :
        (dfold ρw (gLab E P q d s K) (nLI q d) (some [], σ.pos)).1.isSome)
      have hx := hget f l hf hl x
      rw [List.getElem?_eq_some_iff] at hx
      obtain ⟨hlt, hx⟩ := hx
      simp only [St.set_arr]; rw [harr l hl _ hlt, hx]
    · intro b a1 a2 a3 a4; simp only [St.set_arr]; rw [har b a1 a2 a3 a4]

include hρ in
/-- `omC_runs` as a statement about `den`, with the registers it leaves alone. -/
theorem omC_den {P : ℕ} [NeZero P] {q d : ℕ} (s K Lc aOm aPD aPA aPE : ℕ) (σ : St)
    (h12 : aPD ≠ aPA) (h13 : aPD ≠ aPE) (h23 : aPA ≠ aPE)
    (h01 : aOm ≠ aPD) (h02 : aOm ≠ aPA) (h03 : aOm ≠ aPE)
    (hQ : σ.reg rQ = q) (hD : σ.reg rD = d) (hNn : σ.reg rNn = nn (q := q) (d := d) s)
    (hN : σ.reg dN = nLI q d) (hBr : σ.reg dB = Rmax d * (q * d)) (hPr : σ.reg dP = P)
    (hLr : σ.reg dLc = Lc) (hKr : σ.reg dK = K)
    (hnw : nLI q d < 2 ^ E.w) (hnA : E.A * (nLI q d + 1) ≤ 2 ^ (E.w - 1))
    (hBw : Rmax d * (q * d) < 2 ^ E.w) (hKw : K < 2 ^ E.w) (hLcw : Lc < 2 ^ E.w)
    (hMw : M3 d < 2 ^ E.w)
    (hSw : q * Cc d + 2 ^ 25 * d + 2 ^ 20 * d + 567045 * d + 2 * Cc d < 2 ^ E.w) (hAq : E.A * q ≤ 2 ^ (E.w - 1))
    (hBig : 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) < 2 ^ E.w) (hdw : 2 ^ 25 * d < 2 ^ E.w)
    (hw : 34 ≤ E.w)
    (hbP : ∀ pt : Pat q d, bQ s pt * P < 2 ^ E.w) (haP : ∀ pt : Pat q d, aQ s pt * P < 2 ^ E.w)
    (hbL : ∀ pt : Pat q d, bitsFor (bQ s pt * P) ≤ Lc + 1) (hbw : ∀ pt : Pat q d, bitsFor (bQ s pt * P) < E.w) :
    ∃ τ c, den E (omC aOm aPD aPA aPE) σ = (.ok τ, c) ∧
      c ≤ nLI q d * (q * 203 + 15 * Lc + 23 * K + 1503) + 10 ∧
      τ.pos = (runP (Fast.drawFun (eLI q d) (labOf (w := E.w) (P := P) s K)) ρw σ.pos).2 ∧
      (τ.reg dF = 1 ↔ (runP (Fast.drawFun (eLI q d) (labOf (w := E.w) (P := P) s K)) ρw σ.pos).1.isSome) ∧
      (∀ f, (runP (Fast.drawFun (eLI q d) (labOf (w := E.w) (P := P) s K)) ρw σ.pos).1 = some f →
        ∀ x, τ.arr aOm (eLI q d x).val = ocode (f x)) ∧
      (∀ b, b ≠ aOm → b ≠ aPD → b ≠ aPA → b ≠ aPE → τ.arr b = σ.arr b) ∧
      (∀ y, y < 400 ∨ (406 < y ∧ y < 703) ∨ (728 < y ∧ y < 900) ∨ 910 < y ∨ y = dN ∨ y = dB ∨ y = dLc ∨
        y = dP ∨ y = dK → τ.reg y = σ.reg y) := by
  obtain ⟨τ, c, hd, ⟨h1, h2, h3, h4, h5⟩, hfr⟩ :=
    (omC_runs E ρw hρ s K Lc aOm aPD aPA aPE σ h12 h13 h23 h01 h02 h03 hQ hD hNn hN hBr hPr hLr hKr hnw hnA
      hBw hKw hLcw hMw hSw hAq hBig hdw hw hbP haP hbL hbw).frame
  refine ⟨τ, c, hd, h1, h2, h3, h4, h5, fun y hy => hfr y fun hm => ?_⟩
  simp only [omC, omB, wr, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm
  all_goals first
    | omega
    | (have := wr_setP _ _ _ y hm; omega)
    | (have := wr_labB _ y hm; omega)
    | (simp [wr] at hm)

end
end

end SS.Fast.Impl.HL
