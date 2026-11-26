import Submission.Fast.HL.KeysDig

/-!
# The key lists of the current pattern on the machine

`keysC`: the high keys `HKl` (into `aHK`) and the low keys `LKl` (unsorted, into the scratch array `aSc`), each
capped at `CL + 1` entries (`CL` in `kCL`), with the overflow bit `kOv = 1 ↔ CL < nHi ∨ CL < nLo`; the low count
is also left in register `600` (`oN`, the length input of `sortDD`). Registers 1000–1009.
-/

open Finset SS.Fast.Checksum SS.Fast.Det SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Impl.HL

open ProdM KeysM

scoped notation "kRq" => (1004 : ℕ)
scoped notation "kMH" => (1005 : ℕ)
scoped notation "kML" => (1006 : ℕ)
scoped notation "kOv" => (1007 : ℕ)
scoped notation "kC1" => (1008 : ℕ)
scoped notation "kCL" => (1009 : ℕ)

set_option linter.unusedSectionVars false

variable {P : ℕ} [NeZero P] {q d s : ℕ}

theorem PassH.congrA {E : Env} {pt : Pat q d} {aOm : ℕ} {ω : LI q d → Option (ZMod P)}
    {σ τ : St} (H : PassH E s pt P aOm ω σ) (ha : τ.arr aOm = σ.arr aOm)
    (hr : ∀ y, y = rQ ∨ y = rD ∨ y = rOff ∨ y = rAQ ∨ y = rBQ ∨ y = rPat ∨ y = 514 → τ.reg y = σ.reg y) :
    PassH E s pt P aOm ω τ where
  hq := by rw [hr _ (by simp)]; exact H.hq
  hd := by rw [hr _ (by simp)]; exact H.hd
  hoff := by rw [hr _ (by simp)]; exact H.hoff
  haq := by rw [hr _ (by simp)]; exact H.haq
  hbq := by rw [hr _ (by simp)]; exact H.hbq
  hpat := by rw [hr _ (by simp)]; exact H.hpat
  hp := by rw [hr _ (by simp)]; exact H.hp
  hom := fun l => by rw [ha]; exact H.hom l
  hliw := H.hliw
  hlia := H.hlia
  ha512 := H.ha512
  haqd := H.haqd
  haq' := H.haq'
  hpP := H.hpP
  hbB := H.hbB
  hd2 := H.hd2
  hw34 := H.hw34

/-- The table counts as a function of `j`. -/
def rzf (s : ℕ) (pt : Pat q d) (j : ℕ) : ℕ := if hj : j < q then Rz s pt ⟨j, hj⟩ else 0

section
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)

open Classical in
noncomputable def phi (h j r : ℕ) : Bool :=
  if hj : j < q then decide (∃ hr : r < Rmax d, hiPass b φ ω pt ⟨j, hj⟩ ⟨r, hr⟩ h) else false

open Classical in
noncomputable def plo (l j r : ℕ) : Bool :=
  if hj : j < q then decide (∃ hr : r < Rmax d, loPass b ω pt ⟨j, hj⟩ ⟨r, hr⟩ l) else false

theorem passL_phi (h j : ℕ) (hj : j < q) : passL (phi b φ ω pt h) (rzf s pt) j = KeysM.hiL b φ ω pt h j := by
  simp only [passL, rzf, KeysM.hiL, hj, dif_pos]
  congr 1; funext r; simp only [phi, hj, dif_pos]

theorem passL_plo (l j : ℕ) (hj : j < q) : passL (plo b ω pt l) (rzf s pt) j = loL b ω pt l j := by
  simp only [passL, rzf, loL, hj, dif_pos]
  congr 1; funext r; simp only [plo, hj, dif_pos]

theorem rzf_le (j : ℕ) : rzf s pt j ≤ Rmax d := by
  unfold rzf; split_ifs
  · exact Rz_le' pt _
  · exact Nat.zero_le _

open Classical in
theorem phi_iff (h j r : ℕ) (hj : j < q) (hr : r < Rmax d) :
    phi b φ ω pt h j r = true ↔ hiPass b φ ω pt ⟨j, hj⟩ ⟨r, hr⟩ h := by
  simp [phi, hj, hr]

open Classical in
theorem plo_iff (l j r : ℕ) (hj : j < q) (hr : r < Rmax d) :
    plo b ω pt l j r = true ↔ loPass b ω pt ⟨j, hj⟩ ⟨r, hr⟩ l := by
  simp [plo, hj, hr]

/-- The test's writes. -/
def tW : List ℕ := rM :: pcW

theorem tW_ok : rPj ∉ tW ∧ rPr ∉ tW ∧ kC ∉ tW ∧ kBase ∉ tW ∧ kRzj ∉ tW := by
  simp only [tW, pcW]; decide

theorem kS_tW : kS ∉ tW := by simp only [tW, pcW]; decide

theorem pass_lW (y : ℕ) (hy : y = rQ ∨ y = rD ∨ y = rOff ∨ y = rAQ ∨ y = rBQ ∨ y = rPat ∨ y = 514) :
    y ∉ lW tW := by
  rcases hy with h | h | h | h | h | h | h <;> subst h <;> simp only [lW, tW, pcW] <;> decide

theorem not_tW {y : ℕ} (h : y ∉ tW) : y ∉ pcW ∧ y ≠ rM := by
  simp only [tW, List.mem_cons, not_or] at h; exact ⟨h.2, h.1⟩

theorem not_lW_tW {y : ℕ} (h : y ∉ lW tW) : y ∉ tW := (not_lW h).2.2.2.2.2

set_option maxHeartbeats 4000000 in
open Classical in
theorem hiT_ok {E : Env} (aPhi aB aOm aF aPA aLst aCnt : ℕ) (σ : St) (h : ℕ)
    (H : PassH E s pt P aOm ω σ) (hH : σ.reg rH = h) (hBz : σ.reg rBz = Bz s pt)
    (hHw : h * Bz s pt < 2 ^ E.w) (hBzw : Bz s pt < 2 ^ E.w)
    (hPhi : ∀ (j : Fin q) (i : Fin d), σ.arr aPhi (j.val * d + i.val) = (φ (.inl (j, i))).val)
    (hBa : ∀ (j : Fin q) (i : Fin d), σ.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val)
    (hTF : ArrL aF kFn σ) (hDA : ∀ j : Fin q, σ.arr aPA j.val = (pt j).2.1.val)
    (dPhi : aPhi ≠ aLst ∧ aPhi ≠ aCnt) (dB : aB ≠ aLst ∧ aB ≠ aCnt) (dOm : aOm ≠ aLst ∧ aOm ≠ aCnt)
    (dF : aF ≠ aLst ∧ aF ≠ aCnt) (dPA : aPA ≠ aLst ∧ aPA ≠ aCnt) :
    TestOK E (hiPassC aPhi aB aOm aF aPA) aLst aCnt tW (phi b φ ω pt h) (rzf s pt) q (d * 253 + 340) σ := by
  intro τ fr ar pr j hj r hr hPj hPr
  have hrz : rzf s pt j = Rz s pt ⟨j, hj⟩ := by simp [rzf, hj]
  have hrR : r < Rmax d := lt_of_lt_of_le hr (rzf_le pt j)
  have H' : PassH E s pt P aOm ω τ := H.congrA (ar aOm dOm.1 dOm.2) (fun y hy => fr y (pass_lW y hy))
  refine (hiPassC_run s pt aPhi aB aOm aF aPA b φ ω τ ⟨j, hj⟩ ⟨r, hrR⟩ h H' hPj hPr
    (by rw [fr rH (by simp only [lW, tW, pcW]; decide)]; exact hH)
    (by rw [fr rBz (by simp only [lW, tW, pcW]; decide)]; exact hBz) hHw hBzw
    (fun i => by rw [ar aPhi dPhi.1 dPhi.2]; exact hPhi ⟨j, hj⟩ i)
    (fun i => by rw [ar aB dB.1 dB.2]; exact hBa ⟨j, hj⟩ i)
    (fun i hi => by rw [ar aF dF.1 dF.2]; exact hTF i hi)
    (by rw [ar aPA dPA.1 dPA.2]; exact hDA ⟨j, hj⟩)).mono ?_
  intro τ' c ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, ?_, fun y hy => h3 y (not_tW hy).1 (not_tW hy).2, h4, h5⟩
  rw [h2]
  by_cases hp : hiPass b φ ω pt ⟨j, hj⟩ ⟨r, hrR⟩ h
  · rw [if_pos hp, if_pos ((phi_iff b φ ω pt h j r hj hrR).2 hp)]
  · rw [if_neg hp, if_neg (fun e => hp ((phi_iff b φ ω pt h j r hj hrR).1 e))]

set_option maxHeartbeats 4000000 in
open Classical in
theorem loT_ok {E : Env} (aB aOm aG aPE aLst aCnt : ℕ) (σ : St) (l : ℕ)
    (H : PassH E s pt P aOm ω σ) (hL : σ.reg rLl = l) (hlw : l < 2 ^ E.w)
    (hBa : ∀ (j : Fin q) (i : Fin d), σ.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val)
    (hTG : ArrL aG kGn σ) (hDE : ∀ j : Fin q, σ.arr aPE j.val = (pt j).2.2.val)
    (dB : aB ≠ aLst ∧ aB ≠ aCnt) (dOm : aOm ≠ aLst ∧ aOm ≠ aCnt)
    (dG : aG ≠ aLst ∧ aG ≠ aCnt) (dPE : aPE ≠ aLst ∧ aPE ≠ aCnt) :
    TestOK E (loPassC aB aOm aG aPE) aLst aCnt tW (plo b ω pt l) (rzf s pt) q (d * 253 + 340) σ := by
  intro τ fr ar pr j hj r hr hPj hPr
  have hrR : r < Rmax d := lt_of_lt_of_le hr (rzf_le pt j)
  have H' : PassH E s pt P aOm ω τ := H.congrA (ar aOm dOm.1 dOm.2) (fun y hy => fr y (pass_lW y hy))
  refine (loPassC_run s pt aB aOm aG aPE b ω τ ⟨j, hj⟩ ⟨r, hrR⟩ l H' hPj hPr
    (by rw [fr rLl (by simp only [lW, tW, pcW]; decide)]; exact hL) hlw
    (fun i => by rw [ar aB dB.1 dB.2]; exact hBa ⟨j, hj⟩ i)
    (fun i hi => by rw [ar aG dG.1 dG.2]; exact hTG i hi)
    (by rw [ar aPE dPE.1 dPE.2]; exact hDE ⟨j, hj⟩)).mono ?_
  intro τ' c ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, ?_, fun y hy => h3 y (not_tW hy).1 (not_tW hy).2, h4, h5⟩
  rw [h2]
  by_cases hp : loPass b ω pt ⟨j, hj⟩ ⟨r, hrR⟩ l
  · rw [if_pos hp, if_pos ((plo_iff b ω pt l j r hj hrR).2 hp)]
  · rw [if_neg hp, if_neg (fun e => hp ((plo_iff b ω pt l j r hj hrR).1 e))]

end

/-- The machine program. -/
def keysC (aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc : ℕ) : Cm :=
  .seq (.asg kS (.bin .shl (.k 1) (.bin .mul (.k 2) (.r rD))))
  (.seq (.asg kRq (.bin .shl (.k 1) (.bin .mul (.bin .mul (.k 2) (.r rD)) (.r rQ))))
  (.seq (.asg gQ (.r rQ)) (.seq (.asg gS (.r kS)) (.seq (.asg gR (.r kS)) (.seq (.asg gCap (.r kCL))
  (.seq (.asg gW (.k 1)) (.seq (.asg gM0 (.k 0))
  (.seq (digC (listsC (hiPassC aPhi aB aOm aF aPA) aLst aCnt aRZ) (.bin .mul (.r rH) (.r kRq)) aCnt aLst aHK rH rHc)
  (.seq (.asg kMH (.r gM0))
  (.seq (.asg gW (.r rBz)) (.seq (.asg gM0 (.k 0))
  (.seq (digC (listsC (loPassC aB aOm aG aPE) aLst aCnt aRZ) (.r rLl) aCnt aLst aSc rLl rBz)
  (.seq (.asg kML (.r gM0))
  (.seq (.asg 600 (.r kML))
  (.seq (.asg kOv (.k 0))
  (.seq (.ite (.r kCL) (.r kMH) (.asg kOv (.k 1)) .skip)
  (.seq (.ite (.r kCL) (.r kML) (.asg kOv (.k 1)) .skip) .skip)))))))))))))))))

/-- The registers `keysC` may write. -/
def kW : List ℕ := [600, kS, kRq, kMH, kML, kOv, rH, rLl] ++ lW tW ++ List.range' 800 18

/-- The inputs of `keysC`: the pattern's parameters, its tables and the word bounds. -/
structure KeysH (E : Env) (s : ℕ) (pt : Pat q d) (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P))
    (aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL : ℕ) (σ : St) : Prop where
  pass : PassH E s pt P aOm ω σ
  hBz : σ.reg rBz = Bz s pt
  hHc : σ.reg rHc = Hc P (Bz s pt)
  hCL : σ.reg kCL = CL
  hPhi : ∀ (j : Fin q) (i : Fin d), σ.arr aPhi (j.val * d + i.val) = (φ (.inl (j, i))).val
  hBa : ∀ (j : Fin q) (i : Fin d), σ.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val
  hTF : ArrL aF kFn σ
  hTG : ArrL aG kGn σ
  hDA : ∀ j : Fin q, σ.arr aPA j.val = (pt j).2.1.val
  hDE : ∀ j : Fin q, σ.arr aPE j.val = (pt j).2.2.val
  hRZ : ∀ j : Fin q, σ.arr aRZ j.val = Rz s pt j
  dPhi : aPhi ≠ aLst ∧ aPhi ≠ aCnt ∧ aPhi ≠ aHK ∧ aPhi ≠ aSc
  dB : aB ≠ aLst ∧ aB ≠ aCnt ∧ aB ≠ aHK ∧ aB ≠ aSc
  dOm : aOm ≠ aLst ∧ aOm ≠ aCnt ∧ aOm ≠ aHK ∧ aOm ≠ aSc
  dF : aF ≠ aLst ∧ aF ≠ aCnt ∧ aF ≠ aHK ∧ aF ≠ aSc
  dG : aG ≠ aLst ∧ aG ≠ aCnt ∧ aG ≠ aHK ∧ aG ≠ aSc
  dPA : aPA ≠ aLst ∧ aPA ≠ aCnt ∧ aPA ≠ aHK ∧ aPA ≠ aSc
  dPE : aPE ≠ aLst ∧ aPE ≠ aCnt ∧ aPE ≠ aHK ∧ aPE ≠ aSc
  dRZ : aRZ ≠ aLst ∧ aRZ ≠ aCnt ∧ aRZ ≠ aHK ∧ aRZ ≠ aSc
  dO : aLst ≠ aCnt ∧ aHK ≠ aCnt ∧ aHK ≠ aLst ∧ aSc ≠ aCnt ∧ aSc ≠ aLst ∧ aHK ≠ aSc
  hw1 : (q + 1) * (Rmax d + 1) < 2 ^ E.w
  hA0 : 1 ≤ E.A
  hA1 : E.A * (q * (Rmax d + 1) + 1) ≤ 2 ^ (E.w - 1)
  hCw : (CL + 1) * (Rmax d + 1) < 2 ^ E.w
  hCA : E.A * (CL + 1) ≤ 2 ^ (E.w - 1)
  hHB : Hc P (Bz s pt) * Bz s pt < 2 ^ E.w
  hHR : Hc P (Bz s pt) * Rmax d ^ q < 2 ^ E.w
  hBR : Bz s pt * Rmax d ^ q < 2 ^ E.w

theorem pass_small (y : ℕ) (hy : y = rQ ∨ y = rD ∨ y = rOff ∨ y = rAQ ∨ y = rBQ ∨ y = rPat ∨ y = 514) :
    y < 732 := by
  rcases hy with h | h | h | h | h | h | h <;> subst h <;> decide

theorem KeysH.congr {E : Env} {pt : Pat q d} {b φ : Co q d s → ZMod P} {ω : LI q d → Option (ZMod P)}
    {aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL : ℕ} {σ τ : St}
    (K : KeysH E s pt b φ ω aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL σ)
    (ha : ∀ a, a ≠ aLst → a ≠ aCnt → a ≠ aHK → a ≠ aSc → τ.arr a = σ.arr a)
    (hr : ∀ y, y < 734 ∨ y = kCL → τ.reg y = σ.reg y) :
    KeysH E s pt b φ ω aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL τ where
  pass := K.pass.congrA (ha _ K.dOm.1 K.dOm.2.1 K.dOm.2.2.1 K.dOm.2.2.2)
    (fun y hy => hr y (Or.inl (by have := pass_small y hy; omega)))
  hBz := by rw [hr _ (by decide)]; exact K.hBz
  hHc := by rw [hr _ (by decide)]; exact K.hHc
  hCL := by rw [hr _ (by decide)]; exact K.hCL
  hPhi := fun j i => by rw [ha _ K.dPhi.1 K.dPhi.2.1 K.dPhi.2.2.1 K.dPhi.2.2.2]; exact K.hPhi j i
  hBa := fun j i => by rw [ha _ K.dB.1 K.dB.2.1 K.dB.2.2.1 K.dB.2.2.2]; exact K.hBa j i
  hTF := fun i hi => by rw [ha _ K.dF.1 K.dF.2.1 K.dF.2.2.1 K.dF.2.2.2]; exact K.hTF i hi
  hTG := fun i hi => by rw [ha _ K.dG.1 K.dG.2.1 K.dG.2.2.1 K.dG.2.2.2]; exact K.hTG i hi
  hDA := fun j => by rw [ha _ K.dPA.1 K.dPA.2.1 K.dPA.2.2.1 K.dPA.2.2.2]; exact K.hDA j
  hDE := fun j => by rw [ha _ K.dPE.1 K.dPE.2.1 K.dPE.2.2.1 K.dPE.2.2.2]; exact K.hDE j
  hRZ := fun j => by rw [ha _ K.dRZ.1 K.dRZ.2.1 K.dRZ.2.2.1 K.dRZ.2.2.2]; exact K.hRZ j
  dPhi := K.dPhi
  dB := K.dB
  dOm := K.dOm
  dF := K.dF
  dG := K.dG
  dPA := K.dPA
  dPE := K.dPE
  dRZ := K.dRZ
  dO := K.dO
  hw1 := K.hw1
  hA0 := K.hA0
  hA1 := K.hA1
  hCw := K.hCw
  hCA := K.hCA
  hHB := K.hHB
  hHR := K.hHR
  hBR := K.hBR

theorem keyAt_lt (L : ℕ → List ℕ) (hL : ∀ j < q, ∀ x ∈ L j, x < Rmax d) (i : ℕ) (hi : i < pre L q) :
    keyAt (Rmax d) L q i < Rmax d ^ q :=
  pk_lt (q := q) (d := d) L hL _ (List.mem_of_getElem? (pk_get _ _ _ _ hi))

theorem lWtW_hi (y : ℕ) (h1 : 800 ≤ y) (h2 : y ≤ 817) : y ∉ lW tW := by
  intro h; simp only [lW, tW, pcW, List.mem_cons, List.not_mem_nil, or_false] at h; omega

section
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)

set_option maxHeartbeats 8000000 in
/-- **The high keys.** -/
theorem hiDig_run {E : Env} (aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL : ℕ) (σ1 : St)
    (K : KeysH E s pt b φ ω aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL σ1)
    (sS : σ1.reg kS = Rmax d) (sRq : σ1.reg kRq = Rmax d ^ q) (sQ : σ1.reg gQ = q) (sGS : σ1.reg gS = Rmax d)
    (sGR : σ1.reg gR = Rmax d) (sW : σ1.reg gW = 1) (sCap : σ1.reg gCap = CL) (sM : σ1.reg gM0 = 0) :
    Runs E (digC (listsC (hiPassC aPhi aB aOm aF aPA) aLst aCnt aRZ) (.bin .mul (.r rH) (.r kRq)) aCnt aLst aHK
      rH rHc) σ1 fun τ c =>
      c ≤ Hc P (Bz s pt) * (q * (Rmax d * (d * 253 + 363) + 23) + 40 * q + 50) + 40 * (q + 1) * (CL + 1) + 3 ∧
      τ.reg gM0 = min (nHi b φ ω pt) (CL + 1) ∧
      (∀ i < min (nHi b φ ω pt) (CL + 1), τ.arr aHK i = (HKl b φ ω pt).getD i 0) ∧
      (∀ y, dF (lW tW) rH y → τ.reg y = σ1.reg y) ∧
      (∀ a, a ≠ aLst → a ≠ aCnt → a ≠ aHK → τ.arr a = σ1.arr a) ∧ τ.pos = σ1.pos := by
  have H := K.pass
  have hw34 := H.hw34
  have hRw : Rmax d < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) K.hw1
  have hRq1 : 1 ≤ Rmax d ^ q := Nat.one_le_pow _ _ (by unfold Rmax; positivity)
  have hBz1 : 1 ≤ Bz s pt := Nat.one_le_two_pow
  have hBzw : Bz s pt < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hRq1) K.hBR
  have hHcw : Hc P (Bz s pt) < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hRq1) K.hHR
  have h1w : 1 < 2 ^ E.w := lt_of_le_of_lt hBz1 hBzw
  have hRqw : Rmax d ^ q < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hBz1) K.hBR
  have hHR := K.hHR
  have eT : Tpre q (Rmax d) 1 (fun h => h * Rmax d ^ q) (KeysM.hiL b φ ω pt) (Hc P (Bz s pt)) = HKl b φ ω pt :=
    rfl
  refine (digC_run (listsC (hiPassC aPhi aB aOm aF aPA) aLst aCnt aRZ) (.bin .mul (.r rH) (.r kRq)) aCnt aLst aHK
    rH rHc (lW tW) (KeysM.hiL b φ ω pt) (fun h => h * Rmax d ^ q) σ1 (Hc P (Bz s pt)) q (Rmax d) (Rmax d) 1 CL
    (q * (Rmax d * (d * 253 + 363) + 23) + 3) 4 K.hHc hHcw sQ sGS sGR sW sCap sM
    (fun y h1 h2 => lWtW_hi y h1 h2) (by simp only [lW, tW, pcW]; decide) (Or.inl (by decide))
    ?_ ?_ (by simp [ecost]) ?_ ?_ ?_ (by omega) hRw h1w K.dO.2.1 K.dO.2.2.1 K.hCw K.hA0 K.hA1 K.hCA).mono ?_
  · -- the lists
    intro τ h hh hτ fr ar pr
    have ta : ∀ a, a ≠ aLst → a ≠ aCnt → a ≠ aHK → τ.arr a = σ1.arr a := ar
    have tr : ∀ y, y < 740 → τ.reg y = σ1.reg y := fun y hy =>
      fr y ⟨fun h => by simp only [lW, tW, pcW, List.mem_cons, List.not_mem_nil, or_false] at h; omega,
        by omega, by omega⟩
    have H' : PassH E s pt P aOm ω τ := H.congrA (ta aOm K.dOm.1 K.dOm.2.1 K.dOm.2.2.1)
      (fun y hy => tr y (by have := pass_small y hy; omega))
    have hHw : h * Bz s pt < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ hh.le) K.hHB
    refine (listsC_run (hiPassC aPhi aB aOm aF aPA) aLst aCnt aRZ tW (phi b φ ω pt h) (rzf s pt) q (Rmax d)
      (d * 253 + 340) τ
      (hiT_ok b φ ω pt aPhi aB aOm aF aPA aLst aCnt τ h H' hτ (by rw [tr _ (by decide)]; exact K.hBz) hHw hBzw
        (fun j i => by rw [ta aPhi K.dPhi.1 K.dPhi.2.1 K.dPhi.2.2.1]; exact K.hPhi j i)
        (fun j i => by rw [ta aB K.dB.1 K.dB.2.1 K.dB.2.2.1]; exact K.hBa j i)
        (fun i hi => by rw [ta aF K.dF.1 K.dF.2.1 K.dF.2.2.1]; exact K.hTF i hi)
        (fun j => by rw [ta aPA K.dPA.1 K.dPA.2.1 K.dPA.2.2.1]; exact K.hDA j)
        ⟨K.dPhi.1, K.dPhi.2.1⟩ ⟨K.dB.1, K.dB.2.1⟩ ⟨K.dOm.1, K.dOm.2.1⟩ ⟨K.dF.1, K.dF.2.1⟩
        ⟨K.dPA.1, K.dPA.2.1⟩)
      tW_ok kS_tW H'.hq
      (by rw [fr kS ⟨by simp only [lW, tW, pcW]; decide, by decide, by decide⟩]; exact sS)
      (fun j hj => by
        rw [ta aRZ K.dRZ.1 K.dRZ.2.1 K.dRZ.2.2.1]; simp only [rzf, hj, dif_pos]; exact K.hRZ ⟨j, hj⟩)
      (fun j _ => rzf_le pt j) K.hw1 K.hA1 K.dO.1 K.dRZ.1 K.dRZ.2.1).mono ?_
    intro τ' c ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨by rw [show d * 253 + 340 + 23 = d * 253 + 363 by ring] at h1; exact h1,
      fun j hj => by rw [h2 j hj, passL_phi b φ ω pt h j hj],
      fun j hj => by rw [← passL_phi b φ ω pt h j hj]; exact h3 j hj, h4, h5, h6⟩
  · -- the key offset
    intro τ h hh hτ fr
    have tRq : τ.reg kRq = Rmax d ^ q := by
      rw [fr kRq ⟨by simp only [lW, tW, pcW]; decide, by decide, by decide⟩]; exact sRq
    have : h * Rmax d ^ q < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ hh.le) K.hHR
    refine ⟨by okt [hτ, tRq]; omega, by okt [hτ, tRq]⟩
  · intro h hh j hj
    rw [← passL_phi b φ ω pt h j hj]; exact le_trans (length_filter_range_le _ _) (rzf_le pt j)
  · intro h hh i hi
    have hk := keyAt_lt (KeysM.hiL b φ ω pt h) (fun j hj => (hiL_ok b φ ω pt h j hj).2) i hi
    have := Nat.mul_le_mul_right (Rmax d ^ q) (Nat.succ_le_of_lt hh)
    rw [Nat.succ_mul] at this; omega
  · intro h hh
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hh.le) K.hHR
  · intro τ c ⟨h1, h2, h3, h4, h5, h6⟩
    rw [eT, length_HKl] at h2 h3
    refine ⟨?_, h2, h3, h4, h5, h6⟩
    rw [show q * (Rmax d * (d * 253 + 363) + 23) + 3 + 4 + 40 * (q + 1) + 3 =
      q * (Rmax d * (d * 253 + 363) + 23) + 40 * q + 50 by ring] at h1
    exact h1

set_option maxHeartbeats 8000000 in
/-- **The low keys** (unsorted). -/
theorem loDig_run {E : Env} (aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL : ℕ) (σ2 : St)
    (K : KeysH E s pt b φ ω aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL σ2)
    (sS : σ2.reg kS = Rmax d) (sQ : σ2.reg gQ = q) (sGS : σ2.reg gS = Rmax d)
    (sGR : σ2.reg gR = Rmax d) (sW : σ2.reg gW = Bz s pt) (sCap : σ2.reg gCap = CL) (sM : σ2.reg gM0 = 0) :
    Runs E (digC (listsC (loPassC aB aOm aG aPE) aLst aCnt aRZ) (.r rLl) aCnt aLst aSc rLl rBz) σ2 fun τ c =>
      c ≤ Bz s pt * (q * (Rmax d * (d * 253 + 363) + 23) + 40 * q + 50) + 40 * (q + 1) * (CL + 1) + 3 ∧
      τ.reg gM0 = min (nLo b ω pt) (CL + 1) ∧
      (∀ i < min (nLo b ω pt) (CL + 1), τ.arr aSc i = (LKl b ω pt).getD i 0) ∧
      (∀ y, dF (lW tW) rLl y → τ.reg y = σ2.reg y) ∧
      (∀ a, a ≠ aLst → a ≠ aCnt → a ≠ aSc → τ.arr a = σ2.arr a) ∧ τ.pos = σ2.pos := by
  have H := K.pass
  have hw34 := H.hw34
  have hRw : Rmax d < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) K.hw1
  have hRq1 : 1 ≤ Rmax d ^ q := Nat.one_le_pow _ _ (by unfold Rmax; positivity)
  have hBz1 : 1 ≤ Bz s pt := Nat.one_le_two_pow
  have hBzw : Bz s pt < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hRq1) K.hBR
  have h1w : 1 < 2 ^ E.w := lt_of_le_of_lt hBz1 hBzw
  have hBR := K.hBR
  have eT : Tpre q (Rmax d) (Bz s pt) (fun l => l) (loL b ω pt) (Bz s pt) = LKl b ω pt := rfl
  refine (digC_run (listsC (loPassC aB aOm aG aPE) aLst aCnt aRZ) (.r rLl) aCnt aLst aSc
    rLl rBz (lW tW) (loL b ω pt) (fun l => l) σ2 (Bz s pt) q (Rmax d) (Rmax d) (Bz s pt) CL
    (q * (Rmax d * (d * 253 + 363) + 23) + 3) 4 K.hBz hBzw sQ sGS sGR sW sCap sM
    (fun y h1 h2 => lWtW_hi y h1 h2) (by simp only [lW, tW, pcW]; decide) (Or.inl (by decide))
    ?_ ?_ (by simp [ecost]) ?_ ?_ ?_ (by omega) hRw hBzw K.dO.2.2.2.1 K.dO.2.2.2.2.1 K.hCw K.hA0 K.hA1
    K.hCA).mono ?_
  · -- the lists
    intro τ l hl hτ fr ar pr
    have ta : ∀ a, a ≠ aLst → a ≠ aCnt → a ≠ aSc → τ.arr a = σ2.arr a := ar
    have tr : ∀ y, y < 740 → τ.reg y = σ2.reg y := fun y hy =>
      fr y ⟨fun h => by simp only [lW, tW, pcW, List.mem_cons, List.not_mem_nil, or_false] at h; omega,
        by omega, by omega⟩
    have H' : PassH E s pt P aOm ω τ := H.congrA (ta aOm K.dOm.1 K.dOm.2.1 K.dOm.2.2.2)
      (fun y hy => tr y (by have := pass_small y hy; omega))
    refine (listsC_run (loPassC aB aOm aG aPE) aLst aCnt aRZ tW (plo b ω pt l) (rzf s pt) q (Rmax d)
      (d * 253 + 340) τ
      (loT_ok b ω pt aB aOm aG aPE aLst aCnt τ l H' hτ (by omega)
        (fun j i => by rw [ta aB K.dB.1 K.dB.2.1 K.dB.2.2.2]; exact K.hBa j i)
        (fun i hi => by rw [ta aG K.dG.1 K.dG.2.1 K.dG.2.2.2]; exact K.hTG i hi)
        (fun j => by rw [ta aPE K.dPE.1 K.dPE.2.1 K.dPE.2.2.2]; exact K.hDE j)
        ⟨K.dB.1, K.dB.2.1⟩ ⟨K.dOm.1, K.dOm.2.1⟩ ⟨K.dG.1, K.dG.2.1⟩ ⟨K.dPE.1, K.dPE.2.1⟩)
      tW_ok kS_tW H'.hq
      (by rw [fr kS ⟨by simp only [lW, tW, pcW]; decide, by decide, by decide⟩]; exact sS)
      (fun j hj => by
        rw [ta aRZ K.dRZ.1 K.dRZ.2.1 K.dRZ.2.2.2]; simp only [rzf, hj, dif_pos]; exact K.hRZ ⟨j, hj⟩)
      (fun j _ => rzf_le pt j) K.hw1 K.hA1 K.dO.1 K.dRZ.1 K.dRZ.2.1).mono ?_
    intro τ' c ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨by rw [show d * 253 + 340 + 23 = d * 253 + 363 by ring] at h1; exact h1,
      fun j hj => by rw [h2 j hj, passL_plo b ω pt l j hj],
      fun j hj => by rw [← passL_plo b ω pt l j hj]; exact h3 j hj, h4, h5, h6⟩
  · -- the key offset
    intro τ l hl hτ fr
    refine ⟨by okt [hτ]; omega, by okt [hτ]⟩
  · intro l hl j hj
    rw [← passL_plo b ω pt l j hj]; exact le_trans (length_filter_range_le _ _) (rzf_le pt j)
  · intro l hl i hi
    have hk := keyAt_lt (loL b ω pt l) (fun j hj => (loL_ok b ω pt l j hj).2) i hi
    have := Nat.mul_le_mul_left (Bz s pt) (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at this; omega
  · intro l hl; omega
  · intro τ c ⟨h1, h2, h3, h4, h5, h6⟩
    rw [eT, length_LKl] at h2 h3
    refine ⟨?_, h2, h3, h4, h5, h6⟩
    rw [show q * (Rmax d * (d * 253 + 363) + 23) + 3 + 4 + 40 * (q + 1) + 3 =
      q * (Rmax d * (d * 253 + 363) + 23) + 40 * q + 50 by ring] at h1
    exact h1

theorem not_kW {y : ℕ} (h : y ∉ kW) : y ∉ lW tW ∧ y ≠ 600 ∧ y ≠ kS ∧ y ≠ kRq ∧ y ≠ kMH ∧ y ≠ kML ∧ y ≠ kOv ∧
    y ≠ rH ∧ y ≠ rLl ∧ (y < 800 ∨ 817 < y) := by
  simp only [kW, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil, or_false, not_or] at h
  refine ⟨h.1.2, h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1, h.1.1.2.2.2.2.1, h.1.1.2.2.2.2.2.1,
    h.1.1.2.2.2.2.2.2.1, h.1.1.2.2.2.2.2.2.2, by have := h.2; omega⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
/-- **The key lists and the overflow bit.** -/
theorem keysC_run {E : Env} (aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL : ℕ) (σ : St)
    (K : KeysH E s pt b φ ω aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL σ) :
    Runs E (keysC aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc) σ fun τ c =>
      c ≤ (Hc P (Bz s pt) + Bz s pt) * (q * (Rmax d * (d * 253 + 363) + 23) + 40 * q + 50) +
        80 * (q + 1) * (CL + 1) + 300 ∧
      τ.reg kOv = (if CL < nHi b φ ω pt ∨ CL < nLo b ω pt then 1 else 0) ∧
      τ.reg kMH = min (nHi b φ ω pt) (CL + 1) ∧ τ.reg kML = min (nLo b ω pt) (CL + 1) ∧
      τ.reg 600 = min (nLo b ω pt) (CL + 1) ∧
      (∀ i < min (nHi b φ ω pt) (CL + 1), τ.arr aHK i = (HKl b φ ω pt).getD i 0) ∧
      (∀ i < min (nLo b ω pt) (CL + 1), τ.arr aSc i = (LKl b ω pt).getD i 0) ∧
      (∀ y, y ∉ kW → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aLst → a ≠ aCnt → a ≠ aHK → a ≠ aSc → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  have H := K.pass
  have hd := H.hd
  have hq := H.hq
  have hCLr := K.hCL
  have hRw : Rmax d < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) K.hw1
  have hRq1 : 1 ≤ Rmax d ^ q := Nat.one_le_pow _ _ (by unfold Rmax; positivity)
  have hBz1 : 1 ≤ Bz s pt := Nat.one_le_two_pow
  have hRqw : Rmax d ^ q < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hBz1) K.hBR
  have hBzw : Bz s pt < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hRq1) K.hBR
  have hCLw : CL < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) K.hCw
  have hqw : q < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) K.hw1
  have e1 : (2 : ℕ) ^ (2 * d) = Rmax d := rfl
  have e2 : (2 : ℕ) ^ (2 * d * q) = Rmax d ^ q := by rw [Rmax, ← pow_mul]
  have b1 : (2 : ℕ) ^ (2 * d) < 2 ^ E.w := hRw
  have b2 : (2 : ℕ) ^ (2 * d * q) < 2 ^ E.w := by rw [e2]; exact hRqw
  have b3' : 2 * d < 2 ^ (2 * d) := Nat.lt_two_pow_self
  have b4' : 2 * d * q < 2 ^ (2 * d * q) := Nat.lt_two_pow_self
  have b3 : 2 * d < 2 ^ E.w := lt_trans b3' b1
  have b4 : 2 * d * q < 2 ^ E.w := lt_trans b4' b2
  have b5 : d < 2 ^ E.w := by omega
  have b6 : (2 : ℕ) < 2 ^ E.w :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) H.hw34)
  unfold keysC
  refine runs_asg_seq (by okt [hd]; bnd) ?_
  refine runs_asg_seq (by okt [hd, hq]; bnd) ?_
  refine runs_asg_seq (by okt [hq]; bnd) ?_
  refine runs_asg_seq (by okt [hd]; bnd) ?_
  refine runs_asg_seq (by okt [hd]; bnd) ?_
  refine runs_asg_seq (by okt [hCLr]; bnd) ?_
  refine runs_asg_seq (by okt []; bnd) ?_
  refine runs_asg_seq (by okt []; bnd) ?_
  refine runs_gen fun σ1 hσ1 => ?_
  have s1S : σ1.reg kS = Rmax d := by rw [← hσ1]; simp [hd, e1]
  have s1Rq : σ1.reg kRq = Rmax d ^ q := by rw [← hσ1]; simp [hd, hq, e2]
  have s1Q : σ1.reg gQ = q := by rw [← hσ1]; simp [hq]
  have s1GS : σ1.reg gS = Rmax d := by rw [← hσ1]; simp [hd, e1]
  have s1GR : σ1.reg gR = Rmax d := by rw [← hσ1]; simp [hd, e1]
  have s1W : σ1.reg gW = 1 := by rw [← hσ1]; simp
  have s1C : σ1.reg gCap = CL := by rw [← hσ1]; simp [hCLr]
  have s1M : σ1.reg gM0 = 0 := by rw [← hσ1]; simp
  have f1 : ∀ y, (y < 800 ∨ (817 < y ∧ y ≠ kS ∧ y ≠ kRq)) → σ1.reg y = σ.reg y := fun y hy => by
    rw [← hσ1]; simp only [St.set_reg]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have a1 : σ1.arr = σ.arr := by rw [← hσ1]; rfl
  have p1 : σ1.pos = σ.pos := by rw [← hσ1]; rfl
  clear hσ1
  have K1 := K.congr (σ := σ) (τ := σ1) (fun a _ _ _ _ => by rw [a1])
    (fun y hy => f1 y (by rcases hy with h | h <;> [left; right] <;> omega))
  refine runs_seq ((hiDig_run b φ ω pt aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL σ1 K1 s1S s1Rq s1Q
    s1GS s1GR s1W s1C s1M).mono ?_)
  intro τH cH ⟨hcH, hmH, heH, hfH, haH, hpH⟩
  have tH : ∀ y, y < 740 ∨ y = 805 ∨ (817 < y ∧ y ∉ lW tW) → τH.reg y = σ1.reg y := fun y hy =>
    hfH y ⟨by
      rcases hy with h | h | h
      · intro hm; simp only [lW, tW, pcW, List.mem_cons, List.not_mem_nil, or_false] at hm; omega
      · subst h; simp only [lW, tW, pcW]; decide
      · exact h.2, by omega, by omega⟩
  have kS_l : kS ∉ lW tW := by simp only [lW, tW, pcW]; decide
  have hC1w : CL + 1 < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) K.hCw
  have mHw : min (nHi b φ ω pt) (CL + 1) < 2 ^ E.w := lt_of_le_of_lt (min_le_right _ _) hC1w
  have mLw : min (nLo b ω pt) (CL + 1) < 2 ^ E.w := lt_of_le_of_lt (min_le_right _ _) hC1w
  have tBz : τH.reg rBz = Bz s pt := by rw [tH rBz (by omega), K1.hBz]
  have tS : τH.reg kS = Rmax d := by rw [tH kS (Or.inr (Or.inr ⟨by decide, kS_l⟩)), s1S]
  have tQ : τH.reg gQ = q := by rw [hfH gQ ⟨lWtW_hi _ (by decide) (by decide), by decide, by decide⟩, s1Q]
  have tGS : τH.reg gS = Rmax d := by
    rw [hfH gS ⟨lWtW_hi _ (by decide) (by decide), by decide, by decide⟩, s1GS]
  have tGR : τH.reg gR = Rmax d := by
    rw [hfH gR ⟨lWtW_hi _ (by decide) (by decide), by decide, by decide⟩, s1GR]
  have tC : τH.reg gCap = CL := by rw [tH gCap (Or.inr (Or.inl rfl)), s1C]
  refine runs_asg_seq (by okt [hmH]; exact mHw) ?_
  refine runs_asg_seq (by okt [tBz]; exact hBzw) ?_
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_gen fun σ2 hσ2 => ?_
  have s2S : σ2.reg kS = Rmax d := by rw [← hσ2]; simp [tS]
  have s2Q : σ2.reg gQ = q := by rw [← hσ2]; simp [tQ]
  have s2GS : σ2.reg gS = Rmax d := by rw [← hσ2]; simp [tGS]
  have s2GR : σ2.reg gR = Rmax d := by rw [← hσ2]; simp [tGR]
  have s2C : σ2.reg gCap = CL := by rw [← hσ2]; simp [tC]
  have s2W : σ2.reg gW = Bz s pt := by rw [← hσ2]; simp [tBz]
  have s2M : σ2.reg gM0 = 0 := by rw [← hσ2]; simp
  have s2MH : σ2.reg kMH = min (nHi b φ ω pt) (CL + 1) := by rw [← hσ2]; simp [hmH]
  have f2 : ∀ y, y < 740 ∨ (817 < y ∧ y ∉ lW tW ∧ y ≠ kMH) → σ2.reg y = σ1.reg y := fun y hy => by
    have h1 : y ≠ 806 := by omega
    have h2 : y ≠ 803 := by omega
    have h3 : y ≠ 1005 := by rcases hy with h | h <;> [omega; exact h.2.2]
    have h4 : τH.reg y = σ1.reg y := by
      rcases hy with h | h
      · exact tH y (Or.inl h)
      · exact tH y (Or.inr (Or.inr ⟨h.1, h.2.1⟩))
    rw [← hσ2]; simp only [St.set_reg, if_neg h1, if_neg h2, if_neg h3]; exact h4
  have a2 : ∀ a, a ≠ aLst → a ≠ aCnt → a ≠ aHK → σ2.arr a = σ1.arr a := fun a h1 h2 h3 => by
    rw [← hσ2]; exact haH a h1 h2 h3
  have p2 : σ2.pos = σ.pos := by rw [← hσ2]; simp [hpH, p1]
  have a2' : ∀ i, σ2.arr aHK i = τH.arr aHK i := fun i => by rw [← hσ2]; rfl
  have r2 : ∀ y, y ≠ 806 → y ≠ 803 → y ≠ 1005 → σ2.reg y = τH.reg y := fun y h1 h2 h3 => by
    rw [← hσ2]; simp only [St.set_reg, if_neg h1, if_neg h2, if_neg h3]
  clear hσ2
  have K2 := K1.congr (σ := σ1) (τ := σ2) (fun a h1 h2 h3 _ => a2 a h1 h2 h3)
    (fun y hy => f2 y (by
      rcases hy with h | h
      · left; omega
      · subst h; right; exact ⟨by decide, by simp only [lW, tW, pcW]; decide, by decide⟩))
  refine runs_seq ((loDig_run b φ ω pt aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL σ2 K2 s2S s2Q
    s2GS s2GR s2W s2C s2M).mono ?_)
  intro τL cL ⟨hcL, hmL, heL, hfL, haL, hpL⟩
  have tL : ∀ y, y < 740 ∨ (817 < y ∧ y ∉ lW tW) → τL.reg y = σ2.reg y := fun y hy =>
    hfL y ⟨by
      rcases hy with h | h
      · intro hm; simp only [lW, tW, pcW, List.mem_cons, List.not_mem_nil, or_false] at hm; omega
      · exact h.2, by omega, by omega⟩
  have tMH : τL.reg kMH = min (nHi b φ ω pt) (CL + 1) := by
    rw [tL kMH (Or.inr ⟨by decide, by simp only [lW, tW, pcW]; decide⟩), s2MH]
  have tCL : τL.reg kCL = CL := by
    rw [tL kCL (Or.inr ⟨by decide, by simp only [lW, tW, pcW]; decide⟩), K2.hCL]
  refine runs_asg_seq (by okt [hmL]; exact mLw) ?_
  refine runs_asg_seq (by okt [hmL]; exact mLw) ?_
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_iteA_seq (by okt [tCL]; omega) (by okt [tMH]; exact mHw) (fun _ => by okt []; omega) ?_
  refine runs_iteA_seq (by okt [tCL]; omega) (by okt [hmL]; exact mLw) (fun _ => by okt []; omega) ?_
  refine runs_skip ?_
  intro c0 hc0 c1 hc1
  simp only [St.set_reg, St.set_arr, St.set_pos, evn_r, evn_k, reduceIte, Nat.reduceEqDiff, tCL, tMH, hmL]
  refine ⟨?_, ?_, trivial, trivial, trivial, ?_, heL, ?_, ?_, by rw [hpL, p2]⟩
  · simp only [ecost, cc_zero, cc_one, cc_two] at hc0 hc1 ⊢
    have : (Hc P (Bz s pt) + Bz s pt) * (q * (Rmax d * (d * 253 + 363) + 23) + 40 * q + 50) =
      Hc P (Bz s pt) * (q * (Rmax d * (d * 253 + 363) + 23) + 40 * q + 50) +
      Bz s pt * (q * (Rmax d * (d * 253 + 363) + 23) + 40 * q + 50) := by ring
    have : 80 * (q + 1) * (CL + 1) = 2 * (40 * (q + 1) * (CL + 1)) := by ring
    omega
  · by_cases h1 : CL < nLo b ω pt
    · rw [if_pos (by omega), if_pos (Or.inr h1)]
    · by_cases h2 : CL < nHi b φ ω pt
      · rw [if_neg (by omega), if_pos (by omega), if_pos (Or.inl h2)]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by tauto)]
  · intro i hi
    rw [haL aHK K.dO.2.2.1 K.dO.2.1 K.dO.2.2.2.2.2, a2' i]; exact heH i hi
  · intro y hy
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := not_kW hy
    have hL1 : τL.reg y = σ2.reg y := hfL y ⟨n1, n9, by omega⟩
    have hH1 : τH.reg y = σ1.reg y := hfH y ⟨n1, n8, by omega⟩
    rw [if_neg n7, if_neg n7, if_neg n7, if_neg n2, if_neg n6, hL1, r2 y (by omega) (by omega) n5, hH1,
      f1 y (by omega)]
  · intro a h1 h2 h3 h4
    rw [haL a h1 h2 h4, a2 a h1 h2 h3, a1]

theorem arrL_of_getD {a : ℕ} {L : List ℕ} {τ : St} {m : ℕ} (hm : L.length ≤ m)
    (h : ∀ i < m, τ.arr a i = L.getD i 0) : ArrL a L τ := fun i hi => by
  rw [h i (by omega)]; simp [List.getElem?_eq_getElem hi]

/-- **The key lists and the overflow bit**, as a denotation. When `kOv = 0` (no overflow), `aHK` holds `HKl`
and the scratch array `aSc` holds `LKl` with its length `nLo` in `oN = 600`, ready for `sortDD aSc aLK`
(`keysSort_den` in `KeysSort`). -/
theorem keysC_den {E : Env} (aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL : ℕ) (σ : St)
    (K : KeysH E s pt b φ ω aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL σ) :
    ∃ τ c, den E (keysC aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc) σ = (.ok τ, c) ∧
      c ≤ (Hc P (Bz s pt) + Bz s pt) * (q * (Rmax d * (d * 253 + 363) + 23) + 40 * q + 50) +
        80 * (q + 1) * (CL + 1) + 300 ∧
      τ.reg kOv = (if CL < nHi b φ ω pt ∨ CL < nLo b ω pt then 1 else 0) ∧
      τ.reg kMH = min (nHi b φ ω pt) (CL + 1) ∧ τ.reg kML = min (nLo b ω pt) (CL + 1) ∧
      τ.reg 600 = min (nLo b ω pt) (CL + 1) ∧
      (HKl b φ ω pt).length = nHi b φ ω pt ∧ (LKl b ω pt).length = nLo b ω pt ∧
      (nHi b φ ω pt ≤ CL → ArrL aHK (HKl b φ ω pt) τ) ∧
      (nLo b ω pt ≤ CL → ArrL aSc (LKl b ω pt) τ ∧ τ.reg 600 = nLo b ω pt) ∧
      (∀ y, y ∉ kW → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aLst → a ≠ aCnt → a ≠ aHK → a ≠ aSc → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  obtain ⟨τ, c, hd, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    keysC_run b φ ω pt aPhi aB aOm aF aG aPA aPE aRZ aCnt aLst aHK aSc CL σ K
  refine ⟨τ, c, hd, hc, h1, h2, h3, h4, length_HKl b φ ω pt, length_LKl b ω pt, fun hH => ?_,
    fun hL => ⟨?_, by rw [h4]; omega⟩, h7, h8, h9⟩
  · exact arrL_of_getD (by rw [length_HKl]; omega) h5
  · exact arrL_of_getD (by rw [length_LKl]; omega) h6

end

end SS.Fast.Impl.HL
