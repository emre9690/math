import Submission.Fast.HL.PatPass

/-!
# The pattern of a frequency on the machine

`patOfC` sets `rOk = 1` iff `patOf (xk b φ k) = pt`, with `k.val` in `rKk`: for every block `j` it sums the
three arc tables over the arcs of `φ + k b` and compares each sum `+ 2^24 d` with the pattern digit.
Registers 768–775 (plus the scratch registers of `PatPass`).
-/

open Finset SS.Fast.Checksum SS.Fast.Det SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Impl.HL

scoped notation "rKk" => (768 : ℕ)
scoped notation "rOk" => (769 : ℕ)
scoped notation "rPS1" => (770 : ℕ)
scoped notation "rPS2" => (771 : ℕ)
scoped notation "rPS3" => (772 : ℕ)
scoped notation "rPT" => (773 : ℕ)
scoped notation "rPDg" => (774 : ℕ)
scoped notation "rPFl" => (775 : ℕ)

/-- Coordinate `rI` of block `rPj`: add the three table entries at the arc of `φ + k b`. -/
def poB (aPhi aB aD aA aE : ℕ) : Cm :=
  .seq (.asg rIx (.bin .add (.r rJD) (.r rI)))
  (.seq (.asg rY (.bin .rem (.bin .add (.ld aPhi (.r rIx)) (.bin .mul (.r rKk) (.ld aB (.r rIx)))) (.r 514)))
  (.seq (.asg rAr (.bin .div (.bin .mul (.r rY) (.k 512)) (.r 514)))
  (.seq (.asg rPS1 (.bin .add (.r rPS1) (.ld aD (.r rAr))))
  (.seq (.asg rPS2 (.bin .add (.r rPS2) (.ld aA (.r rAr))))
  (.seq (.asg rPS3 (.bin .add (.r rPS3) (.ld aE (.r rAr)))) .skip)))))

def poW : List ℕ := [rI, rIx, rY, rAr, rPS1, rPS2, rPS3]

variable {P : ℕ} [NeZero P]

def PoI {q d s : ℕ} (b φ : Co q d s → ZMod P) (k : ZMod P) (j : Fin q) (σ0 : St) (m : ℕ) (τ : St) : Prop :=
  τ.reg rPS1 = (∑ i : Fin d, if i.val < m then Dtnn.getD (aK b φ k j i) 0 else 0) ∧
  τ.reg rPS2 = (∑ i : Fin d, if i.val < m then Atnn.getD (aK b φ k j i) 0 else 0) ∧
  τ.reg rPS3 = (∑ i : Fin d, if i.val < m then Etnn.getD (aK b φ k j i) 0 else 0) ∧
  (∀ y, y ∉ poW → τ.reg y = σ0.reg y) ∧ τ.arr = σ0.arr ∧ τ.pos = σ0.pos

theorem tabD_get (a : ℕ) (ha : a < 512) : Dtnn[a]'(by rw [Dtnn_len]; exact ha) = Dtnn.getD a 0 :=
  (List.getD_eq_getElem _ _ _).symm
theorem tabA_get (a : ℕ) (ha : a < 512) : Atnn[a]'(by rw [Atnn_len]; exact ha) = Atnn.getD a 0 :=
  (List.getD_eq_getElem _ _ _).symm
theorem tabE_get (a : ℕ) (ha : a < 512) : Etnn[a]'(by rw [Etnn_len]; exact ha) = Etnn.getD a 0 :=
  (List.getD_eq_getElem _ _ _).symm

set_option maxHeartbeats 4000000 in
theorem poB_step {E : Env} {q d s : ℕ} (aPhi aB aD aA aE : ℕ) (b φ : Co q d s → ZMod P) (k : ZMod P)
    (j : Fin q) (σ0 : St)
    (hJD : σ0.reg rJD = j.val * d) (hKk : σ0.reg rKk = k.val) (hPr : σ0.reg 514 = P)
    (hPhi : ∀ i : Fin d, σ0.arr aPhi (j.val * d + i.val) = (φ (.inl (j, i))).val)
    (hBa : ∀ i : Fin d, σ0.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val)
    (hTD : ArrL aD Dtnn σ0) (hTA : ArrL aA Atnn σ0) (hTE : ArrL aE Etnn σ0)
    (hA512 : E.A * 512 ≤ 2 ^ (E.w - 1)) (hAqd : E.A * (q * d) ≤ 2 ^ (E.w - 1))
    (hpP : 2 ^ 10 * (P * P + P) < 2 ^ E.w) (hqd : q * d < 2 ^ E.w) (hdw : 2 ^ 26 * d + 2 ^ 26 < 2 ^ E.w)
    (m : ℕ) (hm : m < d) (τ : St) (hI : PoI b φ k j σ0 m τ) :
    Runs E (poB aPhi aB aD aA aE) (τ.set rI m) fun τ' c => c ≤ 100 ∧ PoI b φ k j σ0 (m + 1) τ' := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  obtain ⟨h1, h2, h3, hfr, harr, hpos⟩ := hI
  have e514 : τ.reg 514 = P := by rw [hfr 514 (by simp [poW])]; exact hPr
  have eJD : τ.reg rJD = j.val * d := by rw [hfr rJD (by simp [poW])]; exact hJD
  have eKk : τ.reg rKk = k.val := by rw [hfr rKk (by simp [poW])]; exact hKk
  have ePhi : τ.arr aPhi (j.val * d + m) = (φ (.inl (j, ⟨m, hm⟩))).val := by rw [harr]; exact hPhi ⟨m, hm⟩
  have eB : τ.arr aB (j.val * d + m) = (b (.inl (j, ⟨m, hm⟩))).val := by rw [harr]; exact hBa ⟨m, hm⟩
  have hix : j.val * d + m + 1 ≤ q * d := by
    have : j.val * d + d ≤ q * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
    omega
  have hA1 : E.A * (j.val * d + m + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ hix) hAqd
  have hv1 := (φ (.inl (j, ⟨m, hm⟩))).val_lt
  have hv2 := (b (.inl (j, ⟨m, hm⟩))).val_lt
  have hkl := k.val_lt
  have hkb : k.val * (b (.inl (j, ⟨m, hm⟩))).val ≤ P * P := Nat.mul_le_mul hkl.le hv2.le
  have hS1 := sum_lt_le (fun i => Dtnn.getD (aK b φ k j i) 0) (2 ^ 25) m (fun i => tab_le25 _ Dtnn_all' _) hm.le
  have hS2 := sum_lt_le (fun i => Atnn.getD (aK b φ k j i) 0) (2 ^ 25) m (fun i => tab_le25 _ Atnn_all' _) hm.le
  have hS3 := sum_lt_le (fun i => Etnn.getD (aK b φ k j i) 0) (2 ^ 25) m (fun i => tab_le25 _ Etnn_all' _) hm.le
  have hmd : m * 2 ^ 25 + 2 ^ 25 ≤ 2 ^ 26 * d + 2 ^ 26 := by
    have := Nat.mul_le_mul_right (2 ^ 25) hm.le; linarith
  have hPPl : P * P + P + P < 2 ^ E.w := by omega
  unfold poB
  refine runs_asg_seq (by okt [eJD]; omega) ?_
  okt [eJD]
  refine runs_asg_seq (by okt [ePhi, eB, eKk, e514]; (try constructorm* _ ∧ _) <;> omega) ?_
  okt [ePhi, eB, eKk, e514]
  have hY := Nat.mod_lt ((φ (.inl (j, ⟨m, hm⟩))).val + k.val * (b (.inl (j, ⟨m, hm⟩))).val) hP0
  have hAK : ((φ (.inl (j, ⟨m, hm⟩))).val + k.val * (b (.inl (j, ⟨m, hm⟩))).val) % P * 512 / P =
    aK b φ k j ⟨m, hm⟩ := rfl
  have hak := aK_lt b φ k j ⟨m, hm⟩
  generalize hYd : ((φ (.inl (j, ⟨m, hm⟩))).val + k.val * (b (.inl (j, ⟨m, hm⟩))).val) % P = Y at hY hAK
  refine runs_asg_seq (by okt [e514]; omega) ?_
  okt [e514]
  rw [hAK]
  generalize ha : aK b φ k j ⟨m, hm⟩ = a at hak
  have eD : τ.arr aD a = Dtnn.getD a 0 := by rw [harr, hTD a (by rw [Dtnn_len]; exact hak), tabD_get a hak]
  have eA : τ.arr aA a = Atnn.getD a 0 := by rw [harr, hTA a (by rw [Atnn_len]; exact hak), tabA_get a hak]
  have eE : τ.arr aE a = Etnn.getD a 0 := by rw [harr, hTE a (by rw [Etnn_len]; exact hak), tabE_get a hak]
  have t1 := tab_le25 _ Dtnn_all' a; have t2 := tab_le25 _ Atnn_all' a; have t3 := tab_le25 _ Etnn_all' a
  have hAa : E.A * (a + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA512
  refine runs_asg_seq (by okt [h1, eD]; omega) ?_
  okt [h1, eD]
  refine runs_asg_seq (by okt [h2, eA]; omega) ?_
  okt [h2, eA]
  refine runs_asg_seq (by okt [h3, eE]; omega) ?_
  okt [h3, eE]
  refine runs_skip ?_
  have k2 := cc_lt_pow 10 512 (by norm_num)
  simp only [ecost]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [St.set_reg, reduceIte, Nat.reduceEqDiff]
    rw [sum_lt_succ (fun i => Dtnn.getD (aK b φ k j i) 0) m hm, ha]
  · simp only [St.set_reg, reduceIte, Nat.reduceEqDiff]
    rw [sum_lt_succ (fun i => Atnn.getD (aK b φ k j i) 0) m hm, ha]
  · simp only [St.set_reg, reduceIte, Nat.reduceEqDiff]
    rw [sum_lt_succ (fun i => Etnn.getD (aK b φ k j i) 0) m hm, ha]
  · intro y hy
    rw [← hfr y hy]
    simp only [poW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [St.set_reg, hy]
  · simp [harr]
  · simp [hpos]

omit [NeZero P] in
theorem PoI.setI {q d s : ℕ} {b φ : Co q d s → ZMod P} {k : ZMod P} {j : Fin q} {σ0 τ : St} {m : ℕ}
    (h : PoI b φ k j σ0 m τ) (v : ℕ) : PoI b φ k j σ0 m (τ.set rI v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by simp [h1], by simp [h2], by simp [h3], ?_, by simp [h5], by simp [h6]⟩
  intro y hy
  have : y ≠ rI := fun e => hy (by simp [e, poW])
  simp [this, h4 y hy]

/-! ## One block -/

/-- Block `j` matches digit triple `pt j`. -/
def MJ {q d s : ℕ} (b φ : Co q d s → ZMod P) (k : ZMod P) (pt : Pat q d) (j : Fin q) : Prop :=
  (∑ i, Dtnn.getD (aK b φ k j i) 0) + 2 ^ 24 * d = (pt j).1.val ∧
  (∑ i, Atnn.getD (aK b φ k j i) 0) + 2 ^ 24 * d = (pt j).2.1.val ∧
  (∑ i, Etnn.getD (aK b φ k j i) 0) + 2 ^ 24 * d = (pt j).2.2.val

instance {q d s : ℕ} (b φ : Co q d s → ZMod P) (k : ZMod P) (pt : Pat q d) (j : Fin q) :
    Decidable (MJ b φ k pt j) := by unfold MJ; infer_instance

/-- Compare the three sums with the digits of block `rPj`; `rOk := rOk * [match]`. -/
def poF (aPD aPA aPE : ℕ) : Cm :=
  .seq (.asg rPFl (.k 1))
  (.seq (.asg rPT (.bin .add (.r rPS1) (.bin .mul (.k (2 ^ 24)) (.r rD))))
  (.seq (.asg rPDg (.ld aPD (.r rPj)))
  (.seq (.ite (.r rPT) (.r rPDg) (.asg rPFl (.k 0)) .skip)
  (.seq (.ite (.r rPDg) (.r rPT) (.asg rPFl (.k 0)) .skip)
  (.seq (.asg rPT (.bin .add (.r rPS2) (.bin .mul (.k (2 ^ 24)) (.r rD))))
  (.seq (.asg rPDg (.ld aPA (.r rPj)))
  (.seq (.ite (.r rPT) (.r rPDg) (.asg rPFl (.k 0)) .skip)
  (.seq (.ite (.r rPDg) (.r rPT) (.asg rPFl (.k 0)) .skip)
  (.seq (.asg rPT (.bin .add (.r rPS3) (.bin .mul (.k (2 ^ 24)) (.r rD))))
  (.seq (.asg rPDg (.ld aPE (.r rPj)))
  (.seq (.ite (.r rPT) (.r rPDg) (.asg rPFl (.k 0)) .skip)
  (.seq (.ite (.r rPDg) (.r rPT) (.asg rPFl (.k 0)) .skip)
  (.seq (.asg rOk (.bin .mul (.r rOk) (.r rPFl))) .skip)))))))))))))

def poJ (aPhi aB aD aA aE aPD aPA aPE : ℕ) : Cm :=
  .seq (.asg rJD (.bin .mul (.r rPj) (.r rD)))
  (.seq (.asg rPS1 (.k 0)) (.seq (.asg rPS2 (.k 0)) (.seq (.asg rPS3 (.k 0))
  (.seq (.rep rI rD (poB aPhi aB aD aA aE)) (poF aPD aPA aPE)))))

def pjW : List ℕ := [rI, rIx, rY, rAr, rPS1, rPS2, rPS3, rJD, rPT, rPDg, rPFl, rOk]

theorem not_pjW {y : ℕ} (h : y ∉ pjW) : y ∉ poW := by
  simp only [pjW, poW, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢; tauto

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem poJ_run {E : Env} {q d s : ℕ} (aPhi aB aD aA aE aPD aPA aPE : ℕ) (b φ : Co q d s → ZMod P)
    (k : ZMod P) (pt : Pat q d) (σ : St) (j : Fin q) (v : ℕ)
    (hD : σ.reg rD = d) (hKk : σ.reg rKk = k.val) (hP : σ.reg 514 = P) (hPj : σ.reg rPj = j.val)
    (hOk : σ.reg rOk = v) (hv : v ≤ 1)
    (hPhi : ∀ i : Fin d, σ.arr aPhi (j.val * d + i.val) = (φ (.inl (j, i))).val)
    (hBa : ∀ i : Fin d, σ.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val)
    (hTD : ArrL aD Dtnn σ) (hTA : ArrL aA Atnn σ) (hTE : ArrL aE Etnn σ)
    (hPD : σ.arr aPD j.val = (pt j).1.val) (hPA : σ.arr aPA j.val = (pt j).2.1.val)
    (hPE : σ.arr aPE j.val = (pt j).2.2.val)
    (hA512 : E.A * 512 ≤ 2 ^ (E.w - 1)) (hAqd : E.A * (q * d) ≤ 2 ^ (E.w - 1))
    (hAq : E.A * q ≤ 2 ^ (E.w - 1)) (hpP : 2 ^ 10 * (P * P + P) < 2 ^ E.w)
    (hG : 2 ^ 30 * (q * Cc d + 1) < 2 ^ E.w) :
    Runs E (poJ aPhi aB aD aA aE aPD aPA aPE) σ fun τ c => c ≤ d * 103 + 250 ∧
      τ.reg rOk = v * (if MJ b φ k pt j then 1 else 0) ∧
      (∀ y, y ∉ pjW → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hq1 : 1 ≤ q := by have := j.isLt; omega
  have hCq : Cc d ≤ q * Cc d := Nat.le_mul_of_pos_left _ hq1
  have hqdC : q * d ≤ q * Cc d := Nat.mul_le_mul_left _ (by unfold Cc; omega)
  have hjd : j.val * d + d ≤ q * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
  have hC : Cc d = 2 ^ 26 * d + 1 := rfl
  have hqd : q * d < 2 ^ E.w := by omega
  have hqw : q < 2 ^ E.w := by have := Nat.le_mul_of_pos_right q (Cc_pos d); omega
  have hCd : 2 ^ 26 * d + 1 ≤ q * Cc d := hC ▸ hCq
  have hdw : 2 ^ 26 * d + 2 ^ 26 < 2 ^ E.w := by omega
  have hjA : E.A * (j.val + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAq
  have d1 := (pt j).1.isLt; have d2 := (pt j).2.1.isLt; have d3 := (pt j).2.2.isLt
  have hS1 := sum_lt_le (fun i => Dtnn.getD (aK b φ k j i) 0) (2 ^ 25) d (fun i => tab_le25 _ Dtnn_all' _) le_rfl
  have hS2 := sum_lt_le (fun i => Atnn.getD (aK b φ k j i) 0) (2 ^ 25) d (fun i => tab_le25 _ Atnn_all' _) le_rfl
  have hS3 := sum_lt_le (fun i => Etnn.getD (aK b φ k j i) 0) (2 ^ 25) d (fun i => tab_le25 _ Etnn_all' _) le_rfl
  rw [sum_lt_all] at hS1 hS2 hS3
  unfold poJ
  refine runs_asg_seq (by okt [hPj, hD]; omega) ?_
  okt [hPj, hD]
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_seq ?_
  refine runs_asg (by okt []; omega) ?_
  refine runs_gen fun σ0 hσ0 => ?_
  have e0 : ∀ y, y ∉ pjW → σ0.reg y = σ.reg y := fun y hy => by
    rw [← hσ0]
    simp only [pjW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [St.set_reg, hy]
  have a0 : σ0.arr = σ.arr := by rw [← hσ0]; simp
  have p0 : σ0.pos = σ.pos := by rw [← hσ0]; simp
  have sJD : σ0.reg rJD = j.val * d := by rw [← hσ0]; simp
  have sP : σ0.reg 514 = P := by rw [e0 514 (by simp [pjW])]; exact hP
  have sD : σ0.reg rD = d := by rw [e0 rD (by simp [pjW])]; exact hD
  have sK : σ0.reg rKk = k.val := by rw [e0 rKk (by simp [pjW])]; exact hKk
  have s1 : σ0.reg rPS1 = 0 := by rw [← hσ0]; simp
  have s2 : σ0.reg rPS2 = 0 := by rw [← hσ0]; simp
  have s3 : σ0.reg rPS3 = 0 := by rw [← hσ0]; simp
  have sOk : σ0.reg rOk = v := by rw [← hσ0]; simp [hOk]
  have sPj : σ0.reg rPj = j.val := by rw [← hσ0]; simp [hPj]
  clear hσ0
  refine runs_rep_seq (by rw [sD]; omega) 100 (PoI b φ k j σ0) ?_ ?_ ?_
  · exact ⟨by simp [s1], by simp [s2], by simp [s3], fun y _ => rfl, rfl, rfl⟩
  · intro m hm τ hI
    rw [sD] at hm
    exact poB_step aPhi aB aD aA aE b φ k j σ0 sJD sK sP (fun i => by rw [a0]; exact hPhi i)
      (fun i => by rw [a0]; exact hBa i) (ArrL.congr hTD a0) (ArrL.congr hTA a0) (ArrL.congr hTE a0)
      hA512 hAqd hpP hqd hdw m hm τ hI
  intro τ hI
  rw [sD] at hI ⊢
  obtain ⟨h1, h2, h3, hfr, harr, hpos⟩ := hI.setI d
  rw [sum_lt_all] at h1 h2 h3
  have fr : ∀ y, y ∉ pjW → (τ.set rI d).reg y = σ.reg y := fun y hy => by rw [hfr y (not_pjW hy), e0 y hy]
  have tA : (τ.set rI d).arr = σ.arr := by rw [harr, a0]
  have tD := fr rD (by simp [pjW]); have tPj : (τ.set rI d).reg rPj = j.val := by rw [hfr rPj (by simp [poW]), sPj]
  have tOk : (τ.set rI d).reg rOk = v := by
    rw [hfr rOk (by simp [poW]), sOk]
  rw [hD] at tD
  have tPD : (τ.set rI d).arr aPD j.val = (pt j).1.val := by rw [tA]; exact hPD
  have tPA : (τ.set rI d).arr aPA j.val = (pt j).2.1.val := by rw [tA]; exact hPA
  have tPE : (τ.set rI d).arr aPE j.val = (pt j).2.2.val := by rw [tA]; exact hPE
  generalize τ.set rI d = τ1 at fr tA tD tPj tOk h1 h2 h3 hpos tPD tPA tPE
  generalize hX1 : (∑ i, Dtnn.getD (aK b φ k j i) 0) = X1 at h1 hS1
  generalize hX2 : (∑ i, Atnn.getD (aK b φ k j i) 0) = X2 at h2 hS2
  generalize hX3 : (∑ i, Etnn.getD (aK b φ k j i) 0) = X3 at h3 hS3
  have hdd : d * 2 ^ 25 + 2 ^ 24 * d + 2 ^ 26 * d + 1 < 2 ^ E.w := by omega
  unfold poF
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_asg_seq (by okt [h1, tD]; omega) ?_
  okt [h1, tD]
  refine runs_asg_seq (by okt [tPj, tPD]; omega) ?_
  okt [tPj, tPD]
  refine runs_iteA_seq (by okt []; omega) (by okt []; omega) (fun _ => by okt []; omega) ?_
  okt []
  refine runs_iteA_seq (by okt []; omega) (by okt []; omega) (fun _ => by okt []; omega) ?_
  okt []
  refine runs_asg_seq (by okt [h2, tD]; omega) ?_
  okt [h2, tD]
  refine runs_asg_seq (by okt [tPj, tPA]; omega) ?_
  okt [tPj, tPA]
  refine runs_iteA_seq (by okt []; omega) (by okt []; omega) (fun _ => by okt []; omega) ?_
  okt []
  refine runs_iteA_seq (by okt []; omega) (by okt []; omega) (fun _ => by okt []; omega) ?_
  okt []
  refine runs_asg_seq (by okt [h3, tD]; omega) ?_
  okt [h3, tD]
  refine runs_asg_seq (by okt [tPj, tPE]; omega) ?_
  okt [tPj, tPE]
  refine runs_iteA_seq (by okt []; omega) (by okt []; omega) (fun _ => by okt []; omega) ?_
  okt []
  refine runs_iteA_seq (by okt []; omega) (by okt []; omega) (fun _ => by okt []; omega) ?_
  okt []
  refine runs_asg_seq (by okt [tOk]; split_ifs <;> omega) ?_
  okt [tOk]
  refine runs_skip ?_
  have k1 := cc_lt_pow 1 1 (by norm_num); have k2 := cc_lt_pow 25 (2 ^ 24) (by norm_num)
  intro c0 hc0 c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5
  simp only [ecost, cc_zero] at hc0 hc1 hc2 hc3 hc4 hc5 ⊢
  intro c' hc'
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · simp only [St.set_reg, reduceIte, Nat.reduceEqDiff]
    by_cases hm : MJ b φ k pt j
    · rw [if_pos hm]; unfold MJ at hm; rw [hX1, hX2, hX3] at hm; split_ifs <;> omega
    · rw [if_neg hm]; unfold MJ at hm; rw [hX1, hX2, hX3] at hm; split_ifs <;> omega
  · intro y hy
    rw [← fr y hy]
    simp only [pjW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [St.set_reg, hy]
  · simp [tA]
  · simp [hpos, p0]

/-! ## All blocks -/

/-- `rOk = 1` iff `patOf (xk b φ k) = pt` (blocks `j < q`, counter `rPj`). -/
def patOfC (aPhi aB aD aA aE aPD aPA aPE : ℕ) : Cm :=
  .seq (.asg rOk (.k 1)) (.rep rPj rQ (poJ aPhi aB aD aA aE aPD aPA aPE))

def poOW : List ℕ := [rI, rIx, rY, rAr, rPS1, rPS2, rPS3, rJD, rPT, rPDg, rPFl, rOk, rPj]

theorem not_poOW {y : ℕ} (h : y ∉ poOW) : y ∉ pjW ∧ y ≠ rOk ∧ y ≠ rPj := by
  simp only [poOW, pjW, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢; tauto

def OkI {q d s : ℕ} (b φ : Co q d s → ZMod P) (k : ZMod P) (pt : Pat q d) (σ0 : St) (m : ℕ) (τ : St) : Prop :=
  τ.reg rOk = (∏ j : Fin q, if j.val < m then (if MJ b φ k pt j then 1 else 0) else 1) ∧
  (∀ y, y ∉ poOW → τ.reg y = σ0.reg y) ∧ τ.arr = σ0.arr ∧ τ.pos = σ0.pos

theorem patOf_prod {q d s : ℕ} (b φ : Co q d s → ZMod P) (k : ZMod P) (pt : Pat q d) :
    (∏ j : Fin q, if j.val < q then (if MJ b φ k pt j then 1 else 0) else 1) =
      if patOf (xk b φ k) = pt then 1 else 0 := by
  rw [prod_congr rfl fun j _ => by rw [if_pos j.isLt], prod_boole]
  by_cases hp : patOf (xk b φ k) = pt
  · rw [if_pos hp, if_pos]; intro j _; exact (patOf_iff b φ k pt).1 hp j
  · rw [if_neg hp, if_neg]; intro hall; exact hp ((patOf_iff b φ k pt).2 fun j => hall j (mem_univ _))

/-- `patOfC`: `rOk = [patOf (xk b φ k) = pt]`, with `k.val` in `rKk`, the phases `φ` in `aPhi`, the
offsets `b` in `aB` (block layout `j d + i`), the arc tables in `aD aA aE`, the digits of `pt` in `aPD aPA aPE`. -/
theorem patOfC_run {E : Env} {q d s : ℕ} (aPhi aB aD aA aE aPD aPA aPE : ℕ) (b φ : Co q d s → ZMod P)
    (k : ZMod P) (pt : Pat q d) (σ : St)
    (hQ : σ.reg rQ = q) (hD : σ.reg rD = d) (hKk : σ.reg rKk = k.val) (hP : σ.reg 514 = P)
    (hPhi : ∀ (j : Fin q) (i : Fin d), σ.arr aPhi (j.val * d + i.val) = (φ (.inl (j, i))).val)
    (hBa : ∀ (j : Fin q) (i : Fin d), σ.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val)
    (hTD : ArrL aD Dtnn σ) (hTA : ArrL aA Atnn σ) (hTE : ArrL aE Etnn σ)
    (hPD : ∀ j : Fin q, σ.arr aPD j.val = (pt j).1.val) (hPA : ∀ j : Fin q, σ.arr aPA j.val = (pt j).2.1.val)
    (hPE : ∀ j : Fin q, σ.arr aPE j.val = (pt j).2.2.val)
    (hA512 : E.A * 512 ≤ 2 ^ (E.w - 1)) (hAqd : E.A * (q * d) ≤ 2 ^ (E.w - 1))
    (hAq : E.A * q ≤ 2 ^ (E.w - 1)) (hpP : 2 ^ 10 * (P * P + P) < 2 ^ E.w)
    (hG : 2 ^ 30 * (q * Cc d + 1) < 2 ^ E.w) :
    Runs E (patOfC aPhi aB aD aA aE aPD aPA aPE) σ fun τ c => c ≤ q * (d * 103 + 260) + 10 ∧
      τ.reg rOk = (if patOf (xk b φ k) = pt then 1 else 0) ∧
      (∀ y, y ∉ poOW → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hqw : q < 2 ^ E.w := by have := Nat.le_mul_of_pos_right q (Cc_pos d); omega
  unfold patOfC
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_gen fun σ0 hσ0 => ?_
  have e0 : ∀ y, y ∉ poOW → σ0.reg y = σ.reg y := fun y hy => by
    rw [← hσ0]; simp [St.set_reg, (not_poOW hy).2.1]
  have a0 : σ0.arr = σ.arr := by rw [← hσ0]; simp
  have p0 : σ0.pos = σ.pos := by rw [← hσ0]; simp
  have sQ : σ0.reg rQ = q := by rw [e0 _ (by simp [poOW])]; exact hQ
  have sOk : σ0.reg rOk = 1 := by rw [← hσ0]; simp
  clear hσ0
  refine runs_rep (by rw [sQ]; exact hqw) (d * 103 + 250) (OkI b φ k pt σ0) ?_ ?_ ?_
  · exact ⟨by simp [sOk], fun y _ => rfl, rfl, rfl⟩
  · intro m hm τ hI
    rw [sQ] at hm
    obtain ⟨hok, hfr, harr, hpos⟩ := hI
    have fr : ∀ y, y ∉ poOW → (τ.set rPj m).reg y = σ.reg y := fun y hy => by
      rw [St.set_reg, if_neg (not_poOW hy).2.2, hfr y hy, e0 y hy]
    have tA : (τ.set rPj m).arr = σ.arr := by simp [harr, a0]
    have hv := prod_lt_le (fun j : Fin q => if MJ b φ k pt j then 1 else 0) (fun _ => 1)
      (fun j => by beta_reduce; split_ifs <;> omega) (fun _ => le_rfl) m
    simp only [prod_const_one] at hv
    refine (poJ_run aPhi aB aD aA aE aPD aPA aPE b φ k pt (τ.set rPj m) ⟨m, hm⟩ _
      (by rw [fr _ (by simp [poOW])]; exact hD) (by rw [fr _ (by simp [poOW])]; exact hKk)
      (by rw [fr _ (by simp [poOW])]; exact hP) (by simp) (by simp [hok]) hv
      (fun i => by rw [tA]; exact hPhi _ i) (fun i => by rw [tA]; exact hBa _ i)
      (ArrL.congr hTD tA) (ArrL.congr hTA tA) (ArrL.congr hTE tA)
      (by rw [tA]; exact hPD _) (by rw [tA]; exact hPA _) (by rw [tA]; exact hPE _)
      hA512 hAqd hAq hpP hG).mono ?_
    intro τ1 c1 ⟨hc1, hok1, hfr1, ha1, hp1⟩
    refine ⟨hc1, ?_, ?_, by simp [ha1, harr, a0], by simp [hp1, hpos]⟩
    · rw [hok1, prod_lt_succ _ m hm]
    · intro y hy
      obtain ⟨h1, -, h3⟩ := not_poOW hy
      rw [hfr1 y h1, fr y hy, e0 y hy]
  · intro τ c hc hI
    rw [sQ] at hc hI ⊢
    obtain ⟨hok, hfr, harr, hpos⟩ := hI
    refine ⟨by simp only [ecost]; have := cc_lt_pow 1 1 (by norm_num); nlinarith, ?_, ?_,
      by simp [harr, a0], by simp [hpos, p0]⟩
    · rw [St.set_reg, if_neg (by decide), hok, patOf_prod]
    · intro y hy
      rw [St.set_reg, if_neg (not_poOW hy).2.2, hfr y hy, e0 y hy]

end SS.Fast.Impl.HL
