import Submission.Fast.HL.PatPass

/-!
# Filtered candidate lists on the machine

`listsC t aLst aCnt aRZ`: for each block `j < q` (counter `rPj`, count in `rQ`) and each `r < aRZ[j]`
(counter `rPr`), run the test `t` (which leaves `0/1` in `rPs`); the passing `r` are stored in ascending order
at `aLst[j S + i]` (stride `S` in `kS`), their number at `aCnt[j]`. Registers 1000–1003.
-/

namespace SS.Fast.Impl.HL

scoped notation "kC" => (1000 : ℕ)
scoped notation "kBase" => (1001 : ℕ)
scoped notation "kRzj" => (1002 : ℕ)
scoped notation "kS" => (1003 : ℕ)

def listB (t : Cm) (aLst : ℕ) : Cm :=
  .seq t (.ite (.r rPs) (.k 1) .skip
    (.seq (.sto aLst (.bin .add (.r kBase) (.r kC)) (.r rPr)) (.asg kC (.bin .add (.r kC) (.k 1)))))

def listC (t : Cm) (aLst aCnt aRZ : ℕ) : Cm :=
  .seq (.asg kRzj (.ld aRZ (.r rPj))) (.seq (.asg kBase (.bin .mul (.r rPj) (.r kS)))
    (.seq (.asg kC (.k 0)) (.seq (.rep rPr kRzj (listB t aLst)) (.sto aCnt (.r rPj) (.r kC)))))

def listsC (t : Cm) (aLst aCnt aRZ : ℕ) : Cm := .rep rPj rQ (listC t aLst aCnt aRZ)

/-- The registers the list loop may write, given the test's writes `Wt`. -/
def lW (Wt : List ℕ) : List ℕ := rPj :: rPr :: kC :: kBase :: kRzj :: Wt

theorem not_lW {Wt : List ℕ} {y : ℕ} (h : y ∉ lW Wt) :
    y ≠ rPj ∧ y ≠ rPr ∧ y ≠ kC ∧ y ≠ kBase ∧ y ≠ kRzj ∧ y ∉ Wt := by
  simp only [lW, List.mem_cons, not_or] at h; exact h

/-- The passing `r < rz j`, ascending. -/
def passL (p : ℕ → ℕ → Bool) (rz : ℕ → ℕ) (j : ℕ) : List ℕ := (List.range (rz j)).filter (p j)

theorem filter_range_succ (p : ℕ → Bool) (k : ℕ) :
    (List.range (k + 1)).filter p = (List.range k).filter p ++ (if p k then [k] else []) := by
  rw [List.range_succ, List.filter_append]; cases h : p k <;> simp [h]

theorem length_filter_range_le (p : ℕ → Bool) (k : ℕ) : ((List.range k).filter p).length ≤ k := by
  have := List.length_filter_le p (List.range k); simpa using this

section
variable (E : Env)

/-- The test's spec, for every state agreeing with `σ` outside the loop's writes and arrays. -/
def TestOK (t : Cm) (aLst aCnt : ℕ) (Wt : List ℕ) (p : ℕ → ℕ → Bool) (rz : ℕ → ℕ) (q Ct : ℕ) (σ : St) : Prop :=
  ∀ τ : St, (∀ y, y ∉ lW Wt → τ.reg y = σ.reg y) → (∀ a, a ≠ aLst → a ≠ aCnt → τ.arr a = σ.arr a) →
    τ.pos = σ.pos → ∀ j < q, ∀ r < rz j, τ.reg rPj = j → τ.reg rPr = r →
    Runs E t τ fun τ' c => c ≤ Ct ∧ τ'.reg rPs = (if p j r then 1 else 0) ∧
      (∀ y, y ∉ Wt → τ'.reg y = τ.reg y) ∧ τ'.arr = τ.arr ∧ τ'.pos = τ.pos

end

/-- Inner invariant of block `j`, from the block's start `σj`. -/
def LbI (p : ℕ → ℕ → Bool) (aLst : ℕ) (Wt : List ℕ) (j S rzj : ℕ) (σj : St) (k : ℕ) (τ : St) : Prop :=
  τ.reg kC = ((List.range k).filter (p j)).length ∧
  (∀ i < ((List.range k).filter (p j)).length, τ.arr aLst (j * S + i) = ((List.range k).filter (p j)).getD i 0) ∧
  (∀ y, y ∉ lW Wt → τ.reg y = σj.reg y) ∧
  τ.reg kBase = j * S ∧ τ.reg kRzj = rzj ∧ τ.reg rPj = j ∧
  (∀ i, i < j * S → τ.arr aLst i = σj.arr aLst i) ∧
  (∀ a, a ≠ aLst → τ.arr a = σj.arr a) ∧ τ.pos = σj.pos

/-- Outer invariant. -/
def LsI (p : ℕ → ℕ → Bool) (rz : ℕ → ℕ) (aLst aCnt : ℕ) (Wt : List ℕ) (S : ℕ) (σ : St) (k : ℕ) (τ : St) :
    Prop :=
  (∀ j < k, τ.arr aCnt j = (passL p rz j).length) ∧
  (∀ j < k, ∀ i < (passL p rz j).length, τ.arr aLst (j * S + i) = (passL p rz j).getD i 0) ∧
  (∀ y, y ∉ lW Wt → τ.reg y = σ.reg y) ∧ (∀ a, a ≠ aLst → a ≠ aCnt → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos

section
variable {E : Env}

set_option maxHeartbeats 4000000 in
theorem listB_step (t : Cm) (aLst aCnt : ℕ) (Wt : List ℕ) (p : ℕ → ℕ → Bool) (rz : ℕ → ℕ) (q S Ct : ℕ)
    (σ σj : St) (hT : TestOK E t aLst aCnt Wt p rz q Ct σ)
    (hWt : rPj ∉ Wt ∧ rPr ∉ Wt ∧ kC ∉ Wt ∧ kBase ∉ Wt ∧ kRzj ∉ Wt)
    (j : ℕ) (hjq : j < q) (hrz : rz j ≤ S) (hw : (q + 1) * (S + 1) < 2 ^ E.w)
    (hA : E.A * (q * (S + 1) + 1) ≤ 2 ^ (E.w - 1))
    (fj : ∀ y, y ∉ lW Wt → σj.reg y = σ.reg y) (aj : ∀ a, a ≠ aLst → a ≠ aCnt → σj.arr a = σ.arr a)
    (pj : σj.pos = σ.pos) (k : ℕ) (hk : k < rz j) (τ : St) (hI : LbI p aLst Wt j S (rz j) σj k τ) :
    Runs E (listB t aLst) (τ.set rPr k) fun τ' c => c ≤ Ct + 20 ∧ LbI p aLst Wt j S (rz j) σj (k + 1) τ' := by
  obtain ⟨iC, iE, iF, iB, iR, iJ, iLo, iA, iP⟩ := hI
  obtain ⟨w1, w2, w3, w4, w5⟩ := hWt
  have hlen := length_filter_range_le (p j) k
  have hjS : j * S + S ≤ q * S := by
    have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hjq); rw [Nat.succ_mul] at this; exact this
  have hqS : q * S + q + S + 1 = (q + 1) * (S + 1) := by ring
  unfold listB
  refine runs_seq ((hT (τ.set rPr k) (fun y hy => ?_) (fun a h1 h2 => ?_) (by simp [iP, pj]) j hjq k hk
    (by rw [St.set_reg, if_neg (by decide), iJ]) (by simp)).mono ?_)
  · rw [St.set_reg, if_neg (not_lW hy).2.1, iF y hy, fj y hy]
  · rw [St.set_arr, iA a h1, aj a h1 h2]
  intro τ1 c1 ⟨hc1, hps, hfr1, ha1, hp1⟩
  have tC : τ1.reg kC = ((List.range k).filter (p j)).length := by rw [hfr1 _ w3]; simp [iC]
  have tB : τ1.reg kBase = j * S := by rw [hfr1 _ w4]; simp [iB]
  have tR : τ1.reg rPr = k := by rw [hfr1 _ w2]; simp
  have tZ : τ1.reg kRzj = rz j := by rw [hfr1 _ w5]; simp [iR]
  have tJ : τ1.reg rPj = j := by rw [hfr1 _ w1]; simp [iJ]
  have tA : ∀ a i, τ1.arr a i = τ.arr a i := by intro a i; rw [ha1]; rfl
  have tF : ∀ y, y ∉ lW Wt → τ1.reg y = σj.reg y := fun y hy => by
    rw [hfr1 y (not_lW hy).2.2.2.2.2, St.set_reg, if_neg (not_lW hy).2.1, iF y hy]
  have h1w : 1 < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) hw
  have hfs := filter_range_succ (p j) k
  by_cases hpk : p j k = true
  · rw [hpk, if_pos rfl] at hfs
    refine runs_ite (by okt [hps, hpk]; omega) (by okt []; omega) (fun h => by simp [hps, hpk] at h) (fun _ => ?_)
    have hAi : E.A * (j * S + ((List.range k).filter (p j)).length + 1) ≤ 2 ^ (E.w - 1) :=
      le_trans (Nat.mul_le_mul_left _ (by nlinarith)) hA
    refine runs_sto_seq (by okt [tB, tC]; omega) (by okt [tR]; omega) (by okt [tB, tC]; exact hAi) ?_
    refine runs_asg (by okt [tC]; omega) ?_
    okt [tB, tC, tR]
    refine ⟨by simp only [ecost, cc_one]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [St.set_reg, St.set_arr, St.setA_arr, St.setA_reg, St.set_pos, St.setA_pos]
    · simp [hfs]
    · intro i hi
      rw [hfs] at hi ⊢
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < ((List.range k).filter (p j)).length
      · rw [if_neg (by omega), tA, iE i hil]; simp [List.getElem?_append_left hil]
      · have : i = ((List.range k).filter (p j)).length := by omega
        subst this; simp
    · intro y hy; rw [if_neg (not_lW hy).2.2.1, tF y hy]
    · simp [tB]
    · simp [tZ]
    · simp [tJ]
    · intro i hi; rw [if_neg (by omega), tA, iLo i hi]
    · intro a ha; funext i; simp [ha, tA, iA a ha]
    · simp [hp1, iP]
  · have hpf : p j k = false := by simpa using hpk
    rw [hpf] at hfs; simp only [Bool.false_eq_true, if_false, List.append_nil] at hfs
    simp only [hpf, Bool.false_eq_true, if_false] at hps
    refine runs_ite (by okt [hps]; omega) (by okt []; omega) (fun _ => runs_skip ?_)
      (fun h => by simp [hps] at h)
    refine ⟨by simp only [ecost, cc_one]; omega, ?_, ?_, ?_, tB, tZ, tJ, ?_, ?_, ?_⟩
    · rw [tC, hfs]
    · intro i hi; rw [hfs] at hi ⊢; rw [tA, iE i hi]
    · exact tF
    · intro i hi; rw [tA, iLo i hi]
    · intro a ha; funext i; rw [tA, iA a ha]
    · rw [hp1]; simp [iP]

set_option maxHeartbeats 4000000 in
theorem listC_step (t : Cm) (aLst aCnt aRZ : ℕ) (Wt : List ℕ) (p : ℕ → ℕ → Bool) (rz : ℕ → ℕ) (q S Ct : ℕ)
    (σ : St) (hT : TestOK E t aLst aCnt Wt p rz q Ct σ)
    (hWt : rPj ∉ Wt ∧ rPr ∉ Wt ∧ kC ∉ Wt ∧ kBase ∉ Wt ∧ kRzj ∉ Wt) (hkS : kS ∉ Wt)
    (hS : σ.reg kS = S) (hRZ : ∀ j < q, σ.arr aRZ j = rz j) (hrz : ∀ j < q, rz j ≤ S)
    (hw : (q + 1) * (S + 1) < 2 ^ E.w) (hA : E.A * (q * (S + 1) + 1) ≤ 2 ^ (E.w - 1))
    (d1 : aLst ≠ aCnt) (d2 : aRZ ≠ aLst) (d3 : aRZ ≠ aCnt)
    (k : ℕ) (hk : k < q) (τ : St) (hI : LsI p rz aLst aCnt Wt S σ k τ) :
    Runs E (listC t aLst aCnt aRZ) (τ.set rPj k) fun τ' c =>
      c ≤ S * (Ct + 23) + 20 ∧ LsI p rz aLst aCnt Wt S σ (k + 1) τ' := by
  obtain ⟨oC, oE, oF, oA, oP⟩ := hI
  have hrk := hrz k hk
  have hqS : q * S + q + S + 1 = (q + 1) * (S + 1) := by ring
  have hkS' : k * S + S ≤ q * S := by
    have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hk); rw [Nat.succ_mul] at this; exact this
  have tRZ : τ.arr aRZ k = rz k := by rw [oA aRZ d2 d3, hRZ k hk]
  have tS : τ.reg kS = S := by
    rw [oF kS (by simp only [lW, List.mem_cons, not_or]; exact ⟨by decide, by decide, by decide, by decide,
      by decide, hkS⟩)]; exact hS
  have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by nlinarith)) hA
  unfold listC
  refine runs_asg_seq (by okt [tRZ]; refine ⟨by omega, ?_, by omega⟩; exact hAk) ?_
  okt [tRZ]
  refine runs_asg_seq (by okt [tS]; refine ⟨by omega, by omega, by nlinarith⟩) ?_
  okt [tS]
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_gen fun σj hσj => ?_
  have fj : ∀ y, y ∉ lW Wt → σj.reg y = σ.reg y := fun y hy => by
    obtain ⟨h1, -, h3, h4, h5, -⟩ := not_lW hy
    rw [← hσj]; simp only [St.set_reg, if_neg h1, if_neg h3, if_neg h4, if_neg h5]; exact oF y hy
  have aj0 : σj.arr = τ.arr := by rw [← hσj]; rfl
  have aj : ∀ a, a ≠ aLst → a ≠ aCnt → σj.arr a = σ.arr a := fun a h1 h2 => by rw [aj0, oA a h1 h2]
  have pj : σj.pos = σ.pos := by rw [← hσj]; exact oP
  have sZ : σj.reg kRzj = rz k := by rw [← hσj]; simp
  have sB : σj.reg kBase = k * S := by rw [← hσj]; simp
  have sJ : σj.reg rPj = k := by rw [← hσj]; simp
  have sC : σj.reg kC = 0 := by rw [← hσj]; simp
  clear hσj
  refine runs_rep_seq (by rw [sZ]; omega) (Ct + 20) (LbI p aLst Wt k S (rz k) σj) ?_ ?_ ?_
  · exact ⟨by simp [sC], fun i hi => by simp at hi, fun y _ => rfl, sB, sZ, sJ, fun i _ => rfl, fun a _ => rfl,
      rfl⟩
  · intro i hi τ' hI'
    rw [sZ] at hi
    exact listB_step t aLst aCnt Wt p rz q S Ct σ σj hT hWt k hk hrk hw hA fj aj pj i hi τ' hI'
  · intro τ3 hI3
    rw [sZ] at hI3 ⊢
    obtain ⟨iC, iE, iF, iB, iR, iJ, iLo, iA, iP⟩ := hI3
    have hlen := length_filter_range_le (p k) (rz k)
    refine runs_sto (by okt [iJ]; omega) (by okt [iC]; omega) (by okt [iJ]; exact hAk) ?_
    okt [iJ, iC]
    intro c' hc'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : rz k * (Ct + 20 + 3) ≤ S * (Ct + 23) := Nat.mul_le_mul_right _ hrk
      simp only [ecost, cc_zero]; omega
    · intro j hj
      simp only [St.setA_arr, St.set_arr]
      by_cases hjk : j = k
      · subst hjk; simp [passL]
      · rw [if_neg (by tauto), iA aCnt d1.symm, aj0, oC j (by omega)]
    · intro j hj i hi
      simp only [St.setA_arr, St.set_arr]
      rw [if_neg (by tauto)]
      by_cases hjk : j = k
      · subst hjk; exact iE i hi
      · have hjl : j < k := by omega
        have h1 : (passL p rz j).length ≤ S := le_trans (length_filter_range_le _ _) (hrz j (by omega))
        have h2 : j * S + S ≤ k * S := by
          have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hjl); rw [Nat.succ_mul] at this; exact this
        rw [iLo _ (by omega), aj0, oE j hjl i hi]
    · intro y hy
      simp only [St.setA_reg, St.set_reg]
      rw [if_neg (not_lW hy).2.1, iF y hy, fj y hy]
    · intro a h1 h2
      funext i
      simp only [St.setA_arr, St.set_arr]
      rw [if_neg (by tauto), iA a h1, aj a h1 h2]
    · simp [iP, pj]

set_option maxHeartbeats 4000000 in
/-- The list loop: `aCnt[j] = |passL j|`, `aLst[j S + i] = (passL j)[i]` for `j < q`. -/
theorem listsC_run (t : Cm) (aLst aCnt aRZ : ℕ) (Wt : List ℕ) (p : ℕ → ℕ → Bool) (rz : ℕ → ℕ) (q S Ct : ℕ)
    (σ : St) (hT : TestOK E t aLst aCnt Wt p rz q Ct σ)
    (hWt : rPj ∉ Wt ∧ rPr ∉ Wt ∧ kC ∉ Wt ∧ kBase ∉ Wt ∧ kRzj ∉ Wt) (hkS : kS ∉ Wt)
    (hq : σ.reg rQ = q) (hS : σ.reg kS = S) (hRZ : ∀ j < q, σ.arr aRZ j = rz j) (hrz : ∀ j < q, rz j ≤ S)
    (hw : (q + 1) * (S + 1) < 2 ^ E.w) (hA : E.A * (q * (S + 1) + 1) ≤ 2 ^ (E.w - 1))
    (d1 : aLst ≠ aCnt) (d2 : aRZ ≠ aLst) (d3 : aRZ ≠ aCnt) :
    Runs E (listsC t aLst aCnt aRZ) σ fun τ c => c ≤ q * (S * (Ct + 23) + 23) + 3 ∧
      (∀ j < q, τ.arr aCnt j = (passL p rz j).length) ∧
      (∀ j < q, ∀ i (hi : i < (passL p rz j).length), τ.arr aLst (j * S + i) = (passL p rz j)[i]) ∧
      (∀ y, y ∉ lW Wt → τ.reg y = σ.reg y) ∧ (∀ a, a ≠ aLst → a ≠ aCnt → τ.arr a = σ.arr a) ∧
      τ.pos = σ.pos := by
  have hqw : q < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) hw
  unfold listsC
  refine runs_rep (by rw [hq]; exact hqw) (S * (Ct + 23) + 20) (LsI p rz aLst aCnt Wt S σ) ?_ ?_ ?_
  · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
      fun y _ => rfl, fun a _ _ => rfl, rfl⟩
  · intro k hk τ hI
    rw [hq] at hk
    exact listC_step t aLst aCnt aRZ Wt p rz q S Ct σ hT hWt hkS hS hRZ hrz hw hA d1 d2 d3 k hk τ hI
  · intro τ c hc hI
    rw [hq] at hc hI ⊢
    obtain ⟨oC, oE, oF, oA, oP⟩ := hI
    refine ⟨by omega, fun j hj => by simp [oC j hj], fun j hj i hi => ?_, fun y hy => ?_,
      fun a h1 h2 => by simp [oA a h1 h2], by simp [oP]⟩
    · simp only [St.set_arr]; rw [oE j hj i hi]; simp [List.getElem?_eq_getElem hi]
    · rw [St.set_reg, if_neg (not_lW hy).1, oF y hy]

end
end SS.Fast.Impl.HL
