import Submission.Fast.HL.ProdList
import Submission.Fast.HL.Sqrt

/-!
# Product enumeration on the machine

`prodC aCnt aLst aOut`: lists `L j` (`j < q`) given by lengths `aCnt[j]` and entries `aLst[j S + i]`; appends to
`aOut` (current length `m0`) the first `M = min (∏_j |L j|) (CAP + 1 - m0)` values `K0 + W0 · key_k`, where
`key_k = ProdM.keyAt R L q k` is the `k`-th key of `ProdM.pk R q L` (odometer order, digit `0` fastest); the
saturated count `min (∏_j |L j|) (CAP + 1)` is left in `gN` and the new length `m0 + M` in `gM0`.
Registers 800–817.
-/

namespace SS.Fast.Impl.HL

open ProdM

scoped notation "gQ" => (800 : ℕ)
scoped notation "gS" => (801 : ℕ)
scoped notation "gR" => (802 : ℕ)
scoped notation "gW" => (803 : ℕ)
scoped notation "gK" => (804 : ℕ)
scoped notation "gCap" => (805 : ℕ)
scoped notation "gM0" => (806 : ℕ)
scoped notation "gJ" => (807 : ℕ)
scoped notation "gP" => (808 : ℕ)
scoped notation "gM" => (809 : ℕ)
scoped notation "gT" => (810 : ℕ)
scoped notation "gA" => (811 : ℕ)
scoped notation "gPw" => (812 : ℕ)
scoped notation "gPr" => (813 : ℕ)
scoped notation "gC" => (814 : ℕ)
scoped notation "gN" => (815 : ℕ)
scoped notation "gB" => (816 : ℕ)
scoped notation "gLm" => (817 : ℕ)

/-- `x := min x B`. -/
def minC (x : ℕ) : Cm := .ite (.r x) (.r gB) .skip (.asg x (.r gB))

def satB (aCnt : ℕ) : Cm := .seq (.asg gP (.bin .mul (.r gP) (.ld aCnt (.r gJ)))) (minC gP)

/-- The digit's entry times the power, added to the key. -/
def eAcc (aLst : ℕ) : Ex :=
  .bin .add (.r gA) (.bin .mul
    (.ld aLst (.bin .add (.bin .mul (.r gJ) (.r gS)) (.bin .rem (.bin .div (.r gT) (.r gPr)) (.r gC)))) (.r gPw))

def digB (aCnt aLst : ℕ) : Cm :=
  .seq (.asg gC (.ld aCnt (.r gJ))) (.seq (.asg gA (eAcc aLst)) (.seq (.asg gPw (.bin .mul (.r gPw) (.r gR)))
    (.seq (.asg gPr (.bin .mul (.r gPr) (.r gC))) (minC gPr))))

def keyB (aCnt aLst aOut : ℕ) : Cm :=
  .seq (.asg gA (.k 0)) (.seq (.asg gPw (.k 1)) (.seq (.asg gPr (.k 1)) (.seq (.rep gJ gQ (digB aCnt aLst))
    (.sto aOut (.bin .add (.r gM0) (.r gT)) (.bin .add (.r gK) (.bin .mul (.r gW) (.r gA)))))))

def minM : Cm := .ite (.r gN) (.r gLm) (.asg gM (.r gN)) (.asg gM (.r gLm))

def prodC (aCnt aLst aOut : ℕ) : Cm :=
  .seq (.asg gB (.bin .add (.r gCap) (.k 1))) (.seq (.asg gP (.k 1)) (.seq (.rep gJ gQ (satB aCnt))
  (.seq (.asg gN (.r gP)) (.seq (.asg gLm (.bin .sub (.r gB) (.r gM0)))
  (.seq minM
  (.seq (.rep gT gM (keyB aCnt aLst aOut)) (.asg gM0 (.bin .add (.r gM0) (.r gM)))))))))

section
variable {E : Env}

theorem St.set_self (τ : St) (x : ℕ) : τ.set x (τ.reg x) = τ := by
  cases τ; simp only [St.set]; congr 1; funext y; split_ifs with h <;> [rw [h]; rfl]

theorem minC_den (τ : St) (x v B : ℕ) (hx : τ.reg x = v) (hB : τ.reg gB = B) (hv : v < 2 ^ E.w)
    (hBw : B < 2 ^ E.w) : ∃ c, den E (minC x) τ = (.ok (τ.set x (min v B)), c) ∧ c ≤ 6 := by
  by_cases h : v < B
  · refine ⟨3, ?_, by norm_num⟩
    rw [minC, den_ite_lt (by rfl) (by rfl) (ev_r' hx hv) (ev_r' hB hBw) h, min_eq_left h.le, ← hx,
      St.set_self]
    simp [den]
  · refine ⟨6, ?_, le_refl _⟩
    rw [minC, den_ite_ge (by rfl) (by rfl) (ev_r' hx hv) (ev_r' hB hBw) h, min_eq_right (by omega),
      den_asg_eq (by rfl) (ev_r' hB hBw) hBw]
    simp [ecost]


theorem A_lt {x : ℕ} (hA : 1 ≤ E.A) (h : E.A * (x + 1) ≤ 2 ^ (E.w - 1)) : x < 2 ^ E.w := by
  have h1 : x + 1 ≤ E.A * (x + 1) := Nat.le_mul_of_pos_left _ hA
  have h2 : 2 ^ (E.w - 1) ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  omega

theorem satB_den (aCnt : ℕ) (τ : St) (j P B c S : ℕ) (hJ : τ.reg gJ = j) (hP : τ.reg gP = P) (hPB : P ≤ B)
    (hB : τ.reg gB = B) (hc : τ.arr aCnt j = c) (hcS : c ≤ S) (hBS : B * (S + 1) < 2 ^ E.w)
    (hA : 1 ≤ E.A) (hidx : E.A * (j + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ c', den E (satB aCnt) τ = (.ok (τ.set gP (min (P * c) B)), c') ∧ c' ≤ 13 := by
  have hjw : j < 2 ^ E.w := A_lt hA hidx
  have hPc : P * c < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul hPB (by omega)) hBS
  have hBw : B < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right B (by omega)) hBS
  have hPw : P < 2 ^ E.w := by omega
  have hev : ev E τ (.bin .mul (.r gP) (.ld aCnt (.r gJ))) = P * c :=
    ev_mul (ev_r' hP hPw) (by rw [ev_ld (ev_r' hJ hjw), hc]) hPc
  have hsf : sf E τ (.bin .mul (.r gP) (.ld aCnt (.r gJ))) = true := by
    simp [sf, ev_r' hJ hjw, hidx]
  obtain ⟨c2, h2, hc2⟩ := minC_den (E := E) (τ.set gP (P * c)) gP (P * c) B (by simp) (by simp [hB]) hPc hBw
  refine ⟨ecost (.bin .mul (.r gP) (.ld aCnt (.r gJ))) + 1 + c2, ?_, ?_⟩
  · rw [satB, den_seq (den_asg_eq hsf hev hPc) h2, St.set_set]
  · simp only [ecost_bin, ecost_r, ecost_ld]; omega

/-- The saturated product loop. -/
theorem satL_den (aCnt : ℕ) (L : ℕ → List ℕ) (σ : St) (q B S : ℕ) (hQ : σ.reg gQ = q) (hQw : q < 2 ^ E.w)
    (hP : σ.reg gP = 1) (hB : σ.reg gB = B) (hB1 : 1 ≤ B) (hcnt : ∀ j < q, σ.arr aCnt j = (L j).length)
    (hLS : ∀ j < q, (L j).length ≤ S) (hBS : B * (S + 1) < 2 ^ E.w) (hA : 1 ≤ E.A)
    (hidx : E.A * (q + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E (.rep gJ gQ (satB aCnt)) σ = (.ok τ, c) ∧ c ≤ q * 16 + 3 ∧ τ.reg gP = min (pre L q) B ∧
      (∀ y, y ≠ gP → y ≠ gJ → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := satB aCnt) (c := gJ) (n := gQ) (by rw [hQ]; exact hQw) 13
    (fun j τ => τ.reg gP = min (pre L j) B ∧ (∀ y, y ≠ gP → y ≠ gJ → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧
      τ.pos = σ.pos)
    ⟨by rw [hP, pre_zero, min_eq_left hB1], fun _ _ _ => rfl, rfl, rfl⟩
    (by
      intro j hj τ ⟨h1, h2, h3, h4⟩
      rw [hQ] at hj
      obtain ⟨c1, hd, hc1⟩ := satB_den (E := E) aCnt (τ.set gJ j) j (min (pre L j) B) B (L j).length S
        (by simp) (by simp [h1]) (min_le_right _ _) (by simp [h2 gB (by decide) (by decide), hB])
        (by simp [h3, hcnt j hj]) (hLS j hj) hBS hA (le_trans (Nat.mul_le_mul_left _ (by omega)) hidx)
      refine ⟨_, c1, hd, hc1, by simp [sat_succ], fun y hy1 hy2 => ?_, by simp [h3], by simp [h4]⟩
      simp [hy1, hy2, h2 y hy1 hy2])
  obtain ⟨h1, h2, h3, h4⟩ := hI
  rw [hQ] at hr hc h1
  refine ⟨_, c', hr, hc, by simp [h1], fun y hy1 hy2 => by simp [hy2, h2 y hy1 hy2], by simp [h3],
    by simp [h4]⟩

theorem pre_pos_len (L : ℕ → List ℕ) (q j : ℕ) (hq : 0 < pre L q) (hj : j < q) : 0 < (L j).length := by
  have : pre L q ≠ 0 := by omega
  simp only [pre, Finset.prod_ne_zero_iff, Finset.mem_range] at this
  exact Nat.pos_of_ne_zero (this j hj)

theorem mod_acc (a x b M : ℕ) : (a % M + x * (b % M) % M) % M = (a + x * b) % M := by
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

set_option maxHeartbeats 1000000 in
/-- One digit of the key. -/
theorem digB_den (aCnt aLst : ℕ) (L : ℕ → List ℕ) (τ : St) (j k S R B : ℕ) (hJ : τ.reg gJ = j) (hT : τ.reg gT = k)
    (hPr : τ.reg gPr = min (pre L j) B) (hAc : τ.reg gA = part R L k j % 2 ^ E.w)
    (hPw : τ.reg gPw = R ^ j % 2 ^ E.w) (hS : τ.reg gS = S) (hR : τ.reg gR = R) (hRw : R < 2 ^ E.w)
    (hB : τ.reg gB = B) (hc : τ.arr aCnt j = (L j).length)
    (hl : ∀ i (hi : i < (L j).length), τ.arr aLst (j * S + i) = (L j)[i]) (hc0 : 0 < (L j).length)
    (hLS : (L j).length ≤ S) (hkB : k < B) (hBS : B * (S + 1) < 2 ^ E.w) (hA : 1 ≤ E.A)
    (hidx : E.A * ((j + 1) * S + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ' c, den E (digB aCnt aLst) τ = (.ok τ', c) ∧ c ≤ 36 ∧ τ'.reg gA = part R L k (j + 1) % 2 ^ E.w ∧
      τ'.reg gPw = R ^ (j + 1) % 2 ^ E.w ∧ τ'.reg gPr = min (pre L (j + 1)) B ∧
      (∀ y, y ≠ gA → y ≠ gPw → y ≠ gPr → y ≠ gC → τ'.reg y = τ.reg y) ∧ τ'.arr = τ.arr ∧ τ'.pos = τ.pos := by
  set c := (L j).length with hcdef
  set P := min (pre L j) B with hPdef
  have hBw : B < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right B (by omega)) hBS
  have hSw : S < 2 ^ E.w := by
    have : S + 1 ≤ B * (S + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hcw : c < 2 ^ E.w := by omega
  have hidx' : E.A * (j + 1) ≤ 2 ^ (E.w - 1) :=
    le_trans (Nat.mul_le_mul_left _ (by nlinarith)) hidx
  have hjw : j < 2 ^ E.w := A_lt hA hidx'
  have hkw : k < 2 ^ E.w := by omega
  have hPB : P ≤ B := min_le_right _ _
  have hPw' : P < 2 ^ E.w := by omega
  -- step 1
  have e1 : ev E τ (.ld aCnt (.r gJ)) = c := by rw [ev_ld (ev_r' hJ hjw), hc]
  have s1 : sf E τ (.ld aCnt (.r gJ)) = true := by simp [sf, ev_r' hJ hjw, hidx']
  set τ1 := τ.set gC c with hτ1
  -- step 2
  set d := (k / pre L j) % c with hd
  have hdc : d < c := Nat.mod_lt _ hc0
  have hkP : k / P = k / pre L j := div_sat L B j k hkB
  have hjS : j * S + d < 2 ^ E.w := by
    have : j * S + d + 1 ≤ (j + 1) * S + 1 := by nlinarith
    exact A_lt hA (le_trans (Nat.mul_le_mul_left _ this) hidx)
  have hjSm : j * S < 2 ^ E.w := by omega
  have eI0 : ev E τ1 (.bin .add (.bin .mul (.r gJ) (.r gS)) (.bin .rem (.bin .div (.r gT) (.r gPr)) (.r gC))) =
      j * S + (k / P) % c := by
    have r1 : ∀ y v, y ≠ gC → τ.reg y = v → τ1.reg y = v := fun y v hy h => by
      rw [hτ1, St.set_reg, if_neg hy]; exact h
    refine ev_add (ev_mul (ev_r' (r1 _ _ (by decide) hJ) hjw) (ev_r' (r1 _ _ (by decide) hS) hSw) hjSm)
      (ev_rem (ev_div (ev_r' (r1 _ _ (by decide) hT) hkw) (ev_r' (r1 _ _ (by decide) hPr) hPw'))
        (ev_r' (show τ1.reg gC = c by rw [hτ1, St.set_reg, if_pos rfl]) hcw)) ?_
    rw [hkP]; exact hjS
  have eI : ev E τ1 (.bin .add (.bin .mul (.r gJ) (.r gS)) (.bin .rem (.bin .div (.r gT) (.r gPr)) (.r gC))) =
      j * S + d := by rw [eI0, hkP]
  have hxv : τ1.arr aLst (j * S + d) = (L j).getD d 0 := by
    rw [List.getD_eq_getElem _ _ hdc]; exact hl d hdc
  set x := (L j).getD d 0 with hx
  set A' := (part R L k j + x * R ^ j) % 2 ^ E.w with hA'
  have e2 : ev E τ1 (eAcc aLst) = A' := by
    show opv E.w .add (ev E τ1 (.r gA)) (opv E.w .mul (τ1.arr aLst (ev E τ1 _)) (ev E τ1 (.r gPw))) = _
    rw [eI, hxv]
    have ha : τ1.reg gA = part R L k j % 2 ^ E.w := by rw [hτ1, St.set_reg, if_neg (by decide)]; exact hAc
    have hb : τ1.reg gPw = R ^ j % 2 ^ E.w := by rw [hτ1, St.set_reg, if_neg (by decide)]; exact hPw
    show opv E.w .add (τ1.reg gA % 2 ^ E.w) (opv E.w .mul x (τ1.reg gPw % 2 ^ E.w)) = A'
    rw [ha, hb]
    simp only [opv, Nat.mod_mod]
    exact Nat.ModEq.add (Nat.mod_modEq _ _) ((Nat.mod_modEq _ _).trans (Nat.ModEq.mul_left x (Nat.mod_modEq _ _)))
  have s2 : sf E τ1 (eAcc aLst) = true := by
    have hb : E.A * (j * S + d + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by nlinarith)) hidx
    show (true && ((sf E τ1 (.bin .add (.bin .mul (.r gJ) (.r gS)) (.bin .rem (.bin .div (.r gT) (.r gPr)) (.r gC)))
      && decide (E.A * (ev E τ1 (.bin .add (.bin .mul (.r gJ) (.r gS))
        (.bin .rem (.bin .div (.r gT) (.r gPr)) (.r gC))) + 1) ≤ 2 ^ (E.w - 1))) && true)) = true
    rw [eI]
    simp only [Bool.true_and, Bool.and_true, decide_eq_true hb]
    rfl
  have hA'w : A' < 2 ^ E.w := Nat.mod_lt _ (by positivity)
  set τ2 := τ1.set gA A' with hτ2
  -- step 3
  set W' := R ^ (j + 1) % 2 ^ E.w with hW'
  have e3 : ev E τ2 (.bin .mul (.r gPw) (.r gR)) = W' := by
    simp only [ev, opv, hτ2, hτ1, St.set_reg, if_neg (show (812 : ℕ) ≠ 811 by decide),
      if_neg (show (812 : ℕ) ≠ 814 by decide), if_neg (show (802 : ℕ) ≠ 811 by decide),
      if_neg (show (802 : ℕ) ≠ 814 by decide), hPw, hR, Nat.mod_mod, Nat.mod_eq_of_lt hRw, hW', pow_succ]
    rw [Nat.mod_mul_mod]
  set τ3 := τ2.set gPw W' with hτ3
  -- step 4
  have hPc : P * c < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul hPB (by omega)) hBS
  have e4 : ev E τ3 (.bin .mul (.r gPr) (.r gC)) = P * c :=
    ev_mul (ev_r' (by simp [hτ3, hτ2, hτ1, hPr]) hPw') (ev_r' (by simp [hτ3, hτ2, hτ1]) hcw) hPc
  set τ4 := τ3.set gPr (P * c) with hτ4
  obtain ⟨c5, h5, hc5⟩ := minC_den (E := E) τ4 gPr (P * c) B (by simp [hτ4])
    (by simp [hτ4, hτ3, hτ2, hτ1, hB]) hPc hBw
  refine ⟨τ4.set gPr (min (P * c) B), (ecost (.ld aCnt (.r gJ)) + 1) + ((ecost (eAcc aLst) + 1) +
    ((ecost (.bin .mul (.r gPw) (.r gR)) + 1) + ((ecost (.bin .mul (.r gPr) (.r gC)) + 1) + c5))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [digB, den_seq (den_asg_eq s1 e1 hcw) (den_seq (den_asg_eq s2 e2 hA'w)
      (den_seq (den_asg_eq (by rfl) e3 (Nat.mod_lt _ (by positivity)))
        (den_seq (den_asg_eq (by rfl) e4 hPc) h5)))]
  · simp only [eAcc, ecost_bin, ecost_r, ecost_ld]; omega
  · simp [hτ4, hτ3, hτ2, hA', part_succ, hx, hd, hcdef]
  · simp [hτ4, hτ3, hτ2, hW']
  · simp [hτ4, sat_succ, hPdef, hcdef]
  · intro y h1 h2 h3 h4; simp [hτ4, hτ3, hτ2, hτ1, h1, h2, h3, h4]
  · simp [hτ4, hτ3, hτ2, hτ1]
  · simp [hτ4, hτ3, hτ2, hτ1]

/-- The digit loop: the key of index `k`. -/
theorem digL_den (aCnt aLst : ℕ) (L : ℕ → List ℕ) (τ0 : St) (q k S R B : ℕ) (hQ : τ0.reg gQ = q)
    (hQw : q < 2 ^ E.w) (hT : τ0.reg gT = k) (hA0 : τ0.reg gA = 0) (hPw0 : τ0.reg gPw = 1 % 2 ^ E.w)
    (hPr0 : τ0.reg gPr = 1) (hS : τ0.reg gS = S) (hR : τ0.reg gR = R) (hRw : R < 2 ^ E.w) (hB : τ0.reg gB = B)
    (hB1 : 1 ≤ B) (hc : ∀ j < q, τ0.arr aCnt j = (L j).length)
    (hl : ∀ j < q, ∀ i (hi : i < (L j).length), τ0.arr aLst (j * S + i) = (L j)[i])
    (hLS : ∀ j < q, (L j).length ≤ S) (hk : k < pre L q) (hkB : k < B) (hBS : B * (S + 1) < 2 ^ E.w)
    (hA : 1 ≤ E.A) (hidx : E.A * (q * S + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E (.rep gJ gQ (digB aCnt aLst)) τ0 = (.ok τ, c) ∧ c ≤ q * 39 + 3 ∧
      τ.reg gA = keyAt R L q k % 2 ^ E.w ∧
      (∀ y, y ≠ gA → y ≠ gPw → y ≠ gPr → y ≠ gC → y ≠ gJ → τ.reg y = τ0.reg y) ∧ τ.arr = τ0.arr ∧
      τ.pos = τ0.pos := by
  have hq0 : 0 < pre L q := by omega
  obtain ⟨τ, c', hr, hc', hI⟩ := rep_inv (E := E) (s := digB aCnt aLst) (c := gJ) (n := gQ) (by rw [hQ]; exact hQw)
    36 (fun j τ => τ.reg gA = part R L k j % 2 ^ E.w ∧ τ.reg gPw = R ^ j % 2 ^ E.w ∧
      τ.reg gPr = min (pre L j) B ∧
      (∀ y, y ≠ gA → y ≠ gPw → y ≠ gPr → y ≠ gC → y ≠ gJ → τ.reg y = τ0.reg y) ∧ τ.arr = τ0.arr ∧
      τ.pos = τ0.pos)
    ⟨by simp [hA0, part], by simp [hPw0], by rw [hPr0, pre_zero, min_eq_left hB1], fun _ _ _ _ _ _ => rfl,
      rfl, rfl⟩
    (by
      intro j hj τ ⟨h1, h2, h3, h4, h5, h6⟩
      rw [hQ] at hj
      have fr : ∀ y, y ≠ gA → y ≠ gPw → y ≠ gPr → y ≠ gC → y ≠ gJ → (τ.set gJ j).reg y = τ0.reg y :=
        fun y a b c d e => by simp [e, h4 y a b c d e]
      obtain ⟨τ', c1, hd, hc1, g1, g2, g3, g4, g5, g6⟩ := digB_den (E := E) aCnt aLst L (τ.set gJ j) j k S R B
        (by simp) (by rw [fr 810 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hT) (by simp [h3])
        (by simp [h1]) (by simp [h2]) (by rw [fr 801 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hS)
        (by rw [fr 802 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hR) hRw
        (by rw [fr 816 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hB)
        (by simp [h5, hc j hj]) (fun i hi => by simp [h5, hl j hj i hi]) (pre_pos_len L q j hq0 hj)
        (hLS j hj) hkB hBS hA (le_trans (Nat.mul_le_mul_left _ (by
          have : (j + 1) * S ≤ q * S := Nat.mul_le_mul_right _ hj; omega)) hidx)
      refine ⟨τ', c1, hd, hc1, g1, g2, g3, fun y a b c d e => ?_, by rw [g5]; simp [h5], by rw [g6]; simp [h6]⟩
      rw [g4 y a b c d]; exact fr y a b c d e)
  obtain ⟨h1, -, -, h4, h5, h6⟩ := hI
  rw [hQ] at hr hc' h1
  refine ⟨_, c', hr, hc', by simp [h1, keyAt], fun y a b c d e => by simp [e, h4 y a b c d e], by simp [h5],
    by simp [h6]⟩

theorem den_stoP {σ : St} {a : ℕ} {i v : Ex} {x y : ℕ} (hi : sf E σ i = true) (hv : sf E σ v = true)
    (hx : ev E σ i = x) (hy : ev E σ v = y) (hA : E.A * (x + 1) ≤ 2 ^ (E.w - 1)) :
    den E (.sto a i v) σ = (.ok (σ.setA a x y), ecost i + ecost v + 3) := by
  simp only [den, hi, hv, hx, hy, Bool.and_self, Bool.true_and, decide_eq_true hA, if_true]

/-- One key appended. -/
theorem keyB_den (aCnt aLst aOut : ℕ) (L : ℕ → List ℕ) (τ : St) (q k S R B m0 K0 W0 : ℕ) (hw : 1 ≤ E.w)
    (hQ : τ.reg gQ = q) (hQw : q < 2 ^ E.w) (hT : τ.reg gT = k) (hS : τ.reg gS = S) (hR : τ.reg gR = R)
    (hRw : R < 2 ^ E.w) (hB : τ.reg gB = B) (hB1 : 1 ≤ B) (hM0 : τ.reg gM0 = m0) (hK : τ.reg gK = K0)
    (hKw : K0 < 2 ^ E.w) (hW : τ.reg gW = W0) (hWw : W0 < 2 ^ E.w)
    (hc : ∀ j < q, τ.arr aCnt j = (L j).length)
    (hl : ∀ j < q, ∀ i (hi : i < (L j).length), τ.arr aLst (j * S + i) = (L j)[i])
    (hLS : ∀ j < q, (L j).length ≤ S) (hk : k < pre L q) (hkB : k < B) (hBS : B * (S + 1) < 2 ^ E.w)
    (hA : 1 ≤ E.A) (hidx : E.A * (q * S + 1) ≤ 2 ^ (E.w - 1)) (hidxO : E.A * (m0 + k + 1) ≤ 2 ^ (E.w - 1))
    (hval : K0 + W0 * keyAt R L q k < 2 ^ E.w) :
    ∃ τ' c, den E (keyB aCnt aLst aOut) τ = (.ok τ', c) ∧ c ≤ q * 39 + 24 ∧
      τ'.arr = (τ.setA aOut (m0 + k) (K0 + W0 * keyAt R L q k)).arr ∧
      (∀ y, y ≠ gA → y ≠ gPw → y ≠ gPr → y ≠ gC → y ≠ gJ → τ'.reg y = τ.reg y) ∧ τ'.pos = τ.pos := by
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  set τ3 := ((τ.set gA 0).set gPw 1).set gPr 1 with hτ3
  have fr : ∀ y, y ≠ gA → y ≠ gPw → y ≠ gPr → τ3.reg y = τ.reg y := fun y a b c => by simp [hτ3, a, b, c]
  have D3 := fun y v (h : τ.reg y = v) (a : y ≠ gA) (b : y ≠ gPw) (c : y ≠ gPr) => (fr y a b c).trans h
  obtain ⟨τ4, c4, h4, hc4, g1, g2, g3, g4⟩ := digL_den (E := E) aCnt aLst L τ3 q k S R B
    (D3 _ _ hQ (by decide) (by decide) (by decide)) hQw (D3 _ _ hT (by decide) (by decide) (by decide))
    (by simp [hτ3]) (by simp [hτ3, Nat.mod_eq_of_lt h1w]) (by simp [hτ3])
    (D3 _ _ hS (by decide) (by decide) (by decide)) (D3 _ _ hR (by decide) (by decide) (by decide)) hRw
    (D3 _ _ hB (by decide) (by decide) (by decide)) hB1 (by simpa [hτ3] using hc) (by simpa [hτ3] using hl)
    hLS hk hkB hBS hA hidx
  have r4 : ∀ y v, τ.reg y = v → y ≠ gA → y ≠ gPw → y ≠ gPr → y ≠ gC → y ≠ gJ → τ4.reg y = v :=
    fun y v h a b c d e => by rw [g2 y a b c d e]; exact D3 y v h a b c
  have hiw : m0 + k < 2 ^ E.w := A_lt hA hidxO
  have eI : ev E τ4 (.bin .add (.r gM0) (.r gT)) = m0 + k :=
    ev_add (ev_r' (r4 _ _ hM0 (by decide) (by decide) (by decide) (by decide) (by decide)) (by omega))
      (ev_r' (r4 _ _ hT (by decide) (by decide) (by decide) (by decide) (by decide)) (by omega)) hiw
  have eV : ev E τ4 (.bin .add (.r gK) (.bin .mul (.r gW) (.r gA))) = K0 + W0 * keyAt R L q k := by
    show opv E.w .add (τ4.reg gK % 2 ^ E.w) (opv E.w .mul (τ4.reg gW % 2 ^ E.w) (τ4.reg gA % 2 ^ E.w)) = _
    rw [r4 _ _ hK (by decide) (by decide) (by decide) (by decide) (by decide),
      r4 _ _ hW (by decide) (by decide) (by decide) (by decide) (by decide), g1]
    simp only [opv, Nat.mod_mod]
    rw [← Nat.mod_eq_of_lt hval]
    exact Nat.ModEq.add (Nat.mod_modEq _ _) ((Nat.mod_modEq _ _).trans
      (Nat.ModEq.mul (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)))
  have h5 := den_stoP (E := E) (a := aOut) (σ := τ4) (by rfl) (by rfl) eI eV hidxO
  refine ⟨τ4.setA aOut (m0 + k) (K0 + W0 * keyAt R L q k),
    (ecost (.k 0) + 1) + ((ecost (.k 1) + 1) + ((ecost (.k 1) + 1) + (c4 +
      (ecost (.bin .add (.r gM0) (.r gT)) + ecost (.bin .add (.r gK) (.bin .mul (.r gW) (.r gA))) + 3)))),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [keyB, den_seq (den_asg_eq (by rfl) (ev_k (by positivity)) (by positivity))
      (den_seq (den_asg_eq (by rfl) (ev_k h1w) h1w) (den_seq (den_asg_eq (by rfl) (ev_k h1w) h1w)
        (den_seq h4 h5)))]
  · simp only [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one]; omega
  · ext a i; simp [g3, hτ3]
  · intro y a b c d e; simp only [St.setA_reg]; rw [g2 y a b c d e, fr y a b c]
  · simp [g4, hτ3]

theorem minM_den (τ : St) (a b : ℕ) (ha : τ.reg gN = a) (hb : τ.reg gLm = b) (haw : a < 2 ^ E.w)
    (hbw : b < 2 ^ E.w) : ∃ c, den E minM τ = (.ok (τ.set gM (min a b)), c) ∧ c ≤ 6 := by
  by_cases h : a < b
  · refine ⟨ecost (.r gN) + ecost (.r gLm) + 1 + (ecost (.r gN) + 1), ?_, by simp⟩
    rw [minM, den_ite_lt (by rfl) (by rfl) (ev_r' ha haw) (ev_r' hb hbw) h,
      den_asg_eq (by rfl) (ev_r' ha haw) haw, min_eq_left h.le]
  · refine ⟨ecost (.r gN) + ecost (.r gLm) + 2 + (ecost (.r gLm) + 1), ?_, by simp⟩
    rw [minM, den_ite_ge (by rfl) (by rfl) (ev_r' ha haw) (ev_r' hb hbw) h,
      den_asg_eq (by rfl) (ev_r' hb hbw) hbw, min_eq_right (by omega)]

/-- The key loop. -/
theorem keyL_den (aCnt aLst aOut : ℕ) (L : ℕ → List ℕ) (σ : St) (q S R B m0 K0 W0 M : ℕ) (hw : 1 ≤ E.w)
    (hQ : σ.reg gQ = q) (hQw : q < 2 ^ E.w) (hS : σ.reg gS = S) (hR : σ.reg gR = R)
    (hRw : R < 2 ^ E.w) (hB : σ.reg gB = B) (hB1 : 1 ≤ B) (hM0 : σ.reg gM0 = m0) (hK : σ.reg gK = K0)
    (hKw : K0 < 2 ^ E.w) (hW : σ.reg gW = W0) (hWw : W0 < 2 ^ E.w) (hM : σ.reg gM = M) (hMw : M < 2 ^ E.w)
    (hc : ∀ j < q, σ.arr aCnt j = (L j).length)
    (hl : ∀ j < q, ∀ i (hi : i < (L j).length), σ.arr aLst (j * S + i) = (L j)[i])
    (hLS : ∀ j < q, (L j).length ≤ S) (hMk : M ≤ pre L q) (hMB : M ≤ B) (hBS : B * (S + 1) < 2 ^ E.w)
    (hA : 1 ≤ E.A) (hidx : E.A * (q * S + 1) ≤ 2 ^ (E.w - 1)) (hidxO : E.A * (m0 + M) ≤ 2 ^ (E.w - 1))
    (hOc : aOut ≠ aCnt) (hOl : aOut ≠ aLst)
    (hval : ∀ k < M, K0 + W0 * keyAt R L q k < 2 ^ E.w) :
    ∃ τ c, den E (.rep gT gM (keyB aCnt aLst aOut)) σ = (.ok τ, c) ∧ c ≤ M * (q * 39 + 27) + 3 ∧
      (∀ i < M, τ.arr aOut (m0 + i) = K0 + W0 * keyAt R L q i) ∧
      (∀ i, (i < m0 ∨ m0 + M ≤ i) → τ.arr aOut i = σ.arr aOut i) ∧ (∀ a, a ≠ aOut → τ.arr a = σ.arr a) := by
  obtain ⟨τ, c', hr, hc', hI⟩ := rep_inv (E := E) (s := keyB aCnt aLst aOut) (c := gT) (n := gM)
    (by rw [hM]; exact hMw) (q * 39 + 24)
    (fun k τ => (∀ i < k, τ.arr aOut (m0 + i) = K0 + W0 * keyAt R L q i) ∧
      (∀ i, ¬ (m0 ≤ i ∧ i < m0 + k) → τ.arr aOut i = σ.arr aOut i) ∧ (∀ a, a ≠ aOut → τ.arr a = σ.arr a) ∧
      (∀ y, y ≠ gA → y ≠ gPw → y ≠ gPr → y ≠ gC → y ≠ gJ → y ≠ gT → τ.reg y = σ.reg y))
    ⟨fun i hi => absurd hi (by omega), fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
    (by
      intro k hk τ ⟨h1, h2, h3, h4⟩
      rw [hM] at hk
      have fr : ∀ y v, σ.reg y = v → y ≠ gA → y ≠ gPw → y ≠ gPr → y ≠ gC → y ≠ gJ → y ≠ gT →
          (τ.set gT k).reg y = v := fun y v h a b c d e f => by simp [f, h4 y a b c d e f, h]
      obtain ⟨τ', c1, hd, hc1, g1, g2, -⟩ := keyB_den (E := E) aCnt aLst aOut L (τ.set gT k) q k S R B m0 K0 W0 hw
        (fr _ _ hQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hQw (by simp)
        (fr _ _ hS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fr _ _ hR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hRw
        (fr _ _ hB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hB1
        (fr _ _ hM0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fr _ _ hK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hKw
        (fr _ _ hW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hWw
        (fun j hj => by simp [h3 aCnt (Ne.symm hOc), hc j hj])
        (fun j hj i hi => by simp [h3 aLst (Ne.symm hOl), hl j hj i hi]) hLS (by omega) (by omega) hBS hA hidx
        (le_trans (Nat.mul_le_mul_left _ (by omega)) hidxO) (hval k hk)
      refine ⟨τ', c1, hd, hc1, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [g1]
        simp only [St.setA_arr, St.set_arr]
        by_cases hik : i = k
        · subst hik; simp
        · rw [if_neg (by omega)]; exact h1 i (by omega)
      · intro i hi
        rw [g1]
        simp only [St.setA_arr, St.set_arr]
        rw [if_neg (by omega)]; exact h2 i (by omega)
      · intro a ha
        rw [g1]; funext i
        simp only [St.setA_arr, St.set_arr]
        rw [if_neg (by tauto), h3 a ha]
      · intro y a b c d e f
        rw [g2 y a b c d e]; simp [f, h4 y a b c d e f])
  obtain ⟨h1, h2, h3, -⟩ := hI
  rw [hM] at hr hc' h1 h2
  exact ⟨_, c', hr, hc', fun i hi => by simpa using h1 i hi, fun i hi => by simpa using h2 i (by omega),
    fun a ha => by simpa using h3 a ha⟩

theorem wr_prodC (aCnt aLst aOut y : ℕ) (hy : y < 806 ∨ 817 < y) : y ∉ wr (prodC aCnt aLst aOut) := by
  simp only [prodC, keyB, digB, satB, minC, minM, wr, List.mem_cons, List.mem_append,
    List.not_mem_nil]
  simp only [or_false, false_or, not_or]
  omega

theorem noRnd_prodC (aCnt aLst aOut : ℕ) : noRnd (prodC aCnt aLst aOut) := by
  simp [prodC, keyB, digB, satB, minC, minM, noRnd]

/-- **Product enumeration.** -/
theorem prodC_den (aCnt aLst aOut : ℕ) (L : ℕ → List ℕ) (σ : St) (q S R W0 K0 CAP m0 : ℕ) (hw : 1 ≤ E.w)
    (hQ : σ.reg gQ = q) (hS : σ.reg gS = S) (hR : σ.reg gR = R) (hW : σ.reg gW = W0) (hK : σ.reg gK = K0)
    (hCap : σ.reg gCap = CAP) (hM0 : σ.reg gM0 = m0)
    (hRw : R < 2 ^ E.w) (hWw : W0 < 2 ^ E.w) (hKw : K0 < 2 ^ E.w)
    (hc : ∀ j < q, σ.arr aCnt j = (L j).length)
    (hl : ∀ j < q, ∀ i (hi : i < (L j).length), σ.arr aLst (j * S + i) = (L j)[i])
    (hLS : ∀ j < q, (L j).length ≤ S) (hOc : aOut ≠ aCnt) (hOl : aOut ≠ aLst) (hm0 : m0 ≤ CAP + 1)
    (hCS : (CAP + 1) * (S + 1) < 2 ^ E.w) (hA : 1 ≤ E.A) (hidx : E.A * (q * (S + 1) + 1) ≤ 2 ^ (E.w - 1))
    (hAC : E.A * (CAP + 1) ≤ 2 ^ (E.w - 1))
    (hval : ∀ k < min (pre L q) (CAP + 1 - m0), K0 + W0 * keyAt R L q k < 2 ^ E.w) :
    ∃ τ c, den E (prodC aCnt aLst aOut) σ = (.ok τ, c) ∧
      c ≤ 40 * (min (pre L q) (CAP + 1 - m0) + 1) * (q + 1) ∧
      τ.reg gM0 = m0 + min (pre L q) (CAP + 1 - m0) ∧ τ.reg gN = min (pre L q) (CAP + 1) ∧
      (∀ i < min (pre L q) (CAP + 1 - m0), τ.arr aOut (m0 + i) = K0 + W0 * keyAt R L q i) ∧
      (∀ i, (i < m0 ∨ m0 + min (pre L q) (CAP + 1 - m0) ≤ i) → τ.arr aOut i = σ.arr aOut i) ∧
      (∀ a, a ≠ aOut → τ.arr a = σ.arr a) ∧
      (∀ y, (y < 806 ∨ 817 < y) → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos := by
  set M := min (pre L q) (CAP + 1 - m0) with hMdef
  set B := CAP + 1 with hBdef
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hBw : B < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right B (by omega)) hCS
  have hCw : CAP < 2 ^ E.w := by omega
  have hQw : q < 2 ^ E.w := A_lt hA (le_trans (Nat.mul_le_mul_left _ (by nlinarith)) hidx)
  have hm0w : m0 < 2 ^ E.w := by omega
  have hidxq : E.A * (q + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by nlinarith)) hidx
  have hidxS : E.A * (q * S + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by nlinarith)) hidx
  -- 1, 2
  have e1 : ev E σ (.bin .add (.r gCap) (.k 1)) = B := ev_add (ev_r' hCap hCw) (ev_k h1w) hBw
  set σ2 := (σ.set gB B).set gP 1 with hσ2
  have r2 : ∀ y v, σ.reg y = v → y ≠ gB → y ≠ gP → σ2.reg y = v := fun y v h a b => by simp [hσ2, a, b, h]
  -- 3
  obtain ⟨τ3, c3, h3, hc3, g3P, g3f, g3a, -⟩ := satL_den (E := E) aCnt L σ2 q B S
    (r2 _ _ hQ (by decide) (by decide)) hQw (by simp [hσ2]) (by simp [hσ2]) (by omega)
    (fun j hj => by simp [hσ2, hc j hj]) hLS hCS hA hidxq
  have r3 : ∀ y v, σ.reg y = v → y ≠ gB → y ≠ gP → y ≠ gJ → τ3.reg y = v :=
    fun y v h a b c => by rw [g3f y b c]; exact r2 y v h a b
  -- 4, 5
  set Nf := min (pre L q) B with hNf
  have hNfw : Nf < 2 ^ E.w := lt_of_le_of_lt (min_le_right _ _) hBw
  set τ4 := τ3.set gN Nf with hτ4
  have e5 : ev E τ4 (.bin .sub (.r gB) (.r gM0)) = B - m0 :=
    ev_sub (ev_r' (by simp [hτ4, g3f gB (by decide) (by decide), hσ2]) hBw)
      (ev_r' (by simp [hτ4]; exact r3 _ _ hM0 (by decide) (by decide) (by decide)) hm0w) hm0 hBw
  set τ5 := τ4.set gLm (B - m0) with hτ5
  -- 6
  obtain ⟨c6, h6, hc6⟩ := minM_den (E := E) τ5 Nf (B - m0) (by simp [hτ5, hτ4]) (by simp [hτ5])
    hNfw (by omega)
  have hMeq : min Nf (B - m0) = M := by
    rw [hNf, hMdef, min_assoc, min_eq_right (Nat.sub_le B m0)]
  rw [hMeq] at h6
  set τ6 := τ5.set gM M with hτ6
  have hMw : M < 2 ^ E.w := lt_of_le_of_lt (le_trans (min_le_right _ _) (Nat.sub_le _ _)) hBw
  have r6 : ∀ y v, σ.reg y = v → y ≠ gB → y ≠ gP → y ≠ gJ → y ≠ gN → y ≠ gLm → y ≠ gM → τ6.reg y = v :=
    fun y v h a b c d e f => by simp [hτ6, hτ5, hτ4, d, e, f]; exact r3 y v h a b c
  have a6 : τ6.arr = σ.arr := by simp [hτ6, hτ5, hτ4, g3a, hσ2]
  -- 7
  obtain ⟨τ7, c7, h7, hc7, g7a, g7b, g7c⟩ := keyL_den (E := E) aCnt aLst aOut L τ6 q S R B m0 K0 W0 M hw
    (r6 _ _ hQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hQw
    (r6 _ _ hS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (r6 _ _ hR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hRw
    (by simp [hτ6, hτ5, hτ4, g3f gB (by decide) (by decide), hσ2]) (by omega)
    (r6 _ _ hM0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (r6 _ _ hK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hKw
    (r6 _ _ hW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hWw
    (by simp [hτ6]) hMw (fun j hj => by rw [a6]; exact hc j hj) (fun j hj i hi => by rw [a6]; exact hl j hj i hi)
    hLS (min_le_left _ _) (le_trans (min_le_right _ _) (Nat.sub_le _ _)) hCS hA hidxS
    (le_trans (Nat.mul_le_mul_left _ (by omega)) hAC) hOc hOl hval
  -- 8: the registers gM0 and gM in τ7
  have hfr7 := den_frame (E := E) (.rep gT gM (keyB aCnt aLst aOut)) τ6 τ7 (by rw [h7])
  have m7 : τ7.reg gM0 = m0 := by
    rw [hfr7 gM0 (by simp [keyB, digB, minC, wr])]; exact r6 _ _ hM0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have M7 : τ7.reg gM = M := by rw [hfr7 gM (by simp [keyB, digB, minC, wr])]; simp [hτ6]
  have N7 : τ7.reg gN = Nf := by rw [hfr7 gN (by simp [keyB, digB, minC, wr])]; simp [hτ6, hτ5, hτ4]
  have e8 : ev E τ7 (.bin .add (.r gM0) (.r gM)) = m0 + M :=
    ev_add (ev_r' m7 hm0w) (ev_r' M7 hMw) (by omega)
  have hden : den E (prodC aCnt aLst aOut) σ = (.ok (τ7.set gM0 (m0 + M)),
      (ecost (.bin .add (.r gCap) (.k 1)) + 1) + ((ecost (.k 1) + 1) + (c3 + ((ecost (.r gP) + 1) +
        ((ecost (.bin .sub (.r gB) (.r gM0)) + 1) + (c6 + (c7 + (ecost (.bin .add (.r gM0) (.r gM)) + 1)))))))) := by
    rw [prodC, den_seq (den_asg_eq (by rfl) e1 hBw) (den_seq (den_asg_eq (by rfl) (ev_k h1w) h1w)
      (den_seq h3 (den_seq (den_asg_eq (by rfl) (ev_r' g3P hNfw) hNfw)
        (den_seq (den_asg_eq (by rfl) e5 (by omega)) (den_seq h6
          (den_seq h7 (den_asg_eq (by rfl) e8 (by omega))))))))]
  refine ⟨_, _, hden, ?_, by simp, by simp [N7, hNf], fun i hi => by simpa using g7a i hi,
    fun i hi => by simpa [a6] using g7b i hi, fun a ha => by simpa [a6] using g7c a ha, ?_, ?_⟩
  · simp only [ecost_bin, ecost_r, ecost_k, cc_one]
    have h1 : M * (q * 39 + 27) = 39 * (M * q) + 27 * M := by ring
    have h2 : 40 * (M + 1) * (q + 1) = 40 * (M * q) + 40 * M + 40 * q + 40 := by ring
    rw [h1] at hc7; rw [h2]; omega
  · intro y hy
    exact den_frame (E := E) _ σ _ (by rw [hden]) y (wr_prodC aCnt aLst aOut y hy)
  · exact den_pos (E := E) _ σ _ (noRnd_prodC aCnt aLst aOut) (by rw [hden])
end

end SS.Fast.Impl.HL
