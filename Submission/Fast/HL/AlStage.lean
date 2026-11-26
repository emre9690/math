import Submission.Fast.HL.AlTrial

/-!
# The carry stage on the machine, for any deterministic output routine

`stageC aE oC` runs `N` trials (`trialC`), and after each successful draw the output routine `oC`, which appends
the found masks to the array `aFnd` (length in `asF`). `OSpec` is what `oC` must do; `stageC_den` gives the stage
against `runP (stage n m h L' k' K N out)`: same tape position, and the stage's result is `.found` of the masks
in `aFnd[0, asF)`.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

section Iter
variable {w : ℕ}

theorem runP_iterP_succ' {β : Type} (p : Prog (BitVec w) β) (ρ : ℕ → BitVec w) : ∀ (N r : ℕ),
    runP (iterP p (N + 1)) ρ r = ((runP (iterP p N) ρ r).1 ++ [(runP p ρ (runP (iterP p N) ρ r).2).1],
      (runP p ρ (runP (iterP p N) ρ r).2).2)
  | 0, r => by simp [iterP, runP_bind]
  | N + 1, r => by
    have ih := runP_iterP_succ' p ρ N (runP p ρ r).2
    rw [iterP, runP_bind, runP_bind, ih]
    conv_rhs => rw [iterP, runP_bind, runP_bind]
    simp

end Iter

section Comb
variable {n : ℕ}

/-- The union of the found sets of a list of outcomes. -/
def foundT : List (TOut n) → Finset (Finset (Fin n))
  | [] => ∅
  | .found S :: os => S ∪ foundT os
  | _ :: os => foundT os

theorem foundU_append : ∀ (xs ys : List (TOut n)), foundT (xs ++ ys) = foundT xs ∪ foundT ys
  | [], ys => by simp [foundT]
  | .found S :: xs, ys => by simp [foundT, foundU_append xs ys, union_assoc]
  | .fail :: xs, ys => by simp [foundT, foundU_append xs ys]
  | .yes :: xs, ys => by simp [foundT, foundU_append xs ys]

theorem combine_eq_foundU : ∀ (os : List (TOut n)), (∀ o ∈ os, o ≠ .yes) → combine os = .found (foundT os)
  | [], _ => by simp [combine, foundT]
  | o :: os, h => by
    have ih := combine_eq_foundU os (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    have ho := h o List.mem_cons_self
    cases o with
    | fail => simp [combine, foundT, ih]
    | yes => exact absurd rfl ho
    | found S => simp [combine, foundT, ih]

/-- The sets of the masks `g i` for `lo ≤ i < hi`. -/
def fset (n : ℕ) (g : ℕ → ℕ) (lo hi : ℕ) : Finset (Finset (Fin n)) := (Ico lo hi).image fun i => maskToFinset n (g i)

theorem fset_split (g : ℕ → ℕ) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    fset n g a c = fset n g a b ∪ fset n g b c := by
  unfold fset; rw [← image_union, Ico_union_Ico_eq_Ico hab hbc]

theorem fset_congr (g g' : ℕ → ℕ) (a b : ℕ) (h : ∀ i < b, g i = g' i) : fset n g a b = fset n g' a b := by
  unfold fset; refine image_congr fun i hi => ?_
  simp only [coe_Ico, Set.mem_Ico] at hi; rw [h i hi.2]

theorem fset_empty (g : ℕ → ℕ) (a : ℕ) : fset n g a a = ∅ := by simp [fset]

end Comb

section Ok
variable {w : ℕ}

theorem pickSub_card (ρ : ℕ → BitVec w) : ∀ (m : ℕ) (G : Finset ℕ) (K p : ℕ) (S : Finset ℕ),
    (runP (pickSub (w := w) G m K) ρ p).1 = some S → S.card = m
  | 0, G, K, p, S, h => by simp [pickSub] at h; subst h; rfl
  | m + 1, G, K, p, S, h => by
    rw [runP_pickSub_succ'] at h
    rcases hu : runP (unifCapped (w := w) G.card (bitsFor G.card) K) ρ p with ⟨_ | d, q⟩
    · rw [hu] at h; simp at h
    · rw [hu] at h
      simp only at h
      rcases hr : (runP (pickSub (w := w) (G.erase (nth G d)) m K) ρ q).1 with _ | R
      · rw [hr] at h; simp at h
      · rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have hR := pickSub_card ρ m (G.erase (nth G d)) K q R hr
        have hs := pickSub_sub ρ m (G.erase (nth G d)) K q R hr
        have hn : nth G d ∉ R := fun hm => by have := hs hm; simp at this
        rw [card_insert_of_notMem hn, hR]

/-- What a successful trial draw satisfies. -/
def DOk (n m h L' k' : ℕ) (d : Draw n) : Prop :=
  d.1.card = m ∧ d.2.2.1 ≤ h ∧ 2 ^ L' + 1 ≤ d.2.2.2.1 ∧ d.2.2.2.1 ≤ 2 ^ (L' + k') ∧ d.2.2.2.2 < d.2.2.2.1

theorem trialDraw_ok (ρ : ℕ → BitVec w) (n m h L' k' K r : ℕ) (d : Draw n)
    (hd : (runP (trialDraw (w := w) n m h L' k' K) ρ r).1 = some d) : DOk n m h L' k' d := by
  unfold trialDraw at hd
  rw [runP_obind] at hd
  rcases h1 : runP (pickSub (w := w) (range n) m K) ρ r with ⟨_ | M, q1⟩
  · rw [h1] at hd; simp at hd
  rw [h1] at hd; simp only at hd
  rw [runP_bind, runP_obind] at hd
  rcases h3 : runP (unifCapped (w := w) (h + 1) (bitsFor (h + 1)) K) ρ (runP (flipSub (w := w) n) ρ q1).2 with
    ⟨_ | kk, q3⟩
  · rw [h3] at hd; simp at hd
  rw [h3] at hd; simp only at hd
  rw [runP_obind] at hd
  rcases h4 : runP (primeDraw (w := w) L' k' K) ρ q3 with ⟨_ | pp, q4⟩
  · rw [h4] at hd; simp at hd
  rw [h4] at hd; simp only at hd
  rw [runP_obind] at hd
  rcases h5 : runP (unifCapped (w := w) pp (bitsFor pp) K) ρ q4 with ⟨_ | jj, q5⟩
  · rw [h5] at hd; simp at hd
  rw [h5] at hd; simp only [runP_ret, Option.some.injEq] at hd
  subst hd
  have hk := pickSub_sub.runP_unifCapped_lt_gen ρ (h + 1) (bitsFor (h + 1)) K _ kk (by rw [h3])
  have hj := pickSub_sub.runP_unifCapped_lt_gen ρ pp (bitsFor pp) K q4 jj (by rw [h5])
  have hp := primeDraw_range ρ L' k' K q3 pp (by rw [h4])
  refine ⟨?_, by simp only; omega, hp.1, hp.2, hj⟩
  simp only
  rw [card_toFin n M (pickSub_sub ρ m (range n) K r M (by rw [h1])), pickSub_card ρ m (range n) K r M (by rw [h1])]

end Ok

end SS.Fast

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "asI" => (1370 : ℕ)
scoped notation "asN" => (1371 : ℕ)
scoped notation "asF" => (1372 : ℕ)
scoped notation "asT" => (1373 : ℕ)

/-- One stage step: a trial's draws, then the output routine on success. -/
def stBody (aE : ℕ) (oC : Cm) : Cm := .seq (trialC aE) (.ite (.k 0) (.r atOK) oC .skip)

/-- The carry stage. -/
def stageC (aE : ℕ) (oC : Cm) : Cm :=
  .seq (.asg asF (.k 0)) (.seq (.rep asI asN (stBody aE oC)) (.asg asT (.k 2)))

/-- The trial's input registers. -/
def trIn : List ℕ := [1320, 1321, 1330, 1315, 1361, 1362, 1340, 1341, 1343]

theorem trialC_wr (aE y : ℕ) (h : y ∈ wr (trialC aE)) :
    y ∈ pickW ∨ (1316 ≤ y ∧ y ≤ 1318) ∨ y ∈ uW ∨ (1344 ≤ y ∧ y ≤ 1351) ∨ y = 1360 ∨ (1363 ≤ y ∧ y ≤ 1365) ∨ y = 1342 := by
  simp [wr, trialC, trA, trB, trC, uC, p2C, unifC, unifB, flipC, flBody, primeC, pqTry, pqAcc, ptC, ptBody, pickC,
    initA, pkBody, pkTry, pkHit, shC, shB] at h
  simp only [pickW, uW, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem runP_trialRun {w : ℕ} {n : ℕ} (m h L' k' K : ℕ) (out : Draw n → TOut n) (ρ : ℕ → BitVec w) (r : ℕ) :
    runP (trialRun n m h L' k' K out) ρ r = ((match (runP (trialDraw (w := w) n m h L' k' K) ρ r).1 with
      | none => .fail
      | some d => out d), (runP (trialDraw (w := w) n m h L' k' K) ρ r).2) := by
  unfold trialRun; rw [runP_bind]; rfl

/-- What the output routine must do after a successful draw. -/
def OSpec (E : Env) (n m h L' k' : ℕ) (oC : Cm) (aFnd : ℕ) (out : Draw n → TOut n) (Cout capO Fmax : ℕ)
    (Keep : St → Prop) : Prop :=
  ∀ (d : Draw n) (σ : St), DOk n m h L' k' d → Keep σ → TrOut (some d) σ → σ.reg asF + capO ≤ Fmax →
    ∃ τ c, den E oC σ = (.ok τ, c) ∧ c ≤ Cout ∧ τ.pos = σ.pos ∧ Keep τ ∧ out d ≠ .yes ∧
      σ.reg asF ≤ τ.reg asF ∧ τ.reg asF ≤ σ.reg asF + capO ∧
      (∀ i < σ.reg asF, τ.arr aFnd i = σ.arr aFnd i) ∧
      (∀ S, out d = .found S → S = fset n (τ.arr aFnd) (σ.reg asF) (τ.reg asF)) ∧
      (out d = .fail → τ.reg asF = σ.reg asF) ∧
      (∀ y ∈ trIn, τ.reg y = σ.reg y)

theorem asF_nwr (aE : ℕ) : asF ∉ wr (trialC aE) := by
  intro h; have := trialC_wr aE _ h; simp only [pickW, uW, List.mem_cons, List.not_mem_nil, or_false] at this
  omega

theorem trIn_nwr (aE y : ℕ) (hy : y ∈ trIn) : y ∉ wr (trialC aE) := by
  intro h; have := trialC_wr aE _ h; simp only [pickW, uW, List.mem_cons, List.not_mem_nil, or_false] at this
  simp only [trIn, List.mem_cons, List.not_mem_nil, or_false] at hy
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hy <;> omega

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
/-- The carry stage on the machine. -/
theorem stageC_den {n : ℕ} (aE aFnd : ℕ) (oC : Cm) (out : Draw n → TOut n) (Cout capO Fmax : ℕ)
    (Keep : St → Prop) (m h L' k' : ℕ) (hO : OSpec E n m h L' k' oC aFnd out Cout capO Fmax Keep)
    (hFE : aFnd ≠ aE)
    (hKT : ∀ σ τ, Keep σ → (∀ y, y ∉ wr (trialC aE) → τ.reg y = σ.reg y) → (∀ a, a ≠ aE → τ.arr a = σ.arr a) →
      Keep τ)
    (hKS : ∀ σ v, Keep σ → Keep (σ.set asI v) ∧ Keep (σ.set asF v) ∧ Keep (σ.set asT v))
    (K Lc R N : ℕ) (σ : St) (hw : 2 ≤ E.w) (hnw : n < E.w) (hmn : m ≤ n)
    (hKw : K < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (hN : σ.reg apN = n) (hK : σ.reg apK = K) (hm : σ.reg apm = m) (hfN : σ.reg afN = n) (hH : σ.reg atH1 = h + 1)
    (hLc : σ.reg atLc = Lc) (hqA : σ.reg aqA = 2 ^ L') (hqB : σ.reg aqB = 2 ^ (L' + k')) (hqR : σ.reg aqR = R)
    (hhw : h + 1 < 2 ^ E.w) (hLcw : Lc < 2 ^ E.w) (hbh : bitsFor (h + 1) ≤ Lc + 1) (hbhw : bitsFor (h + 1) < E.w)
    (hL1 : 1 ≤ L') (hLk : L' + k' ≤ Lc + 1) (hLkw : L' + k' < E.w) (hBw : 2 ^ (L' + k') + 2 < 2 ^ E.w)
    (hRw : (R + 2) * (R + 2) < 2 ^ E.w) (hRB : 2 ^ (L' + k') < (R + 2) * (R + 2))
    (hNr : σ.reg asN = N) (hNw : N < 2 ^ E.w) (hcapF : N * capO ≤ Fmax) (hK0 : Keep σ) :
    ∃ τ c, den E (stageC aE oC) σ = (.ok τ, c) ∧
      c ≤ N * ((m * (50 * n + 23 * K + 203) + 40 * n + 2 * (15 * Lc + 23 * K + 40) + K * (40 * R + 63) + 200) +
        Cout + 7) + 10 ∧
      τ.pos = (runP (stage (w := E.w) n m h L' k' K N out) ρw σ.pos).2 ∧
      (runP (stage (w := E.w) n m h L' k' K N out) ρw σ.pos).1 = .found (fset n (τ.arr aFnd) 0 (τ.reg asF)) ∧
      τ.reg asT = 2 ∧ Keep τ ∧ (∀ y ∈ trIn, τ.reg y = σ.reg y) := by
  have hw1 : 1 ≤ E.w := by omega
  set CT := m * (50 * n + 23 * K + 203) + 40 * n + 2 * (15 * Lc + 23 * K + 40) + K * (40 * R + 63) + 200 with hCT
  set tr := trialRun (w := E.w) n m h L' k' K out with htr
  set σ0 := σ.set asF 0 with hσ0
  have d0 : den E (.asg asF (.k 0)) σ = (.ok σ0, 2) := al_set0 σ asF
  let I : ℕ → St → Prop := fun j τ => τ.pos = (runP (iterP tr j) ρw σ.pos).2 ∧
    (∀ o ∈ (runP (iterP tr j) ρw σ.pos).1, o ≠ .yes) ∧
    foundT (runP (iterP tr j) ρw σ.pos).1 = fset n (τ.arr aFnd) 0 (τ.reg asF) ∧ τ.reg asF ≤ j * capO ∧
    (∀ y ∈ trIn, τ.reg y = σ.reg y) ∧ Keep τ
  have hI0 : I 0 σ0 := by
    refine ⟨rfl, by simp [iterP], ?_, by simp [σ0], ?_, (hKS σ 0 hK0).2.1⟩
    · simp [iterP, foundT, σ0, fset_empty]
    · intro y hy; simp only [σ0, St.set_reg]; rw [if_neg (by simp [trIn] at hy; omega)]
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := stBody aE oC) (c := asI) (n := asN) (σ := σ0)
    (by simp [σ0, hNr, hNw]) (CT + Cout + 4) I hI0 (by
      intro j hj τ hIj
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hIj
      have hjN : j < N := by simpa [σ0, hNr] using hj
      set τ' := τ.set asI j with hτ'
      have hin : ∀ y ∈ trIn, τ'.reg y = σ.reg y := by
        intro y hy; rw [hτ', St.set_reg, if_neg (by simp [trIn] at hy; omega)]; exact i5 y hy
      have K' : Keep τ' := (hKS τ j i6).1
      obtain ⟨τ1, c1, s1, hc1, hp1, hT1, ha1, hf1⟩ := trialC_den ρw hρ aE n m h L' k' K Lc R τ' hw1 hnw hmn hKw hA
        hρw ((hin _ (by decide)).trans hN) ((hin _ (by decide)).trans hK) ((hin _ (by decide)).trans hm)
        ((hin _ (by decide)).trans hfN) ((hin _ (by decide)).trans hH) ((hin _ (by decide)).trans hLc)
        ((hin _ (by decide)).trans hqA) ((hin _ (by decide)).trans hqB) ((hin _ (by decide)).trans hqR)
        hhw hLcw hbh hbhw hL1 hLk hLkw hBw hRw hRB
      have K1 : Keep τ1 := hKT τ' τ1 K' hf1 ha1
      have hF1 : τ1.reg asF = τ.reg asF := by rw [hf1 _ (asF_nwr aE), hτ', St.set_reg, if_neg (by decide)]
      have hA1 : τ1.arr aFnd = τ.arr aFnd := ha1 aFnd hFE
      have hin1 : ∀ y ∈ trIn, τ1.reg y = σ.reg y := fun y hy => (hf1 y (trIn_nwr aE y hy)).trans (hin y hy)
      have hpos' : τ'.pos = (runP (iterP tr j) ρw σ.pos).2 := i1
      have hIt := runP_iterP_succ' tr ρw j σ.pos
      rw [← hpos', htr, runP_trialRun] at hIt
      rw [← htr] at hIt
      rcases ho : (runP (trialDraw (w := E.w) n m h L' k' K) ρw τ'.pos).1 with _ | d
      · rw [ho] at hT1 hIt
        have hok : τ1.reg atOK = 0 := hT1
        refine ⟨τ1, c1 + (1 + 1 + 2 + 0), ?_, by omega, ?_, ?_, ?_, ?_, hin1, K1⟩
        · rw [stBody, den_seq_ok s1, al_ite0 hw1 hok]; simp [den]
        · rw [hIt]; exact hp1
        · rw [hIt]; intro o ho'; rw [List.mem_append] at ho'
          rcases ho' with ho' | ho'
          · exact i2 o ho'
          · simp at ho'; rw [ho']; simp
        · rw [hIt, foundU_append, i3, hF1, hA1]; simp [foundT]
        · rw [hF1]; calc τ.reg asF ≤ j * capO := i4
            _ ≤ (j + 1) * capO := Nat.mul_le_mul_right _ (by omega)
      · rw [ho] at hT1 hIt
        have hok : τ1.reg atOK = 1 := hT1.1
        have hcap1 : τ1.reg asF + capO ≤ Fmax := by
          rw [hF1]
          calc τ.reg asF + capO ≤ j * capO + capO := by omega
            _ = (j + 1) * capO := by ring
            _ ≤ N * capO := Nat.mul_le_mul_right _ (by omega)
            _ ≤ Fmax := hcapF
        obtain ⟨τ2, c2, s2, hc2, hp2, K2, hny, hF2a, hF2b, hpre, hfnd, hfail, hin2⟩ := hO d τ1 (trialDraw_ok ρw n m h L' k' K _ d ho) K1 hT1 hcap1
        refine ⟨τ2, c1 + (1 + 1 + 1 + c2), ?_, by omega, ?_, ?_, ?_, ?_, ?_, K2⟩
        · rw [stBody, den_seq_ok s1, al_ite1 hw1 hok, s2]
        · rw [hIt, hp2]; exact hp1
        · rw [hIt]; intro o ho'; rw [List.mem_append] at ho'
          rcases ho' with ho' | ho'
          · exact i2 o ho'
          · simp at ho'; rw [ho']; exact hny
        · rw [hIt, foundU_append, i3, fset_split (τ2.arr aFnd) 0 (τ1.reg asF) (τ2.reg asF) (Nat.zero_le _) hF2a,
            fset_congr (τ2.arr aFnd) (τ1.arr aFnd) 0 (τ1.reg asF) hpre, hA1, hF1]
          congr 1
          simp only
          rcases hod : out d with _ | _ | S
          · simp [foundT, hfail hod, hF1, fset_empty]
          · exact absurd hod hny
          · simp [foundT, ← hF1, ← hfnd S hod]
        · calc τ2.reg asF ≤ τ1.reg asF + capO := hF2b
            _ ≤ j * capO + capO := by rw [hF1]; omega
            _ = (j + 1) * capO := by ring
        · intro y hy; rw [hin2 y hy, hin1 y hy])
  rw [show σ0.reg asN = N by simp [σ0, hNr]] at hr hc hI
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
  have m2 : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hdT2 : den E (.asg asT (.k 2)) (τ.set asI N) = (.ok ((τ.set asI N).set asT 2), cc 2 + 1) := by
    simp [den, ev, sf, Nat.mod_eq_of_lt m2]
  have hstage : runP (stage (w := E.w) n m h L' k' K N out) ρw σ.pos =
      (combine (runP (iterP tr N) ρw σ.pos).1, (runP (iterP tr N) ρw σ.pos).2) := by
    unfold stage; rw [runP_bind]; rfl
  refine ⟨(τ.set asI N).set asT 2, 2 + (c' + (cc 2 + 1)), ?_, ?_, ?_, ?_, by simp, ?_, ?_⟩
  · rw [stageC, den_seq_ok d0, den_seq_ok hr, hdT2]
  · rw [al_cc2]; nlinarith
  · rw [hstage]; exact i1
  · rw [hstage, combine_eq_foundU _ i2, i3]; simp
  · exact (hKS _ 2 (hKS τ N i6).1).2.2
  · intro y hy; simp only [St.set_reg]
    rw [if_neg (by simp [trIn] at hy; omega), if_neg (by simp [trIn] at hy; omega)]; exact i5 y hy

end

end SS.Fast.Impl.HL
