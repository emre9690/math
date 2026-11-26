import Submission.Fast.HL.AlFastM

/-!
# Fast alias output: one side's filtered list by a sorted join

With the inner half list `U` in `yaUX/yaUB/yaUC` and the outer half list `V` in `yaVX/yaVB/yaVC`, the packed
residue keys of `U` sorted in `yaSrt`, `sLoop` runs over `V`; for each `v` it finds by two binary searches the
block of `U`-indices whose residue is the complementary one, and, while the total stays within `cap`, appends
`u ||| v` (with summed weights) to the output arrays.  `yCnt` ends as the total, saturated at `cap + 1`.
Registers 1610–1627, arrays 1600–1615.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "yQ" => (1610 : ℕ)
scoped notation "yP" => (1611 : ℕ)
scoped notation "yRho" => (1612 : ℕ)
scoped notation "yLev" => (1613 : ℕ)
scoped notation "yNV" => (1615 : ℕ)
scoped notation "yI" => (1616 : ℕ)
scoped notation "yRv" => (1617 : ℕ)
scoped notation "yLo" => (1618 : ℕ)
scoped notation "yLn" => (1620 : ℕ)
scoped notation "yD" => (1621 : ℕ)
scoped notation "yK" => (1622 : ℕ)
scoped notation "yCnt" => (1623 : ℕ)
scoped notation "yX" => (1625 : ℕ)
scoped notation "yB" => (1626 : ℕ)
scoped notation "yC" => (1627 : ℕ)

scoped notation "yaGA" => (1600 : ℕ)
scoped notation "yaGB" => (1601 : ℕ)
scoped notation "yaUX" => (1602 : ℕ)
scoped notation "yaUB" => (1603 : ℕ)
scoped notation "yaUC" => (1604 : ℕ)
scoped notation "yaVX" => (1605 : ℕ)
scoped notation "yaVB" => (1606 : ℕ)
scoped notation "yaVC" => (1607 : ℕ)
scoped notation "yaKey" => (1608 : ℕ)
scoped notation "yaSrt" => (1609 : ℕ)

/-- One emitted mask of a block. -/
def eBody (aOX aOB aOC : ℕ) : Cm :=
  .seq (.asg yK (.bin .rem (.ld yaSrt (.bin .add (.r yLo) (.r yD))) (.r yQ)))
    (.seq (.sto aOX (.r yCnt) (.bin .or (.ld yaUX (.r yK)) (.r yX)))
    (.seq (.sto aOB (.r yCnt) (.bin .add (.ld yaUB (.r yK)) (.r yB)))
    (.seq (.sto aOC (.r yCnt) (.bin .add (.ld yaUC (.r yK)) (.r yC)))
    (.asg yCnt (.bin .add (.r yCnt) (.k 1))))))

/-- A block: emitted when the total stays within the cap, otherwise the count saturates. -/
def blkS (aOX aOB aOC : ℕ) : Cm :=
  .ite (.bin .add (.r yCnt) (.r yLn)) (.bin .add (.r zqCap) (.k 1)) (.rep yD yLn (eBody aOX aOB aOC))
    (.asg yCnt (.bin .add (.r zqCap) (.k 1)))

/-- The complementary residue `(ρ + p - ((b + off) % p)) % p`. -/
def rqE : Ex := .bin .rem (.bin .sub (.bin .add (.r yRho) (.r yP))
  (.bin .rem (.bin .add (.r yB) (.r eOff)) (.r yP))) (.r yP)

def sPre : Cm :=
  .seq (.asg yX (.ld yaVX (.r yI))) (.seq (.asg yB (.ld yaVB (.r yI))) (.seq (.asg yC (.ld yaVC (.r yI)))
    (.seq (.asg yRv rqE) (.seq (.asg bV (.bin .mul (.r yRv) (.r yQ))) (.seq (bsC yaSrt) (.seq (.asg yLo (.r bLo))
    (.seq (.asg bV (.bin .mul (.bin .add (.r yRv) (.k 1)) (.r yQ))) (.seq (bsC yaSrt)
    (.asg yLn (.bin .sub (.r bLo) (.r yLo)))))))))))

def sBody (aOX aOB aOC : ℕ) : Cm := .seq sPre (blkS aOX aOB aOC)

def sLoop (aOX aOB aOC : ℕ) : Cm := .seq (.asg yCnt (.k 0)) (.rep yI yNV (sBody aOX aOB aOC))

def rqF (w ρ p off vb : ℕ) : ℕ := (ρ + p - (vb + off) % 2 ^ w % p) % p

section
variable {E : Env}

/-- The state after one emitted mask. -/
def eSt (aOX aOB aOC : ℕ) (τ : St) (pos i x b c : ℕ) : St :=
  (((((τ.set yK i).setA aOX pos x).setA aOB pos b).setA aOC pos c).set yCnt (pos + 1))

theorem eBody_den (aOX aOB aOC : ℕ) (τ : St) (S U UB UC : List ℕ) (lo d Q pos v vb vc : ℕ)
    (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w) (hS : ArrL yaSrt S τ) (hU : ArrL yaUX U τ) (hUB : ArrL yaUB UB τ)
    (hUC : ArrL yaUC UC τ)
    (hlo : τ.reg yLo = lo) (hd : τ.reg yD = d) (hQ : τ.reg yQ = Q) (hld : lo + d < S.length)
    (hQw : Q < 2 ^ E.w) (hAS : E.A * (S.length + 1) ≤ 2 ^ (E.w - 1))
    (hi : S[lo + d] % Q < U.length) (hUBl : UB.length = U.length) (hUCl : UC.length = U.length)
    (hAU : E.A * (U.length + 1) ≤ 2 ^ (E.w - 1))
    (hUw : ∀ x ∈ U, x < 2 ^ E.w)
    (hpos : τ.reg yCnt = pos) (hposw : pos + 1 < 2 ^ E.w) (hAp : E.A * (pos + 1) ≤ 2 ^ (E.w - 1))
    (hX : τ.reg yX = v) (hvw : v < 2 ^ E.w) (hB : τ.reg yB = vb) (hbw : vb < 2 ^ E.w)
    (hC : τ.reg yC = vc) (hcw : vc < 2 ^ E.w) (hO1 : aOX ≠ yaUB ∧ aOX ≠ yaUC) (hO2 : aOB ≠ yaUC) :
    den E (eBody aOX aOB aOC) τ = (.ok (eSt aOX aOB aOC τ pos (S[lo + d] % Q) (U[S[lo + d] % Q] ||| v)
      ((UB[S[lo + d] % Q]'(by omega) + vb) % 2 ^ E.w) ((UC[S[lo + d] % Q]'(by omega) + vc) % 2 ^ E.w)), 45) := by
  have hSl : S.length < 2 ^ E.w := lt_of_A hA1 hw hAS
  have hUl : U.length < 2 ^ E.w := lt_of_A hA1 hw hAU
  have hlw : lo < 2 ^ E.w := by omega
  have hdw : d < 2 ^ E.w := by omega
  set i := S[lo + d] % Q with hiD
  have e1 : ev E τ (.bin .add (.r yLo) (.r yD)) = lo + d := ev_add (ev_r' hlo hlw) (ev_r' hd hdw) (by omega)
  have s1 : sf E τ (.bin .rem (.ld yaSrt (.bin .add (.r yLo) (.r yD))) (.r yQ)) = true := by
    simp only [sf, e1, Bool.and_true, Bool.true_and, decide_eq_true_eq]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAS
  have v1 : ev E τ (.bin .rem (.ld yaSrt (.bin .add (.r yLo) (.r yD))) (.r yQ)) = i := by
    rw [ev_rem (ev_ld e1) (ev_r' hQ hQw), hS _ hld]
  have d1 := den_asg_eq (x := yK) s1 v1 (by omega)
  set τ1 := τ.set yK i
  have k1 : τ1.reg yK = i := by simp [τ1]
  have p1 : τ1.reg yCnt = pos := by simp [τ1, hpos]
  have eK : ev E τ1 (.r yK) = i := ev_r' k1 (by omega)
  have eP : ev E τ1 (.r yCnt) = pos := ev_r' p1 (by omega)
  have hAi : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAU
  have hvX : ev E τ1 (.bin .or (.ld yaUX (.r yK)) (.r yX)) = U[i] ||| v := by
    simp only [ev, opv]; rw [Nat.mod_eq_of_lt (by rw [k1]; omega : τ1.reg yK < 2 ^ E.w), k1]
    simp only [τ1, St.set_arr, St.set_reg]; rw [hU i hi]; simp [hX, Nat.mod_eq_of_lt hvw]
  have hsX : sf E τ1 (.bin .or (.ld yaUX (.r yK)) (.r yX)) = true := by
    simp only [sf, eK, Bool.and_true, Bool.true_and, decide_eq_true_eq]; exact hAi
  have d2 := den_sto_eq (a := aOX) rfl hsX eP hvX hAp
  set τ2 := τ1.setA aOX pos (U[i] ||| v)
  have k2 : τ2.reg yK = i := by simp [τ2, k1]
  have p2 : τ2.reg yCnt = pos := by simp [τ2, p1]
  have eK2 : ev E τ2 (.r yK) = i := ev_r' k2 (by omega)
  have eP2 : ev E τ2 (.r yCnt) = pos := ev_r' p2 (by omega)
  have hvB : ev E τ2 (.bin .add (.ld yaUB (.r yK)) (.r yB)) = (UB[i]'(by omega) + vb) % 2 ^ E.w := by
    simp only [ev, opv]; rw [Nat.mod_eq_of_lt (by rw [k2]; omega : τ2.reg yK < 2 ^ E.w), k2]
    simp only [τ2, τ1, St.setA_arr, St.set_arr, St.setA_reg, St.set_reg]
    rw [if_neg (by omega), hUB i (by omega)]; simp [hB, Nat.mod_eq_of_lt hbw]
  have hsB : sf E τ2 (.bin .add (.ld yaUB (.r yK)) (.r yB)) = true := by
    simp only [sf, eK2, Bool.and_true, Bool.true_and, decide_eq_true_eq]; exact hAi
  have d3 := den_sto_eq (a := aOB) rfl hsB eP2 hvB hAp
  set τ3 := τ2.setA aOB pos ((UB[i]'(by omega) + vb) % 2 ^ E.w)
  have k3 : τ3.reg yK = i := by simp [τ3, k2]
  have p3 : τ3.reg yCnt = pos := by simp [τ3, p2]
  have eK3 : ev E τ3 (.r yK) = i := ev_r' k3 (by omega)
  have eP3 : ev E τ3 (.r yCnt) = pos := ev_r' p3 (by omega)
  have hvC : ev E τ3 (.bin .add (.ld yaUC (.r yK)) (.r yC)) = (UC[i]'(by omega) + vc) % 2 ^ E.w := by
    simp only [ev, opv]; rw [Nat.mod_eq_of_lt (by rw [k3]; omega : τ3.reg yK < 2 ^ E.w), k3]
    simp only [τ3, τ2, τ1, St.setA_arr, St.set_arr, St.setA_reg, St.set_reg]
    rw [if_neg (by omega), if_neg (by omega), hUC i (by omega)]; simp [hC, Nat.mod_eq_of_lt hcw]
  have hsC : sf E τ3 (.bin .add (.ld yaUC (.r yK)) (.r yC)) = true := by
    simp only [sf, eK3, Bool.and_true, Bool.true_and, decide_eq_true_eq]; exact hAi
  have d4 := den_sto_eq (a := aOC) rfl hsC eP3 hvC hAp
  set τ4 := τ3.setA aOC pos ((UC[i]'(by omega) + vc) % 2 ^ E.w)
  have d5 := al_inc (E := E) τ4 yCnt (by simp [τ4, p3]; omega)
  rw [eBody, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4, d5]
  simp only [eSt, τ4, τ3, τ2, τ1, St.setA_reg, St.set_reg, hpos]
  rfl

theorem ArrL.congr1 {a : ℕ} {l : List ℕ} {σ τ : St} (h : ArrL a l σ) (he : τ.arr a = σ.arr a) : ArrL a l τ := by
  intro i hi; rw [he]; exact h i hi

theorem eSt_arr (aOX aOB aOC : ℕ) (τ : St) (pos i x b c a k : ℕ) :
    (eSt aOX aOB aOC τ pos i x b c).arr a k =
      if a = aOC ∧ k = pos then c else if a = aOB ∧ k = pos then b else if a = aOX ∧ k = pos then x else τ.arr a k := by
  simp [eSt]

theorem eSt_X (aOX aOB aOC : ℕ) (τ : St) (l : List ℕ) (pos i x b c : ℕ) (h : ArrL aOX l τ) (hl : l.length = pos)
    (h1 : aOX ≠ aOB) (h2 : aOX ≠ aOC) : ArrL aOX (l ++ [x]) (eSt aOX aOB aOC τ pos i x b c) := by
  intro j hj; rw [eSt_arr, if_neg (by omega), if_neg (by omega)]
  rw [List.length_append, List.length_singleton] at hj
  by_cases hjl : j < l.length
  · rw [if_neg (by omega), List.getElem_append_left hjl]; exact h j hjl
  · rw [if_pos ⟨rfl, by omega⟩, List.getElem_append_right (by omega)]; simp

theorem eSt_B (aOX aOB aOC : ℕ) (τ : St) (l : List ℕ) (pos i x b c : ℕ) (h : ArrL aOB l τ) (hl : l.length = pos)
    (h2 : aOB ≠ aOC) : ArrL aOB (l ++ [b]) (eSt aOX aOB aOC τ pos i x b c) := by
  intro j hj; rw [eSt_arr, if_neg (by omega)]
  rw [List.length_append, List.length_singleton] at hj
  by_cases hjl : j < l.length
  · rw [if_neg (by omega), if_neg (by omega), List.getElem_append_left hjl]; exact h j hjl
  · rw [if_pos ⟨rfl, by omega⟩, List.getElem_append_right (by omega)]; simp

theorem eSt_C (aOX aOB aOC : ℕ) (τ : St) (l : List ℕ) (pos i x b c : ℕ) (h : ArrL aOC l τ) (hl : l.length = pos) :
    ArrL aOC (l ++ [c]) (eSt aOX aOB aOC τ pos i x b c) := by
  intro j hj; rw [eSt_arr]
  rw [List.length_append, List.length_singleton] at hj
  by_cases hjl : j < l.length
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.getElem_append_left hjl]; exact h j hjl
  · rw [if_pos ⟨rfl, by omega⟩, List.getElem_append_right (by omega)]; simp

theorem take_drop_succ (S : List ℕ) (lo d : ℕ) (h : lo + d < S.length) :
    (S.drop lo).take (d + 1) = (S.drop lo).take d ++ [S[lo + d]] := by
  rw [take_succ_eq _ d (by simp; omega)]; simp

/-- The emitted entries of one block. -/
def emX (U : List ℕ) (Q v : ℕ) (l : List ℕ) : List ℕ := l.map fun x => gD U (x % Q) ||| v
def emV (w : ℕ) (UB : List ℕ) (Q vb : ℕ) (l : List ℕ) : List ℕ := l.map fun x => (gD UB (x % Q) + vb) % 2 ^ w

/-- What the emission loop keeps. -/
def EmInv (aOX aOB aOC : ℕ) (w : ℕ) (S U UB UC : List ℕ) (lo Q v vb vc pos0 : ℕ) (LX LB LC : List ℕ) (τ0 : St)
    (d : ℕ) (τ : St) : Prop :=
  τ.reg yCnt = pos0 + d ∧ (∀ y, y ≠ yK → y ≠ yCnt → y ≠ yD → τ.reg y = τ0.reg y) ∧
    (∀ a, a ≠ aOX → a ≠ aOB → a ≠ aOC → τ.arr a = τ0.arr a) ∧
    ArrL aOX (LX ++ emX U Q v ((S.drop lo).take d)) τ ∧ ArrL aOB (LB ++ emV w UB Q vb ((S.drop lo).take d)) τ ∧
    ArrL aOC (LC ++ emV w UC Q vc ((S.drop lo).take d)) τ

theorem emit_den (aOX aOB aOC : ℕ) (τ0 : St) (S U UB UC LX LB LC : List ℕ) (lo len Q pos0 v vb vc cap : ℕ)
    (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w) (hS : ArrL yaSrt S τ0) (hU : ArrL yaUX U τ0) (hUB : ArrL yaUB UB τ0)
    (hUC : ArrL yaUC UC τ0)
    (hlo : τ0.reg yLo = lo) (hln : τ0.reg yLn = len) (hQ : τ0.reg yQ = Q) (hld : lo + len ≤ S.length)
    (hQw : Q < 2 ^ E.w) (hAS : E.A * (S.length + 1) ≤ 2 ^ (E.w - 1))
    (hSk : ∀ x ∈ S, x % Q < U.length) (hUBl : UB.length = U.length) (hUCl : UC.length = U.length)
    (hAU : E.A * (U.length + 1) ≤ 2 ^ (E.w - 1)) (hUw : ∀ x ∈ U, x < 2 ^ E.w)
    (hpos : τ0.reg yCnt = pos0) (hcap : pos0 + len ≤ cap) (hcw : cap + 1 < 2 ^ E.w)
    (hAc : E.A * (cap + 1) ≤ 2 ^ (E.w - 1))
    (hX : τ0.reg yX = v) (hvw : v < 2 ^ E.w) (hB : τ0.reg yB = vb) (hbw : vb < 2 ^ E.w)
    (hC : τ0.reg yC = vc) (hcw' : vc < 2 ^ E.w)
    (hO : aOX ≠ aOB ∧ aOX ≠ aOC ∧ aOB ≠ aOC)
    (hOU : aOX ∉ [yaSrt, yaUX, yaUB, yaUC] ∧ aOB ∉ [yaSrt, yaUX, yaUB, yaUC] ∧ aOC ∉ [yaSrt, yaUX, yaUB, yaUC])
    (hLX : ArrL aOX LX τ0) (hLB : ArrL aOB LB τ0) (hLC : ArrL aOC LC τ0)
    (hLXl : LX.length = pos0) (hLBl : LB.length = pos0) (hLCl : LC.length = pos0) :
    ∃ τ c, den E (.rep yD yLn (eBody aOX aOB aOC)) τ0 = (.ok (τ.set yD len), c) ∧ c ≤ len * 48 + 3 ∧
      EmInv aOX aOB aOC E.w S U UB UC lo Q v vb vc pos0 LX LB LC τ0 len τ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hOU
  obtain ⟨⟨o1, o2, o3, o4⟩, ⟨o5, o6, o7, o8⟩, ⟨o9, o10, o11, o12⟩⟩ := hOU
  have hlnw : len < 2 ^ E.w := by omega
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := eBody aOX aOB aOC) (c := yD) (n := yLn) (σ := τ0)
    (by rw [hln]; exact hlnw) 45 (EmInv aOX aOB aOC E.w S U UB UC lo Q v vb vc pos0 LX LB LC τ0)
    ⟨by simp [hpos], fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, by simpa [emX] using hLX, by simpa [emV] using hLB,
      by simpa [emV] using hLC⟩
    (fun d hd τ hI => by
      rw [hln] at hd
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
      set τ1 := τ.set yD d
      have g : ∀ y, y ≠ yK → y ≠ yCnt → y ≠ yD → τ1.reg y = τ0.reg y := fun y h1 h2 h3 => by
        simp [τ1, h3, i2 y h1 h2 h3]
      have ga : ∀ a, a ≠ aOX → a ≠ aOB → a ≠ aOC → τ1.arr a = τ0.arr a := fun a h1 h2 h3 => by
        simp [τ1, i3 a h1 h2 h3]
      have aS : ArrL yaSrt S τ1 := hS.congr1 (ga _ (by omega) (by omega) (by omega))
      have aU : ArrL yaUX U τ1 := hU.congr1 (ga _ (by omega) (by omega) (by omega))
      have aUB : ArrL yaUB UB τ1 := hUB.congr1 (ga _ (by omega) (by omega) (by omega))
      have aUC : ArrL yaUC UC τ1 := hUC.congr1 (ga _ (by omega) (by omega) (by omega))
      have hld' : lo + d < S.length := by omega
      have hi := hSk _ (List.getElem_mem hld')
      have dd := eBody_den (E := E) aOX aOB aOC τ1 S U UB UC lo d Q (pos0 + d) v vb vc hA1 hw aS aU aUB aUC
        (by rw [g _ (by decide) (by decide) (by decide), hlo]) (by simp [τ1])
        (by rw [g _ (by decide) (by decide) (by decide), hQ]) hld' hQw hAS hi hUBl hUCl hAU hUw
        (by simp [τ1, i1]) (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAc)
        (by rw [g _ (by decide) (by decide) (by decide), hX]) hvw
        (by rw [g _ (by decide) (by decide) (by decide), hB]) hbw
        (by rw [g _ (by decide) (by decide) (by decide), hC]) hcw' ⟨by omega, by omega⟩ (by omega)
      refine ⟨_, _, dd, le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [eSt]; omega
      · intro y h1 h2 h3; simp [eSt, h1, h2]; exact g y h1 h2 h3
      · intro a h1 h2 h3; ext k; simp [eSt, h1, h2, h3]; rw [ga a h1 h2 h3]
      · rw [take_drop_succ S lo d hld', emX, List.map_append, ← List.append_assoc]
        have h := eSt_X aOX aOB aOC τ1 (LX ++ emX U Q v ((S.drop lo).take d)) (pos0 + d) (S[lo + d] % Q)
          (U[S[lo + d] % Q] ||| v) ((UB[S[lo + d] % Q]'(by omega) + vb) % 2 ^ E.w)
          ((UC[S[lo + d] % Q]'(by omega) + vc) % 2 ^ E.w) (i4.set _ _) (by simp [emX, hLXl, List.length_take, List.length_drop]; omega) hO.1 hO.2.1
        simp only [List.map_cons, List.map_nil]; rw [gD_eq U _ hi]; exact h
      · rw [take_drop_succ S lo d hld', emV, List.map_append, ← List.append_assoc]
        have h := eSt_B aOX aOB aOC τ1 (LB ++ emV E.w UB Q vb ((S.drop lo).take d)) (pos0 + d) (S[lo + d] % Q)
          (U[S[lo + d] % Q] ||| v) ((UB[S[lo + d] % Q]'(by omega) + vb) % 2 ^ E.w)
          ((UC[S[lo + d] % Q]'(by omega) + vc) % 2 ^ E.w) (i5.set _ _) (by simp [emV, hLBl, List.length_take, List.length_drop]; omega) hO.2.2
        simp only [List.map_cons, List.map_nil]; rw [gD_eq UB _ (by omega)]; exact h
      · rw [take_drop_succ S lo d hld', emV, List.map_append, ← List.append_assoc]
        have h := eSt_C aOX aOB aOC τ1 (LC ++ emV E.w UC Q vc ((S.drop lo).take d)) (pos0 + d) (S[lo + d] % Q)
          (U[S[lo + d] % Q] ||| v) ((UB[S[lo + d] % Q]'(by omega) + vb) % 2 ^ E.w)
          ((UC[S[lo + d] % Q]'(by omega) + vc) % 2 ^ E.w) (i6.set _ _) (by simp [emV, hLCl, List.length_take, List.length_drop]; omega)
        simp only [List.map_cons, List.map_nil]; rw [gD_eq UC _ (by omega)]; exact h)
  rw [hln] at hr hc hI
  exact ⟨τ, c', hr, by omega, hI⟩


theorem blkS_fit (aOX aOB aOC : ℕ) (τ0 : St) (S U UB UC LX LB LC : List ℕ) (lo len Q pos0 v vb vc cap : ℕ)
    (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w) (hS : ArrL yaSrt S τ0) (hU : ArrL yaUX U τ0) (hUB : ArrL yaUB UB τ0)
    (hUC : ArrL yaUC UC τ0)
    (hlo : τ0.reg yLo = lo) (hln : τ0.reg yLn = len) (hQ : τ0.reg yQ = Q) (hld : lo + len ≤ S.length)
    (hQw : Q < 2 ^ E.w) (hAS : E.A * (S.length + 1) ≤ 2 ^ (E.w - 1))
    (hSk : ∀ x ∈ S, x % Q < U.length) (hUBl : UB.length = U.length) (hUCl : UC.length = U.length)
    (hAU : E.A * (U.length + 1) ≤ 2 ^ (E.w - 1)) (hUw : ∀ x ∈ U, x < 2 ^ E.w)
    (hpos : τ0.reg yCnt = pos0) (hcap : pos0 + len ≤ cap) (hcw : cap + 1 < 2 ^ E.w)
    (hAc : E.A * (cap + 1) ≤ 2 ^ (E.w - 1)) (hzc : τ0.reg zqCap = cap)
    (hX : τ0.reg yX = v) (hvw : v < 2 ^ E.w) (hB : τ0.reg yB = vb) (hbw : vb < 2 ^ E.w)
    (hC : τ0.reg yC = vc) (hcw' : vc < 2 ^ E.w)
    (hO : aOX ≠ aOB ∧ aOX ≠ aOC ∧ aOB ≠ aOC)
    (hOU : aOX ∉ [yaSrt, yaUX, yaUB, yaUC] ∧ aOB ∉ [yaSrt, yaUX, yaUB, yaUC] ∧ aOC ∉ [yaSrt, yaUX, yaUB, yaUC])
    (hLX : ArrL aOX LX τ0) (hLB : ArrL aOB LB τ0) (hLC : ArrL aOC LC τ0)
    (hLXl : LX.length = pos0) (hLBl : LB.length = pos0) (hLCl : LC.length = pos0) :
    ∃ τ c, den E (blkS aOX aOB aOC) τ0 = (.ok (τ.set yD len), c) ∧ c ≤ len * 48 + 20 ∧
      EmInv aOX aOB aOC E.w S U UB UC lo Q v vb vc pos0 LX LB LC τ0 len τ := by
  obtain ⟨τ, c, hd, hc, hI⟩ := emit_den (E := E) aOX aOB aOC τ0 S U UB UC LX LB LC lo len Q pos0 v vb vc cap hA1 hw
    hS hU hUB hUC hlo hln hQ hld hQw hAS hSk hUBl hUCl hAU hUw hpos hcap hcw hAc hX hvw hB hbw hC hcw' hO hOU hLX hLB
    hLC hLXl hLBl hLCl
  have hlnw : len < 2 ^ E.w := by omega
  have hva : ev E τ0 (.bin .add (.r yCnt) (.r yLn)) = pos0 + len :=
    ev_add (ev_r' hpos (by omega)) (ev_r' hln hlnw) (by omega)
  have hvb : ev E τ0 (.bin .add (.r zqCap) (.k 1)) = cap + 1 :=
    ev_add (ev_r' hzc (by omega)) (evK _ _ (by omega)) hcw
  refine ⟨τ, _, by rw [blkS, al_ite_t rfl rfl (by rw [hva, hvb]; omega), hd], by simp; omega, hI⟩

theorem blkS_over (aOX aOB aOC : ℕ) (τ0 : St) (len pos0 cap : ℕ) (hw : 1 ≤ E.w)
    (hln : τ0.reg yLn = len) (hpos : τ0.reg yCnt = pos0) (hov : cap < pos0 + len) (hsw : pos0 + len < 2 ^ E.w)
    (hcw : cap + 1 < 2 ^ E.w) (hzc : τ0.reg zqCap = cap) :
    den E (blkS aOX aOB aOC) τ0 = (.ok (τ0.set yCnt (cap + 1)), 16) := by
  have hva : ev E τ0 (.bin .add (.r yCnt) (.r yLn)) = pos0 + len :=
    ev_add (ev_r' hpos (by omega)) (ev_r' hln (by omega)) hsw
  have hvb : ev E τ0 (.bin .add (.r zqCap) (.k 1)) = cap + 1 :=
    ev_add (ev_r' hzc (by omega)) (evK _ _ (by omega)) hcw
  rw [blkS, al_ite_f rfl rfl (by rw [hva, hvb]; omega), den_asg_eq rfl hvb hcw]; simp

def sPreW : List ℕ := [yX, yB, yC, yRv, bV, bLo, bHi, bMid, bR, yLo, yLn]

theorem sPre_den (τ : St) (S V VB VC : List ℕ) (t ρ p off Q K : ℕ)
    (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w) (hS : ArrL yaSrt S τ) (hSs : S.Pairwise (· ≤ ·))
    (hV : ArrL yaVX V τ) (hVB : ArrL yaVB VB τ) (hVC : ArrL yaVC VC τ)
    (hVBl : VB.length = V.length) (hVCl : VC.length = V.length)
    (hAV : E.A * (V.length + 1) ≤ 2 ^ (E.w - 1)) (hVw : ∀ x ∈ V, x < 2 ^ E.w) (hVBw : ∀ x ∈ VB, x < 2 ^ E.w)
    (hVCw : ∀ x ∈ VC, x < 2 ^ E.w)
    (hI : τ.reg yI = t) (ht : t < V.length) (hR : τ.reg yRho = ρ) (hP : τ.reg yP = p) (hp : 0 < p) (hρp : ρ < p)
    (hOf : τ.reg eOff = off) (hoffw : off < 2 ^ E.w) (hQ : τ.reg yQ = Q) (hpQ : (p + 1) * Q < 2 ^ E.w)
    (hρw : ρ + p < 2 ^ E.w)
    (hN : τ.reg bN = S.length) (hK : τ.reg bS = K) (hKw : K < 2 ^ E.w) (hSK : S.length < 2 ^ K)
    (hAS : E.A * (2 * S.length + 2) ≤ 2 ^ (E.w - 1)) :
    ∃ τ' c, den E sPre τ = (.ok τ', c) ∧ c ≤ 86 * K + 80 ∧
      τ'.reg yX = V[t] ∧ τ'.reg yB = VB[t]'(by omega) ∧ τ'.reg yC = VC[t]'(by omega) ∧
      τ'.reg yLo = (S.filter (· < rqF E.w ρ p off (VB[t]'(by omega)) * Q)).length ∧
      τ'.reg yLn = (S.filter (· < (rqF E.w ρ p off (VB[t]'(by omega)) + 1) * Q)).length -
        (S.filter (· < rqF E.w ρ p off (VB[t]'(by omega)) * Q)).length ∧
      (∀ y, y ∉ sPreW → τ'.reg y = τ.reg y) ∧ τ'.arr = τ.arr ∧ τ'.pos = τ.pos := by
  have hVl : V.length < 2 ^ E.w := lt_of_A hA1 hw hAV
  have htw : t < 2 ^ E.w := by omega
  have hAt : E.A * (τ.reg yI + 1) ≤ 2 ^ (E.w - 1) := by rw [hI]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAV
  have hIw : τ.reg yI < 2 ^ E.w := by omega
  have g1 := al_ldr (E := E) τ yX yaVX yI hIw hAt (by rw [hI, hV t ht]; exact hVw _ (List.getElem_mem _))
  set τ1 := τ.set yX (τ.arr yaVX (τ.reg yI))
  have g2 := al_ldr (E := E) τ1 yB yaVB yI (by simpa [τ1] using hIw) (by simpa [τ1] using hAt)
    (by simp only [τ1, St.set_arr, St.set_reg]; rw [if_neg (by decide), hI, hVB t (by omega)];
        exact hVBw _ (List.getElem_mem _))
  set τ2 := τ1.set yB (τ1.arr yaVB (τ1.reg yI))
  have g3 := al_ldr (E := E) τ2 yC yaVC yI (by simpa [τ2, τ1] using hIw) (by simpa [τ2, τ1] using hAt)
    (by simp only [τ2, τ1, St.set_arr, St.set_reg]; rw [if_neg (by decide), if_neg (by decide), hI, hVC t (by omega)];
        exact hVCw _ (List.getElem_mem _))
  set τ3 := τ2.set yC (τ2.arr yaVC (τ2.reg yI))
  have r3B : τ3.reg yB = VB[t]'(by omega) := by simp [τ3, τ2, τ1, hI, hVB t (by omega)]
  have r3R : τ3.reg yRho = ρ := by simp [τ3, τ2, τ1, hR]
  have r3P : τ3.reg yP = p := by simp [τ3, τ2, τ1, hP]
  have r3O : τ3.reg eOff = off := by simp [τ3, τ2, τ1, hOf]
  set vb := VB[t]'(by omega)
  have hvbw : vb < 2 ^ E.w := hVBw _ (List.getElem_mem _)
  have hpw : p < 2 ^ E.w := by omega
  set rz := (vb + off) % 2 ^ E.w % p
  have hrz : rz < p := Nat.mod_lt _ hp
  have v4 : ev E τ3 rqE = rqF E.w ρ p off vb := by
    unfold rqE rqF
    have a1 : ev E τ3 (.bin .add (.r yRho) (.r yP)) = ρ + p := ev_add (ev_r' r3R (by omega)) (ev_r' r3P hpw) hρw
    have a2 : ev E τ3 (.bin .rem (.bin .add (.r yB) (.r eOff)) (.r yP)) = rz := by
      simp only [ev, opv]; rw [r3B, r3O, r3P, Nat.mod_eq_of_lt hvbw, Nat.mod_eq_of_lt hoffw, Nat.mod_eq_of_lt hpw]
    rw [ev_rem (ev_sub a1 a2 (by omega) hρw) (ev_r' r3P hpw)]
  have hrq : rqF E.w ρ p off vb < p := Nat.mod_lt _ hp
  set rq := rqF E.w ρ p off vb
  have g4 := den_asg_eq (E := E) (x := yRv) (σ := τ3) rfl v4 (by omega)
  set τ4 := τ3.set yRv rq
  have hQw : Q < 2 ^ E.w := by nlinarith
  have hrQ : (rq + 1) * Q < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hpQ
  have hrQ' : rq * Q < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hrQ
  have r4Q : τ4.reg yQ = Q := by simp [τ4, τ3, τ2, τ1, hQ]
  have r4v : τ4.reg yRv = rq := by simp [τ4]
  have v5 : ev E τ4 (.bin .mul (.r yRv) (.r yQ)) = rq * Q := ev_mul (ev_r' r4v (by omega)) (ev_r' r4Q hQw) hrQ'
  have g5 := den_asg_eq (E := E) (x := bV) (σ := τ4) rfl v5 hrQ'
  set τ5 := τ4.set bV (rq * Q)
  have f5 : ∀ y, y ∉ sPreW → τ5.reg y = τ.reg y := fun y hy => by
    simp only [sPreW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [τ5, τ4, τ3, τ2, τ1, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1]
  obtain ⟨τ6, c6, g6, hc6, l6, f6, a6, p6⟩ := bs_den (E := E) yaSrt S (rq * Q) K τ5 hA1 hw hAS
    (hS.congr (by simp [τ5, τ4, τ3, τ2, τ1])) hSs (by rw [f5 _ (by decide), hN]) (by simp [τ5]) hrQ'
    (by rw [f5 _ (by decide), hK]) hKw hSK
  set lo := (S.filter (· < rq * Q)).length
  have hlo : lo ≤ S.length := List.length_filter_le _ _
  have hSl : S.length < 2 ^ E.w := by have := lt_of_A hA1 hw (x := 2 * S.length + 1) (by simpa using hAS); omega
  have g7 := al_mov (E := E) τ6 yLo bLo (by rw [l6]; omega)
  set τ7 := τ6.set yLo (τ6.reg bLo)
  have r7v : τ7.reg yRv = rq := by
    simp only [τ7, St.set_reg]; rw [if_neg (by decide), f6 _ (by decide) (by decide) (by decide) (by decide)]; simp [τ5, r4v]
  have r7Q : τ7.reg yQ = Q := by
    simp only [τ7, St.set_reg]; rw [if_neg (by decide), f6 _ (by decide) (by decide) (by decide) (by decide)]; simp [τ5, r4Q]
  have v8 : ev E τ7 (.bin .mul (.bin .add (.r yRv) (.k 1)) (.r yQ)) = (rq + 1) * Q :=
    ev_mul (ev_add (ev_r' r7v (by omega)) (evK _ _ (by omega)) (by omega)) (ev_r' r7Q hQw) hrQ
  have g8 := den_asg_eq (E := E) (x := bV) (σ := τ7) rfl v8 hrQ
  set τ8 := τ7.set bV ((rq + 1) * Q)
  have f8 : ∀ y, y ∉ sPreW → τ8.reg y = τ.reg y := fun y hy => by
    have hy' := hy
    simp only [sPreW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy'
    simp only [τ8, τ7, St.set_reg]; rw [if_neg hy'.2.2.2.2.1, if_neg hy'.2.2.2.2.2.2.2.2.2.1,
      f6 _ hy'.2.2.2.2.2.1 hy'.2.2.2.2.2.2.1 hy'.2.2.2.2.2.2.2.1 hy'.2.2.2.2.2.2.2.2.1, f5 y hy]
  obtain ⟨τ9, c9, g9, hc9, l9, f9, a9, p9⟩ := bs_den (E := E) yaSrt S ((rq + 1) * Q) K τ8 hA1 hw hAS
    (hS.congr (by simp [τ8, τ7, a6, τ5, τ4, τ3, τ2, τ1])) hSs (by rw [f8 _ (by decide), hN]) (by simp [τ8]) hrQ
    (by rw [f8 _ (by decide), hK]) hKw hSK
  set hi := (S.filter (· < (rq + 1) * Q)).length
  have r9lo : τ9.reg yLo = lo := by
    rw [f9 _ (by decide) (by decide) (by decide) (by decide)]; simp [τ8, τ7, l6]
  have hhi : hi ≤ S.length := List.length_filter_le _ _
  have v10 : ev E τ9 (.bin .sub (.r bLo) (.r yLo)) = hi - lo := by
    have hle : lo ≤ hi := by
      simp only [lo, hi]
      have hm : rq * Q ≤ (rq + 1) * Q := Nat.mul_le_mul_right _ (by omega)
      have e1 : (S.filter (· < (rq + 1) * Q)).filter (· < rq * Q) = S.filter (· < rq * Q) := by
        rw [List.filter_filter]; congr 1; funext x
        generalize rq * Q = A at hm ⊢; generalize (rq + 1) * Q = B at hm ⊢
        rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [← e1]; exact List.length_filter_le _ _
    exact ev_sub (ev_r' l9 (by omega)) (ev_r' r9lo (by omega)) hle (by omega)
  have g10 := den_asg_eq (E := E) (x := yLn) (σ := τ9) rfl v10 (by omega)
  have hden : ∃ c, den E sPre τ = (.ok (τ9.set yLn (hi - lo)), c) ∧ c ≤ 86 * K + 80 := by
    rw [sPre, den_seq_ok g1, den_seq_ok g2, den_seq_ok g3, den_seq_ok g4, den_seq_ok g5, den_seq_ok g6,
      den_seq_ok g7, den_seq_ok g8, den_seq_ok g9, g10]
    exact ⟨_, rfl, by simp [rqE]; omega⟩
  obtain ⟨c, hden, hc⟩ := hden
  have fr : ∀ y, y ∉ sPreW → (τ9.set yLn (hi - lo)).reg y = τ.reg y := fun y hy => by
    have hy' := hy
    simp only [sPreW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy'
    obtain ⟨-, -, -, -, -, h6, h7, h8, h9, -, h11⟩ := hy'
    simp only [St.set_reg]; rw [if_neg h11, f9 _ h6 h7 h8 h9, f8 y hy]
  have fr9 : ∀ y, y ≠ bLo → y ≠ bHi → y ≠ bMid → y ≠ bR → y ≠ yLo → y ≠ bV → τ9.reg y = τ6.reg y := by
    intro y h1 h2 h3 h4 h5 h6
    rw [f9 _ h1 h2 h3 h4]; simp [τ8, τ7, h5, h6]
  have fr6 : ∀ y, y ≠ bLo → y ≠ bHi → y ≠ bMid → y ≠ bR → y ≠ bV → y ≠ yRv → τ6.reg y = τ3.reg y := by
    intro y h1 h2 h3 h4 h5 h6
    rw [f6 _ h1 h2 h3 h4]; simp [τ5, τ4, h5, h6]
  refine ⟨τ9.set yLn (hi - lo), c, hden, hc, ?_, ?_, ?_, ?_, by simp, fr, ?_, ?_⟩
  · simp only [St.set_reg]; rw [if_neg (by decide), fr9 _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), fr6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [τ3, τ2, τ1, hI, hV t ht]
  · simp only [St.set_reg]; rw [if_neg (by decide), fr9 _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), fr6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact r3B
  · simp only [St.set_reg]; rw [if_neg (by decide), fr9 _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), fr6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [τ3, τ2, τ1, hI, hVC t (by omega)]
  · simp only [St.set_reg]; rw [if_neg (by decide)]; exact r9lo
  · simp [a9, τ8, τ7, a6, τ5, τ4, τ3, τ2, τ1]
  · simp [p9, τ8, τ7, p6, τ5, τ4, τ3, τ2, τ1]

/-- The block of a sorted list with keys in `[r Q, (r+1) Q)`, by positions. -/
def blq (S : List ℕ) (Q r : ℕ) : List ℕ :=
  (S.drop (S.filter (· < r * Q)).length).take ((S.filter (· < (r + 1) * Q)).length - (S.filter (· < r * Q)).length)

def EXL (S U V VB : List ℕ) (Q w ρ p off : ℕ) (t : ℕ) : List ℕ :=
  (List.range t).flatMap fun t' => emX U Q (gD V t') (blq S Q (rqF w ρ p off (gD VB t')))
def EVL (S UB VB VW : List ℕ) (Q w ρ p off : ℕ) (t : ℕ) : List ℕ :=
  (List.range t).flatMap fun t' => emV w UB Q (gD VW t') (blq S Q (rqF w ρ p off (gD VB t')))

theorem EXL_succ (S U V VB : List ℕ) (Q w ρ p off t : ℕ) : EXL S U V VB Q w ρ p off (t + 1) =
    EXL S U V VB Q w ρ p off t ++ emX U Q (gD V t) (blq S Q (rqF w ρ p off (gD VB t))) := by
  simp [EXL, List.range_succ, List.flatMap_append]
theorem EVL_succ (S UB VB VW : List ℕ) (Q w ρ p off t : ℕ) : EVL S UB VB VW Q w ρ p off (t + 1) =
    EVL S UB VB VW Q w ρ p off t ++ emV w UB Q (gD VW t) (blq S Q (rqF w ρ p off (gD VB t))) := by
  simp [EVL, List.range_succ, List.flatMap_append]
theorem EVL_len (S U UB V VB VW : List ℕ) (Q w ρ p off t : ℕ) :
    (EVL S UB VB VW Q w ρ p off t).length = (EXL S U V VB Q w ρ p off t).length := by
  induction t with
  | zero => simp [EVL, EXL]
  | succ t ih => rw [EVL_succ, EXL_succ, List.length_append, List.length_append, ih]; simp [emV, emX]
theorem EXL_mono (S U V VB : List ℕ) (Q w ρ p off t : ℕ) :
    (EXL S U V VB Q w ρ p off t).length ≤ (EXL S U V VB Q w ρ p off (t + 1)).length := by
  rw [EXL_succ, List.length_append]; omega

def sLW : List ℕ := [yX, yB, yC, yRv, bV, bLo, bHi, bMid, bR, yLo, yLn, yD, yK, yCnt, yI]

/-- What the main loop keeps. -/
def SlInv (aOX aOB aOC : ℕ) (w : ℕ) (S U UB UC V VB VC : List ℕ) (Q ρ p off cap : ℕ) (σ0 : St) (t : ℕ) (τ : St) :
    Prop :=
  (if (EXL S U V VB Q w ρ p off t).length ≤ cap then
      τ.reg yCnt = (EXL S U V VB Q w ρ p off t).length ∧ ArrL aOX (EXL S U V VB Q w ρ p off t) τ ∧
      ArrL aOB (EVL S UB VB VB Q w ρ p off t) τ ∧ ArrL aOC (EVL S UC VB VC Q w ρ p off t) τ
    else τ.reg yCnt = cap + 1) ∧
  (∀ y, y ∉ sLW → τ.reg y = σ0.reg y) ∧ (∀ a, a ≠ aOX → a ≠ aOB → a ≠ aOC → τ.arr a = σ0.arr a)

theorem sLoop_den (aOX aOB aOC : ℕ) (σ0 : St) (S U UB UC V VB VC : List ℕ) (ρ p off Q K cap : ℕ)
    (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w) (hS : ArrL yaSrt S σ0) (hSs : S.Pairwise (· ≤ ·))
    (hU : ArrL yaUX U σ0) (hUB : ArrL yaUB UB σ0) (hUC : ArrL yaUC UC σ0)
    (hUBl : UB.length = U.length) (hUCl : UC.length = U.length) (hAU : E.A * (U.length + 1) ≤ 2 ^ (E.w - 1))
    (hUw : ∀ x ∈ U, x < 2 ^ E.w) (hSk : ∀ x ∈ S, x % Q < U.length)
    (hV : ArrL yaVX V σ0) (hVB : ArrL yaVB VB σ0) (hVC : ArrL yaVC VC σ0)
    (hVBl : VB.length = V.length) (hVCl : VC.length = V.length)
    (hAV : E.A * (V.length + 1) ≤ 2 ^ (E.w - 1)) (hVw : ∀ x ∈ V, x < 2 ^ E.w) (hVBw : ∀ x ∈ VB, x < 2 ^ E.w)
    (hVCw : ∀ x ∈ VC, x < 2 ^ E.w) (hNV : σ0.reg yNV = V.length)
    (hR : σ0.reg yRho = ρ) (hP : σ0.reg yP = p) (hp : 0 < p) (hρp : ρ < p)
    (hOf : σ0.reg eOff = off) (hoffw : off < 2 ^ E.w) (hQ : σ0.reg yQ = Q) (hpQ : (p + 1) * Q < 2 ^ E.w)
    (hρw : ρ + p < 2 ^ E.w)
    (hN : σ0.reg bN = S.length) (hK : σ0.reg bS = K) (hKw : K < 2 ^ E.w) (hSK : S.length < 2 ^ K)
    (hAS : E.A * (2 * S.length + 2) ≤ 2 ^ (E.w - 1))
    (hzc : σ0.reg zqCap = cap) (hcw : cap + 1 + S.length < 2 ^ E.w) (hAc : E.A * (cap + 1) ≤ 2 ^ (E.w - 1))
    (hO : aOX ≠ aOB ∧ aOX ≠ aOC ∧ aOB ≠ aOC)
    (hOU : ∀ a ∈ [yaSrt, yaUX, yaUB, yaUC, yaVX, yaVB, yaVC], a ≠ aOX ∧ a ≠ aOB ∧ a ≠ aOC) :
    ∃ τ c, den E (sLoop aOX aOB aOC) σ0 = (.ok τ, c) ∧ c ≤ V.length * (86 * K + 103) + 48 * cap + 60 ∧
      SlInv aOX aOB aOC E.w S U UB UC V VB VC Q ρ p off cap σ0 V.length τ := by
  set σ1 := σ0.set yCnt 0
  have hNV1 : σ1.reg yNV = V.length := by simp [σ1, hNV]
  have hVl : V.length < 2 ^ E.w := lt_of_A hA1 hw hAV
  have hSl : S.length < 2 ^ E.w := by omega
  have oS := hOU yaSrt (by simp)
  have oUX := hOU yaUX (by simp)
  have oUB := hOU yaUB (by simp)
  have oUC := hOU yaUC (by simp)
  have oVX := hOU yaVX (by simp)
  have oVB := hOU yaVB (by simp)
  have oVC := hOU yaVC (by simp)
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_am (E := E) (s := sBody aOX aOB aOC) (c := yI) (n := yNV) (σ := σ1)
    (by rw [hNV1]; exact hVl) (86 * K + 100)
    (fun t => 48 * min (EXL S U V VB Q E.w ρ p off t).length (cap + 1))
    (SlInv aOX aOB aOC E.w S U UB UC V VB VC Q ρ p off cap σ1)
    ⟨by simp [EXL, EVL, σ1, ArrL], fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    (fun t ht τ hI => by
      rw [hNV1] at ht
      obtain ⟨i1, i2, i3⟩ := hI
      set τ1 := τ.set yI t
      have g : ∀ y, y ∉ sLW → τ1.reg y = σ0.reg y := fun y hy => by
        have hy' : y ≠ yI := by intro h; apply hy; simp [sLW, h]
        have hy'' : y ≠ yCnt := by intro h; apply hy; simp [sLW, h]
        simp [τ1, hy', i2 y hy, σ1, hy'']
      have ga : ∀ a, a ≠ aOX → a ≠ aOB → a ≠ aOC → τ1.arr a = σ0.arr a := fun a h1 h2 h3 => by
        simp [τ1, i3 a h1 h2 h3, σ1]
      have ar := fun (a : ℕ) (l : List ℕ) (hl : ArrL a l σ0) (h : a ≠ aOX ∧ a ≠ aOB ∧ a ≠ aOC) =>
        hl.congr1 (ga a h.1 h.2.1 h.2.2)
      obtain ⟨τ2, c2, d2, hc2, x2, b2, c2', lo2, ln2, f2, a2, -⟩ := sPre_den (E := E) τ1 S V VB VC t ρ p off Q K hA1 hw
        (ar _ _ hS oS) hSs (ar _ _ hV oVX) (ar _ _ hVB oVB) (ar _ _ hVC oVC)
        hVBl hVCl hAV hVw hVBw hVCw (by simp [τ1]) ht (by rw [g _ (by decide), hR]) (by rw [g _ (by decide), hP]) hp hρp
        (by rw [g _ (by decide), hOf]) hoffw (by rw [g _ (by decide), hQ]) hpQ hρw (by rw [g _ (by decide), hN])
        (by rw [g _ (by decide), hK]) hKw hSK hAS
      have htB : t < VB.length := by omega
      have htC : t < VC.length := by omega
      have hgV : gD V t = V[t] := gD_eq V t ht
      have hgB : gD VB t = VB[t] := gD_eq VB t htB
      have hgC : gD VC t = VC[t] := gD_eq VC t htC
      have hbq : blq S Q (rqF E.w ρ p off (gD VB t)) =
          (S.drop (S.filter (· < rqF E.w ρ p off VB[t] * Q)).length).take
            ((S.filter (· < (rqF E.w ρ p off VB[t] + 1) * Q)).length -
              (S.filter (· < rqF E.w ρ p off VB[t] * Q)).length) := by rw [hgB]; rfl
      have hloS : (S.filter (· < rqF E.w ρ p off VB[t] * Q)).length ≤ S.length := List.length_filter_le _ _
      generalize (S.filter (· < rqF E.w ρ p off VB[t] * Q)).length = lo at lo2 ln2 hbq hloS
      generalize hhi : (S.filter (· < (rqF E.w ρ p off VB[t] + 1) * Q)).length = hi at ln2 hbq
      have hhiS : hi ≤ S.length := by rw [← hhi]; exact List.length_filter_le _ _
      have r2Q : τ2.reg yQ = Q := by rw [f2 _ (by decide), g _ (by decide), hQ]
      have r2C : τ2.reg yCnt = τ.reg yCnt := by rw [f2 _ (by decide)]; simp [τ1]
      have r2z : τ2.reg zqCap = cap := by rw [f2 _ (by decide), g _ (by decide), hzc]
      have a21 : ∀ a, τ2.arr a = τ.arr a := fun a => by rw [a2]; simp [τ1]
      have ar2 := fun (a : ℕ) (l : List ℕ) (hl : ArrL a l σ0) (h : a ≠ aOX ∧ a ≠ aOB ∧ a ≠ aOC) =>
        (ar a l hl h).congr1 (by rw [a2])
      have fr2 : ∀ y, y ∉ sLW → τ2.reg y = τ.reg y := fun y hy => by
        have hy1 : y ∉ sPreW := fun h => hy (by
          simp only [sPreW, sLW, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega)
        have : y ≠ yI := by intro h; apply hy; simp [sLW, h]
        rw [f2 y hy1]; simp [τ1, this]
      have hx2 : V[t] < 2 ^ E.w := hVw _ (List.getElem_mem _)
      have hb2 : VB[t] < 2 ^ E.w := hVBw _ (List.getElem_mem _)
      have hc2w : VC[t] < 2 ^ E.w := hVCw _ (List.getElem_mem _)
      have hsucc : (EXL S U V VB Q E.w ρ p off (t + 1)).length =
          (EXL S U V VB Q E.w ρ p off t).length + (hi - lo) := by
        rw [EXL_succ, List.length_append, hbq]; simp [emX]; omega
      have hQw : Q < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left Q (by omega)) hpQ
      have hOU' : aOX ∉ [yaSrt, yaUX, yaUB, yaUC] ∧ aOB ∉ [yaSrt, yaUX, yaUB, yaUC] ∧
          aOC ∉ [yaSrt, yaUX, yaUB, yaUC] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨Ne.symm oS.1, Ne.symm oUX.1, Ne.symm oUB.1, Ne.symm oUC.1⟩,
          ⟨Ne.symm oS.2.1, Ne.symm oUX.2.1, Ne.symm oUB.2.1, Ne.symm oUC.2.1⟩,
          ⟨Ne.symm oS.2.2, Ne.symm oUX.2.2, Ne.symm oUB.2.2, Ne.symm oUC.2.2⟩⟩
      by_cases hA : (EXL S U V VB Q E.w ρ p off t).length ≤ cap
      · rw [if_pos hA] at i1
        obtain ⟨c1, cX, cB, cC⟩ := i1
        by_cases hB : (EXL S U V VB Q E.w ρ p off t).length + (hi - lo) ≤ cap
        · obtain ⟨τ3, c3, d3, hc3, hj1, hj2, hj3, hj4, hj5, hj6⟩ := blkS_fit (E := E) aOX aOB aOC τ2 S U UB UC
            (EXL S U V VB Q E.w ρ p off t) (EVL S UB VB VB Q E.w ρ p off t) (EVL S UC VB VC Q E.w ρ p off t) lo
            (hi - lo) Q _ V[t] VB[t] VC[t] cap hA1 hw (ar2 _ _ hS oS) (ar2 _ _ hU oUX) (ar2 _ _ hUB oUB)
            (ar2 _ _ hUC oUC) lo2 ln2 r2Q (by omega) hQw (le_trans (Nat.mul_le_mul_left _ (by omega)) hAS)
            hSk hUBl hUCl hAU hUw (by rw [r2C, c1]) hB (by omega) hAc r2z x2 hx2 b2 hb2 c2' hc2w hO hOU'
            (cX.congr1 (a21 _)) (cB.congr1 (a21 _)) (cC.congr1 (a21 _))
            rfl (EVL_len S U UB V VB VB Q E.w ρ p off t) (EVL_len S U UC V VB VC Q E.w ρ p off t)
          refine ⟨τ3.set yD (hi - lo), c2 + c3, by rw [sBody, den_seq_ok d2, d3], ?_, ?_, ?_, ?_⟩
          · rw [hsucc, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]; omega
          · rw [if_pos (by omega)]
            refine ⟨by simp [hj1, hsucc], ?_, ?_, ?_⟩
            · rw [EXL_succ, hbq, hgV]; exact hj4.set _ _
            · rw [EVL_succ, hbq, hgB]; exact hj5.set _ _
            · rw [EVL_succ, hbq, hgC]; exact hj6.set _ _
          · intro y hy
            have h1 : y ≠ yD := by intro h; apply hy; simp [sLW, h]
            have h2 : y ≠ yK := by intro h; apply hy; simp [sLW, h]
            have h3 : y ≠ yCnt := by intro h; apply hy; simp [sLW, h]
            simp only [St.set_reg]; rw [if_neg h1, hj2 y h2 h3 h1, fr2 y hy, i2 y hy]
          · intro a h1 h2 h3; simp only [St.set_arr]; rw [hj3 a h1 h2 h3, a21]; exact i3 a h1 h2 h3
        · have d3 := blkS_over (E := E) aOX aOB aOC τ2 (hi - lo) _ cap hw ln2 (by rw [r2C, c1]) (by omega)
            (by omega) (by omega) r2z
          refine ⟨τ2.set yCnt (cap + 1), c2 + 16, by rw [sBody, den_seq_ok d2, d3], ?_, ?_, ?_, ?_⟩
          · rw [hsucc, Nat.min_eq_left (by omega), Nat.min_eq_right (by omega)]; omega
          · rw [if_neg (by omega)]; simp
          · intro y hy
            have h3 : y ≠ yCnt := by intro h; apply hy; simp [sLW, h]
            simp only [St.set_reg]; rw [if_neg h3, fr2 y hy, i2 y hy]
          · intro a h1 h2 h3; simp only [St.set_arr]; rw [a21]; exact i3 a h1 h2 h3
      · rw [if_neg hA] at i1
        have d3 := blkS_over (E := E) aOX aOB aOC τ2 (hi - lo) (cap + 1) cap hw ln2 (by rw [r2C, i1]) (by omega)
          (by omega) (by omega) r2z
        have hm1 := EXL_mono S U V VB Q E.w ρ p off t
        refine ⟨τ2.set yCnt (cap + 1), c2 + 16, by rw [sBody, den_seq_ok d2, d3], ?_, ?_, ?_, ?_⟩
        · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]; omega
        · rw [if_neg (by omega)]; simp
        · intro y hy
          have h3 : y ≠ yCnt := by intro h; apply hy; simp [sLW, h]
          simp only [St.set_reg]; rw [if_neg h3, fr2 y hy, i2 y hy]
        · intro a h1 h2 h3; simp only [St.set_arr]; rw [a21]; exact i3 a h1 h2 h3)
  rw [hNV1] at hr hc hI
  obtain ⟨i1, i2, i3⟩ := hI
  refine ⟨τ.set yI V.length, 2 + c', by rw [sLoop, den_seq_ok (al_set0 _ _), hr], ?_, ?_, ?_, ?_⟩
  · have : min (EXL S U V VB Q E.w ρ p off V.length).length (cap + 1) ≤ cap + 1 := Nat.min_le_right _ _
    rw [show 86 * K + 100 + 3 = 86 * K + 103 by ring] at hc
    omega
  · split_ifs at i1 ⊢ with hh
    · obtain ⟨c1, cX, cB, cC⟩ := i1; exact ⟨by simp [c1], cX.set _ _, cB.set _ _, cC.set _ _⟩
    · simp [i1]
  · intro y hy
    have h1 : y ≠ yI := by intro h; apply hy; simp [sLW, h]
    have h3 : y ≠ yCnt := by intro h; apply hy; simp [sLW, h]
    simp only [St.set_reg]; rw [if_neg h1, i2 y hy]; simp [σ1, h3]
  · intro a h1 h2 h3; simp only [St.set_arr]; rw [i3 a h1 h2 h3]; simp [σ1]


end

end SS.Fast.Impl.HL
