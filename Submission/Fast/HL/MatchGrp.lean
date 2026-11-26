import Submission.Fast.HL.Search
import Submission.Fast.HL.PatPar
import Submission.Fast.HL.OutBridge

/-!
# Group sizes of the match keys and their prefix sums

`groupsC aHK aLK aPS`: for each high key `HK[i]` two lower-bound searches in the sorted low keys give the size of
its group; the running sum is stored as `aPS[i+1]` (with `aPS[0] = 0`), and register `mgM` ends with the number
of match keys `(allK B Rq HK LK).length`.
-/

namespace SS.Fast.Impl.HL

open SS.Fast.Det

scoped notation "mgN" => (1100 : ℕ)
scoped notation "mgB" => (1101 : ℕ)
scoped notation "mgR" => (1102 : ℕ)
scoped notation "mgI" => (1103 : ℕ)
scoped notation "mgT" => (1104 : ℕ)
scoped notation "mgM" => (1105 : ℕ)
scoped notation "mgK" => (1106 : ℕ)
scoped notation "mgL" => (1107 : ℕ)
scoped notation "mgU" => (1108 : ℕ)
scoped notation "mgS" => (1109 : ℕ)

/-- One high key: `mgS += #{LK < t + B} - #{LK < t}` with `t = HK[i] % Rq * B`, then `aPS[i+1] := mgS`. -/
def grpBody (aHK aLK aPS : ℕ) : Cm :=
  .seq (.asg mgT (.bin .mul (.bin .rem (.ld aHK (.r mgI)) (.r mgR)) (.r mgB)))
  (.seq (.asg bV (.bin .add (.r mgT) (.r mgB)))
  (.seq (bsC aLK)
  (.seq (.asg mgU (.r bLo))
  (.seq (.asg bV (.r mgT))
  (.seq (bsC aLK)
  (.seq (.asg mgS (.bin .add (.r mgS) (.bin .sub (.r mgU) (.r bLo))))
    (.sto aPS (.bin .add (.r mgI) (.k 1)) (.r mgS))))))))

/-- Prefix sums of the group sizes into `aPS[0..mgN]`, their total into `mgM`. -/
def groupsC (aHK aLK aPS : ℕ) : Cm :=
  .seq (.asg bN (.r mgL)) (.seq (.asg bS (.r mgK)) (.seq (.asg mgS (.k 0)) (.seq (.sto aPS (.k 0) (.k 0))
    (.seq (.rep mgI mgN (grpBody aHK aLK aPS)) (.asg mgM (.r mgS))))))

/-- The registers `groupsC` may write. -/
def grpW : List ℕ := [bN, bS, bV, bLo, bHi, bMid, bR, mgI, mgT, mgU, mgS, mgM]

section
variable {E : Env}

theorem bs_run (a : ℕ) (l : List ℕ) (v K : ℕ) (σ : St) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (2 * l.length + 2) ≤ 2 ^ (E.w - 1)) (hla : ArrL a l σ) (hs : l.Pairwise (· ≤ ·))
    (hN : σ.reg bN = l.length) (hV : σ.reg bV = v) (hv : v < 2 ^ E.w) (hK : σ.reg bS = K) (hKw : K < 2 ^ E.w)
    (hlK : l.length < 2 ^ K) :
    Runs E (bsC a) σ fun τ c => c ≤ 43 * K + 7 ∧ τ.reg bLo = (l.filter (· < v)).length ∧
      (∀ y, y ≠ bLo → y ≠ bHi → y ≠ bMid → y ≠ bR → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  obtain ⟨τ, c, h1, h2⟩ := bs_den a l v K σ hA hw hNw hla hs hN hV hv hK hKw hlK
  exact ⟨τ, c, h1, h2⟩

theorem filter_lt_mono (L : List ℕ) {a b : ℕ} (h : a ≤ b) :
    (L.filter (· < a)).length ≤ (L.filter (· < b)).length := by
  have := OM.filter_lt_split L a b h; omega

theorem filter_lt_le_len (L : List ℕ) (a : ℕ) : (L.filter (· < a)).length ≤ L.length :=
  List.length_filter_le _ _

theorem allK_length_le (B Rq : ℕ) (HK LK : List ℕ) :
    (allK B Rq HK LK).length ≤ HK.length * LK.length := by
  unfold allK grps
  rw [List.length_flatten, List.map_map]
  induction HK with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp, List.length_map]
    have : (grp B Rq LK h).length ≤ LK.length := List.length_filter_le _ _
    rw [Nat.succ_mul]; omega

theorem grps_len_get (B Rq : ℕ) (HK LK : List ℕ) (k : ℕ) (hk : k < HK.length) :
    preLen (grps B Rq HK LK) (k + 1) = preLen (grps B Rq HK LK) k + (grp B Rq LK HK[k]).length := by
  rw [preLen_succ _ _ (by simp [grps]; exact hk)]
  simp [grps]

theorem preLen_le_allK (B Rq : ℕ) (HK LK : List ℕ) (k : ℕ) (hk : k ≤ HK.length) :
    preLen (grps B Rq HK LK) k ≤ (allK B Rq HK LK).length := by
  have hgl : (grps B Rq HK LK).length = HK.length := by simp [grps]
  have := preLen_mono (grps B Rq HK LK) hk
  rw [← hgl, preLen_length] at this; exact this

/-- **Group prefix sums.** `aPS[j] = preLen (grps …) j` for `j ≤ HK.length`, `mgM = (allK …).length`. -/
theorem groupsC_den (aHK aLK aPS : ℕ) (HK LK : List ℕ) (B Rq K : ℕ) (σ : St)
    (h1 : aPS ≠ aHK) (h2 : aPS ≠ aLK) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hRq : 0 < Rq) (hB : 0 < B) (hRB : Rq * B < 2 ^ E.w) (hHw : ∀ x ∈ HK, x < 2 ^ E.w) (hL : SSorted LK)
    (hAH : E.A * (HK.length + 2) ≤ 2 ^ (E.w - 1)) (hAL : E.A * (2 * LK.length + 2) ≤ 2 ^ (E.w - 1))
    (hMw : (allK B Rq HK LK).length < 2 ^ E.w)
    (hHa : ArrL aHK HK σ) (hLa : ArrL aLK LK σ)
    (xN : σ.reg mgN = HK.length) (xB : σ.reg mgB = B) (xR : σ.reg mgR = Rq) (xL : σ.reg mgL = LK.length)
    (xK : σ.reg mgK = K) (hKw : K < 2 ^ E.w) (hLK : LK.length < 2 ^ K) :
    ∃ τ c, den E (groupsC aHK aLK aPS) σ = (.ok τ, c) ∧ c ≤ HK.length * (86 * K + 60) + 20 ∧
      τ.reg mgM = (allK B Rq HK LK).length ∧
      (∀ j, j ≤ HK.length → τ.arr aPS j = preLen (grps B Rq HK LK) j) ∧
      (∀ j, HK.length < j → τ.arr aPS j = σ.arr aPS j) ∧ (∀ b, b ≠ aPS → τ.arr b = σ.arr b) ∧
      (∀ y, y ∉ grpW → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos := by
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hA1 : HK.length + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAH
  have hA2 : 2 * LK.length + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAL
  have hA0 : E.A ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hAH
  have hs : LK.Pairwise (· ≤ ·) := List.Pairwise.imp (fun h => le_of_lt h) hL
  set G := grps B Rq HK LK with hG
  let I : ℕ → St → Prop := fun k τ =>
    τ.reg mgS = preLen G k ∧ τ.reg bN = LK.length ∧ τ.reg bS = K ∧ (∀ y, y ∉ grpW → τ.reg y = σ.reg y) ∧
      (∀ j, j ≤ k → τ.arr aPS j = preLen G j) ∧ (∀ j, k < j → τ.arr aPS j = σ.arr aPS j) ∧
      (∀ b, b ≠ aPS → τ.arr b = σ.arr b) ∧ τ.pos = σ.pos
  suffices hR : Runs E (groupsC aHK aLK aPS) σ fun τ c => c ≤ HK.length * (86 * K + 60) + 20 ∧
      τ.reg mgM = (allK B Rq HK LK).length ∧
      (∀ j, j ≤ HK.length → τ.arr aPS j = preLen (grps B Rq HK LK) j) ∧
      (∀ j, HK.length < j → τ.arr aPS j = σ.arr aPS j) ∧ (∀ b, b ≠ aPS → τ.arr b = σ.arr b) ∧
      (∀ y, y ∉ grpW → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos by
    obtain ⟨τ, c, hd, hq⟩ := hR; exact ⟨τ, c, hd, hq⟩
  unfold groupsC
  refine runs_asg_seq (by okt [xL]; omega) ?_
  refine runs_asg_seq (by okt [xK]; omega) ?_
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_sto_seq (by okt []; omega) (by okt []; omega) (by okt []; omega) ?_
  refine runs_rep_seq (by okt [xN]; omega) (86 * K + 50) I ?_ ?_ ?_
  · refine ⟨by simp [preLen_zero], by simp [xL], by simp [xK], ?_, ?_, ?_, ?_, by simp⟩
    · intro y hy
      simp only [grpW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp [hy]
    · intro j hj; have : j = 0 := by omega
      subst this; simp [preLen_zero]
    · intro j hj; simp; omega
    · intro b hb; funext i; simp [hb]
  · intro k hk τ hI
    simp only [St.setA_reg, St.set_reg] at hk; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide),
      xN] at hk
    obtain ⟨iS, iN, iK, ifr, ia1, ia2, ia3, ipos⟩ := hI
    have fr : ∀ y, y ∉ grpW → τ.reg y = σ.reg y := ifr
    have uB : τ.reg mgB = B := by rw [fr _ (by decide), xB]
    have uR : τ.reg mgR = Rq := by rw [fr _ (by decide), xR]
    have uH : τ.arr aHK k = HK[k] := by rw [ia3 _ (Ne.symm h1)]; exact hHa k hk
    have tLa : ArrL aLK LK τ := fun i hi => by rw [ia3 _ (Ne.symm h2)]; exact hLa i hi
    have hHk : HK[k] < 2 ^ E.w := hHw _ (List.getElem_mem _)
    set t := HK[k] % Rq * B with ht
    have htB : t + B ≤ Rq * B := by
      have := Nat.mod_lt HK[k] hRq
      rw [ht, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ this
    have hkA : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAH
    have hkA2 : E.A * (k + 1 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAH
    unfold grpBody
    have hRqw : Rq < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hB) hRB
    have hBw : B < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hRq) hRB
    have htw : HK[k] % Rq * B + B < 2 ^ E.w := by rw [← ht]; omega
    refine runs_asg_seq (by okt [uH, uR, uB]; exact ⟨⟨⟨by omega, hkA, hHk⟩, hRqw⟩, hBw, by omega⟩) ?_
    refine runs_asg_seq (by okt [uH, uR, uB]; exact ⟨by omega, hBw, htw⟩) ?_
    refine runs_seq (Runs.mono (bs_run aLK LK (t + B) K _ hA hw hAL (ArrL.of_arr tLa (by simp)) hs
      (by simp [iN]) (by simp [uH, uR, uB, ht]) (by omega) (by simp [iK]) hKw hLK) ?_)
    intro τ1 c1 ⟨hc1, hlo1, hfr1, ha1, hp1⟩
    refine runs_asg_seq (by okt []; rw [hlo1]; have := filter_lt_le_len LK (t + B); omega) ?_
    refine runs_asg_seq (by okt [hfr1 mgT (by decide) (by decide) (by decide) (by decide), uH, uR, uB]; omega) ?_
    refine runs_seq (Runs.mono (bs_run aLK LK t K _ hA hw hAL (ArrL.of_arr tLa (by simp [ha1])) hs
      (by simp [hfr1 bN (by decide) (by decide) (by decide) (by decide), iN])
      (by simp [hfr1 mgT (by decide) (by decide) (by decide) (by decide), uH, uR, uB, ht]) (by omega)
      (by simp [hfr1 bS (by decide) (by decide) (by decide) (by decide), iK]) hKw hLK) ?_)
    intro τ2 c2 ⟨hc2, hlo2, hfr2, ha2, hp2⟩
    have e2 : ∀ y, y ≠ bLo → y ≠ bHi → y ≠ bMid → y ≠ bR → y ≠ bV → y ≠ mgU → y ≠ mgT → y ≠ mgI →
        τ2.reg y = τ.reg y := by
      intro y a1 a2 a3 a4 a5 a6 a7 a8
      rw [hfr2 y a1 a2 a3 a4]; simp only [St.set_reg]; rw [if_neg a5, if_neg a6, hfr1 y a1 a2 a3 a4]
      simp only [St.set_reg]; rw [if_neg a5, if_neg a7, if_neg a8]
    have s2S : τ2.reg mgS = preLen G k := by rw [e2 _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), iS]
    have s2U : τ2.reg mgU = (LK.filter (· < t + B)).length := by
      rw [hfr2 _ (by decide) (by decide) (by decide) (by decide)]; simp [hlo1]
    have s2I : τ2.reg mgI = k := by
      rw [hfr2 _ (by decide) (by decide) (by decide) (by decide)]; simp only [St.set_reg]
      rw [if_neg (by decide), if_neg (by decide), hfr1 _ (by decide) (by decide) (by decide) (by decide)]; simp
    have hgl := OM.grp_length B Rq LK HK[k]
    have hsucc := grps_len_get B Rq HK LK k hk
    have hle := preLen_le_allK B Rq HK LK (k + 1) (by omega)
    have hmono := filter_lt_mono LK (show t ≤ t + B by omega)
    rw [← hG] at hsucc hle
    rw [← ht] at hgl
    have hf1 := filter_lt_le_len LK t
    have hf2 := filter_lt_le_len LK (t + B)
    refine runs_asg_seq (by okt [s2S, s2U, hlo2]; omega) ?_
    refine runs_sto (by okt [s2I]; omega) (by okt [s2S, s2U, hlo2]; omega) (by okt [s2I]; omega) ?_
    simp only [evn_r, evn_add, evn_sub, evn_k, St.set_reg, if_true, s2S, s2U, hlo2, s2I,
      if_neg (show (1103 : ℕ) ≠ 1109 by decide)]
    have hv : preLen G k + ((LK.filter (· < t + B)).length - (LK.filter (· < t)).length) = preLen G (k + 1) := by
      rw [hsucc, hgl]
    rw [hv]
    refine ⟨by simp only [ecost, cc_one]; omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [St.setA_reg, St.set_reg]; rw [if_neg (by decide), hfr2 _ (by decide) (by decide) (by decide)
        (by decide)]; simp [hfr1 bN (by decide) (by decide) (by decide) (by decide), iN]
    · simp only [St.setA_reg, St.set_reg]; rw [if_neg (by decide), hfr2 _ (by decide) (by decide) (by decide)
        (by decide)]; simp [hfr1 bS (by decide) (by decide) (by decide) (by decide), iK]
    · intro y hy
      have hy' := hy
      simp only [grpW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy'
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hy'
      simp only [St.setA_reg, St.set_reg]; rw [if_neg b11, e2 y b4 b5 b6 b7 b3 b10 b9 b8]; exact fr y hy
    · intro j hj
      simp only [St.setA_arr, ha2, ha1, St.set_arr]
      by_cases hj1 : j = k + 1
      · subst hj1; simp
      · rw [if_neg (by tauto)]; exact ia1 j (by omega)
    · intro j hj
      simp only [St.setA_arr, ha2, ha1, St.set_arr]
      rw [if_neg (by omega)]; exact ia2 j (by omega)
    · intro b hb; funext i
      simp only [St.setA_arr, ha2, ha1, St.set_arr]
      rw [if_neg (by tauto)]; exact congrFun (ia3 b hb) i
    · simp [hp2, hp1, ipos]
  · intro τ hI
    obtain ⟨iS, iN, iK, ifr, ia1, ia2, ia3, ipos⟩ := hI
    simp only [St.setA_reg, St.set_reg, evn_r, evn_k] at iS ia1 ia2 ⊢
    simp only [show (1100 : ℕ) ≠ 1109 by decide, show (1100 : ℕ) ≠ 622 by decide,
      show (1100 : ℕ) ≠ 616 by decide, if_false, xN] at iS ia1 ia2 ⊢
    have hend : preLen G HK.length = (allK B Rq HK LK).length := by
      have hgl : G.length = HK.length := by simp [hG, grps]
      rw [← hgl, preLen_length, hG]; rfl
    refine runs_asg (by okt [iS]; omega) ?_
    intro c' hc'
    refine ⟨?_, by simp [iS, hend], ?_, ?_, ?_, ?_, by simp [ipos]⟩
    · simp only [ecost, cc_zero] at hc' ⊢
      have : HK.length * (86 * K + 50 + 3) ≤ HK.length * (86 * K + 60) := Nat.mul_le_mul_left _ (by omega)
      omega
    · intro j hj; simpa using ia1 j hj
    · intro j hj; simpa using ia2 j hj
    · intro b hb; simpa using ia3 b hb
    · intro y hy
      have hy' := hy
      simp only [grpW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy'
      obtain ⟨-, -, -, -, -, -, -, b8, -, -, -, b12⟩ := hy'
      simp only [St.set_reg]; rw [if_neg b12, if_neg b8]
      exact ifr y hy
end

end SS.Fast.Impl.HL
