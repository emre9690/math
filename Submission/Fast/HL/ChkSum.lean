import Submission.Fast.HL.MatchVal
import Submission.Fast.HL.MatchLook
import Submission.Fast.HL.ChkIdx

/-!
# The output sum of one pattern

`sumC V aU aHK aLK aPS`: for `t < cnt` (register `sCt`), the match index `t` (mode `sMd = 0`) or `aU[t]`
(mode `1`), its key `allK[·]` (`lookupC`), its value `vX c ·` (`valC`, `c` in `vaC`), summed in the signed pair
`sS1, sS2`.
-/

open Finset SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

scoped notation "sT" => (1211 : ℕ)
scoped notation "sCt" => (1212 : ℕ)
scoped notation "sMd" => (1213 : ℕ)
scoped notation "sS1" => (1214 : ℕ)
scoped notation "sS2" => (1215 : ℕ)

/-- The arrays `valC` reads. -/
structure VArr where
  aPhi : ℕ
  aB : ℕ
  aOm : ℕ
  aF : ℕ
  aG : ℕ
  aD : ℕ
  aA : ℕ
  aE : ℕ
  aPD : ℕ
  aPA : ℕ
  aPE : ℕ
  aRZ : ℕ
  aCP : ℕ
  aCB : ℕ
  aRe : ℕ
  aIm : ℕ

def valCv (V : VArr) : Cm := valC V.aPhi V.aB V.aOm V.aF V.aG V.aD V.aA V.aE V.aPD V.aPA V.aPE V.aRZ V.aCP V.aCB
  V.aRe V.aIm

/-- The cost bound of `valC`. -/
def cvB (q d n L : ℕ) : ℕ :=
  q * (d * 103 + 260) + q * (Rmax d * (d * 506 + 723) + 70) + (n + 1) * (103 * L + 163) + 150

def sumB (V : VArr) (aU aHK aLK aPS : ℕ) : Cm :=
  .seq (.ite (.r sMd) (.k 1) (.asg lkT (.r sT)) (.asg lkT (.ld aU (.r sT))))
  (.seq (lookupC aHK aLK aPS)
  (.seq (.asg vaX (.r lkX))
  (.seq (valCv V)
  (.seq (.asg sS1 (.bin .add (.r sS1) (.r vaZ1)))
    (.asg sS2 (.bin .add (.r sS2) (.r vaZ2)))))))

def sumC (V : VArr) (aU aHK aLK aPS : ℕ) : Cm :=
  .seq (.asg sS1 (.k 0)) (.seq (.asg sS2 (.k 0)) (.rep sT sCt (sumB V aU aHK aLK aPS)))

/-- What `lookupC` needs. -/
structure LkH (E : Env) (aHK aLK aPS : ℕ) (HK LK : List ℕ) (B Rq K : ℕ) (σ : St) : Prop where
  hA : 1 ≤ E.A
  hw : 1 ≤ E.w
  hB : 0 < B
  hRw : Rq < 2 ^ E.w
  hHw : ∀ x ∈ HK, x * B + B < 2 ^ E.w
  hLw : ∀ x ∈ LK, x < 2 ^ E.w
  hL : SSorted LK
  hAH : E.A * (2 * HK.length + 4) ≤ 2 ^ (E.w - 1)
  hAL : E.A * (2 * LK.length + 2) ≤ 2 ^ (E.w - 1)
  hMw : (allK B Rq HK LK).length < 2 ^ E.w
  hHa : ArrL aHK HK σ
  hLa : ArrL aLK LK σ
  hPS : ∀ j, j ≤ HK.length → σ.arr aPS j = preLen (grps B Rq HK LK) j
  xN : σ.reg mgN = HK.length
  xB : σ.reg mgB = B
  xR : σ.reg mgR = Rq
  xL : σ.reg mgL = LK.length
  xK : σ.reg mgK = K
  hKw : K < 2 ^ E.w
  hLK : LK.length < 2 ^ K
  hHK : HK.length + 1 < 2 ^ K

theorem LkH.congr {E : Env} {aHK aLK aPS : ℕ} {HK LK : List ℕ} {B Rq K : ℕ} {σ τ : St}
    (H : LkH E aHK aLK aPS HK LK B Rq K σ) (h1 : τ.arr aHK = σ.arr aHK) (h2 : τ.arr aLK = σ.arr aLK)
    (h3 : τ.arr aPS = σ.arr aPS) (hr : ∀ y, y = mgN ∨ y = mgB ∨ y = mgR ∨ y = mgL ∨ y = mgK → τ.reg y = σ.reg y) :
    LkH E aHK aLK aPS HK LK B Rq K τ :=
  { H with
    hHa := fun i hi => by rw [h1]; exact H.hHa i hi
    hLa := fun i hi => by rw [h2]; exact H.hLa i hi
    hPS := fun j hj => by rw [h3]; exact H.hPS j hj
    xN := by rw [hr _ (by simp)]; exact H.xN
    xB := by rw [hr _ (by simp)]; exact H.xB
    xR := by rw [hr _ (by simp)]; exact H.xR
    xL := by rw [hr _ (by simp)]; exact H.xL
    xK := by rw [hr _ (by simp)]; exact H.xK }

section
variable {E : Env}

/-- A wrapping sum of two signed registers. -/
theorem runs_addZ {x a b : ℕ} {σ : St} {Q : St → ℕ → Prop} (z1 z2 : ℤ) (ha : σ.reg a = zenc E.w z1)
    (hb : σ.reg b = zenc E.w z2) (h : Q (σ.set x (zenc E.w (z1 + z2))) 4) :
    Runs E (.asg x (.bin .add (.r a) (.r b))) σ Q := by
  refine ⟨_, _, ?_, h⟩
  have h1 : σ.reg a % 2 ^ E.w = zenc E.w z1 := by rw [ha]; exact Nat.mod_eq_of_lt (zenc_lt _ _)
  have h2 : σ.reg b % 2 ^ E.w = zenc E.w z2 := by rw [hb]; exact Nat.mod_eq_of_lt (zenc_lt _ _)
  have h3 := zenc_add E.w z1 z2
  simp only [den, sf, Bool.and_self, if_true, ev, h1, h2, h3, Nat.mod_eq_of_lt (zenc_lt _ _)]
  rfl

end

section
variable {E : Env} {P : ℕ} [NeZero P]
variable {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P))
  (ρ : ZMod P) (pt : Pat q d)

/-- The value list of the sum. -/
noncomputable def vSum (AK : List ℕ) (cv : ℕ) (ix : ℕ → ℕ) (k : ℕ) : ℤ × ℤ :=
  ∑ t ∈ range k, OM.vX e F L b φ ω ρ pt cv (AK.getD (ix t) 0)

def sumFr (y : ℕ) : Prop :=
  y < 540 ∨ (558 < y ∧ y < 616) ∨ (622 < y ∧ y < 740) ∨ (775 < y ∧ y < 1110) ∨ (1114 < y ∧ y < 1121) ∨
    (1121 < y ∧ y < 1125) ∨ (1131 < y ∧ y ≠ sS1 ∧ y ≠ sS2 ∧ y ≠ sT)

theorem sumC_run (V : VArr) (aU aHK aLK aPS : ℕ) (HK LK : List ℕ) (K : ℕ) (σ : St)
    (H : ValH E e F L b φ ω ρ pt V.aPhi V.aB V.aOm V.aF V.aG V.aD V.aA V.aE V.aPD V.aPA V.aPE V.aRZ V.aCP V.aCB
      V.aRe V.aIm σ)
    (HL : LkH E aHK aLK aPS HK LK (Bz s pt) (Rmax d ^ q) K σ)
    (md cnt cv : ℕ) (hmd : md ≤ 1) (hMd : σ.reg sMd = md) (hCt : σ.reg sCt = cnt) (hcw : cnt < 2 ^ E.w)
    (hC : σ.reg vaC = cv) (hcF : cv * 2 ^ (F + 1) < 2 ^ (E.w - 2))
    (hUA : md = 1 → E.A * (cnt + 1) ≤ 2 ^ (E.w - 1)) (hUw : md = 1 → ∀ t < cnt, σ.arr aU t < 2 ^ E.w)
    (hix : ∀ t < cnt, (if md = 1 then σ.arr aU t else t) < (allK (Bz s pt) (Rmax d ^ q) HK LK).length)
    (hxw : ∀ x ∈ allK (Bz s pt) (Rmax d ^ q) HK LK, x < 2 ^ E.w)
    (hmu : ∀ x ∈ allK (Bz s pt) (Rmax d ^ q) HK LK, OM.keyOf (Bz s pt) (Rmax d ^ q) x < P →
      patOf (xk b φ ((OM.keyOf (Bz s pt) (Rmax d ^ q) x : ℕ) : ZMod P)) = pt →
      0 < mu b φ ω pt (x / (Rmax d ^ q * Bz s pt)) (x % Bz s pt)) :
    Runs E (sumC V aU aHK aLK aPS) σ fun τ c => c ≤ cnt * (86 * K + cvB q d n L + 120) + 10 ∧
      τ.reg sS1 = zenc E.w (vSum e F L b φ ω ρ pt (allK (Bz s pt) (Rmax d ^ q) HK LK) cv
        (fun t => if md = 1 then σ.arr aU t else t) cnt).1 ∧
      τ.reg sS2 = zenc E.w (vSum e F L b φ ω ρ pt (allK (Bz s pt) (Rmax d ^ q) HK LK) cv
        (fun t => if md = 1 then σ.arr aU t else t) cnt).2 ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos ∧ (∀ y, sumFr y → τ.reg y = σ.reg y) := by
  set AK := allK (Bz s pt) (Rmax d ^ q) HK LK with hAK
  set ix : ℕ → ℕ := fun t => if md = 1 then σ.arr aU t else t with hix'
  have h1w : (1 : ℕ) < 2 ^ E.w := Nat.one_lt_two_pow (by have := H.fix.hw; omega)
  unfold sumC
  refine runs_asg_seq' E 0 (by okt []; omega) (by simp) fun σ1 h1S h1f h1a h1p => ?_
  refine runs_asg_seq' E 0 (by okt []; omega) (by simp) fun σ2 h2S h2f h2a h2p => ?_
  have hfr2 : ∀ y, y ≠ sS1 → y ≠ sS2 → σ2.reg y = σ.reg y := fun y a1 a2 => by rw [h2f y a2, h1f y a1]
  have h2arr : σ2.arr = σ.arr := by rw [h2a, h1a]
  have h2pos : σ2.pos = σ.pos := by rw [h2p, h1p]
  let I : ℕ → St → Prop := fun k τ =>
    τ.reg sS1 = zenc E.w (vSum e F L b φ ω ρ pt AK cv ix k).1 ∧
    τ.reg sS2 = zenc E.w (vSum e F L b φ ω ρ pt AK cv ix k).2 ∧
    τ.arr = σ.arr ∧ τ.pos = σ.pos ∧ (∀ y, sumFr y → τ.reg y = σ.reg y)
  have hct2 : σ2.reg sCt = cnt := by rw [hfr2 _ (by decide) (by decide), hCt]
  refine runs_rep (by rw [hct2]; exact hcw) (86 * K + cvB q d n L + 115) I
    ⟨by rw [h2f _ (by decide), h1S]; simp [vSum, zenc], by rw [h2S]; simp [vSum, zenc], h2arr, h2pos,
      fun y hy => by
        simp only [sumFr] at hy
        exact hfr2 y (by omega) (by omega)⟩ ?_ ?_
  · intro k hk τ ⟨hS1, hS2, harr, hpos, hfr⟩
    rw [hct2] at hk
    have hr : ∀ y, sumFr y → y ≠ sT → (τ.set sT k).reg y = σ.reg y := fun y hy hyT => by
      simp only [St.set_reg, if_neg hyT]; exact hfr y hy
    set τ0 := τ.set sT k with hτ0
    have h0arr : τ0.arr = σ.arr := by simp [hτ0, harr]
    have h0md : τ0.reg sMd = md := by rw [hr _ (by simp [sumFr]) (by decide), hMd]
    have h0T : τ0.reg sT = k := by simp [hτ0]
    -- the index
    have hixk : ix k < AK.length := hix k hk
    refine runs_seq ?_
    have hsel : Runs E (.ite (.r sMd) (.k 1) (.asg lkT (.r sT)) (.asg lkT (.ld aU (.r sT)))) τ0
        fun τ1 c1 => c1 ≤ 12 ∧ τ1 = τ0.set lkT (ix k) := by
      refine runs_ite (by okt [h0md]; omega) (by okt []; omega) (fun h => ?_) (fun h => ?_)
      · simp only [evn_r, evn_k, h0md] at h
        have : md = 0 := by omega
        refine runs_asg (by okt [h0T]; omega) ⟨by simp, ?_⟩
        simp only [evn_r, h0T, hix', this]; simp
      · simp only [evn_r, evn_k, h0md] at h
        have hm1 : md = 1 := by omega
        have hok : okE E τ0 (.ld aU (.r sT)) := by
          refine ⟨?_, ?_, ?_⟩ <;> simp only [okE, evn_r, h0T, h0arr]
          · omega
          · exact le_trans (Nat.mul_le_mul_left _ (by omega)) (hUA hm1)
          · exact hUw hm1 k hk
        refine runs_asg hok ⟨?_, ?_⟩
        · simp only [ecost_ld, ecost_r, ecost_k, cc_one]; omega
        · simp only [evn_ld, evn_r, h0T, hix', hm1, h0arr]; simp
    obtain ⟨τ1, c1, hd1, hc1, rfl⟩ := hsel
    refine ⟨_, c1, hd1, ?_⟩
    -- lookup
    have HL0 : LkH E aHK aLK aPS HK LK (Bz s pt) (Rmax d ^ q) K (τ0.set lkT (ix k)) :=
      LkH.congr (τ := τ0.set lkT (ix k)) HL (by simp [h0arr]) (by simp [h0arr]) (by simp [h0arr]) (fun y hy => by
        simp only [St.set_reg]
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> rw [if_neg (by decide)] <;>
          exact hr _ (by simp [sumFr]) (by decide))
    obtain ⟨τ2, c2, hd2, hc2, hX2, hf2, ha2, hp2⟩ :=
      lookupC_den aHK aLK aPS HK LK (Bz s pt) (Rmax d ^ q) K (ix k) (τ0.set lkT (ix k)) HL0.hA HL0.hw HL0.hB
        HL0.hRw HL0.hHw HL0.hLw HL0.hL HL0.hAH HL0.hAL HL0.hMw HL0.hHa HL0.hLa HL0.hPS HL0.xN HL0.xB HL0.xR HL0.xL
        HL0.xK HL0.hKw HL0.hLK HL0.hHK (by simp) hixk
    replace hX2 : τ2.reg lkX = AK[ix k] := hX2
    refine runs_seq ⟨τ2, c2, hd2, ?_⟩
    have hxk : AK[ix k] < 2 ^ E.w := hxw _ (List.getElem_mem _)
    refine runs_asg_seq' E (AK[ix k]) (by okt [hX2]; exact hxk) (by simp [hX2]) fun τ3 h3X h3f h3a h3p => ?_
    have h3fr : ∀ y, sumFr y → y ≠ sT → τ3.reg y = σ.reg y := by
      intro y hy hyT
      have hy' := hy
      simp only [sumFr] at hy'
      have hy1 : y ≠ vaX := by omega
      have hy2 : y ∉ lkW := by simp only [lkW, List.mem_cons, List.not_mem_nil, or_false]; omega
      have hy3 : y ≠ lkT := by omega
      rw [h3f y hy1, hf2 y hy2]
      simp only [St.set_reg, if_neg hy3]
      exact hr y hy hyT
    have h3arr : τ3.arr = σ.arr := by rw [h3a, ha2]; simp [h0arr]
    have H3 : ValH E e F L b φ ω ρ pt V.aPhi V.aB V.aOm V.aF V.aG V.aD V.aA V.aE V.aPD V.aPA V.aPE V.aRZ V.aCP V.aCB
        V.aRe V.aIm τ3 :=
      H.congr h3arr (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        exact h3fr y (by simp only [sumFr]; omega) (by omega))
    obtain ⟨τ4, c4, hd4, hc4, hZ1, hZ2, hf4, ha4, hp4⟩ :=
      valC_den e F L b φ ω ρ pt V.aPhi V.aB V.aOm V.aF V.aG V.aD V.aA V.aE V.aPD V.aPA V.aPE V.aRZ V.aCP V.aCB
        V.aRe V.aIm τ3 H3 cv (AK[ix k]) (by rw [h3fr _ (by simp [sumFr]) (by decide), hC]) h3X hxk hcF
        (hmu _ (List.getElem_mem _))
    refine runs_seq ⟨τ4, c4, hd4, ?_⟩
    have h4fr : ∀ y, sumFr y → y ≠ sT → τ4.reg y = σ.reg y := by
      intro y hy hyT
      have hy' := hy
      simp only [sumFr] at hy'
      rw [hf4 y (by omega)]; exact h3fr y hy hyT
    have hS14 : τ4.reg sS1 = zenc E.w (vSum e F L b φ ω ρ pt AK cv ix k).1 := by
      rw [hf4 _ (by omega), h3f _ (by decide), hf2 _ (by decide)]; simpa [hτ0] using hS1
    have hS24 : τ4.reg sS2 = zenc E.w (vSum e F L b φ ω ρ pt AK cv ix k).2 := by
      rw [hf4 _ (by omega), h3f _ (by decide), hf2 _ (by decide)]; simpa [hτ0] using hS2
    have hstep : vSum e F L b φ ω ρ pt AK cv ix (k + 1) =
        vSum e F L b φ ω ρ pt AK cv ix k + OM.vX e F L b φ ω ρ pt cv AK[ix k] := by
      unfold vSum; rw [Finset.sum_range_succ, List.getD_eq_getElem _ _ hixk]
    refine runs_seq (runs_addZ _ _ hS14 hZ1 ?_)
    refine runs_addZ _ _ (by simpa using hS24) (by simpa using hZ2) ?_
    refine ⟨?_, by simp [hstep], by simp [hstep], by simp [ha4, h3arr], by simp [hp4, h3p, hp2, hτ0, hpos], ?_⟩
    · simp only [cvB, ecost_r] at hc4 ⊢; omega
    · intro y hy
      have hy' := hy
      simp only [sumFr] at hy'
      have hyT : y ≠ sT := by omega
      have h1 : y ≠ sS1 := by omega
      have h2 : y ≠ sS2 := by omega
      simp only [St.set_reg, if_neg h1, if_neg h2]
      exact h4fr y hy hyT
  · intro τ c' hc' ⟨hS1, hS2, harr, hpos, hfr⟩
    rw [hct2] at hc' hS1 hS2
    refine ⟨?_, by simpa using hS1, by simpa using hS2, by simpa using harr, by simpa using hpos, fun y hy => ?_⟩
    · simp only [ecost_k, cc_zero]
      have : cnt * (86 * K + cvB q d n L + 115 + 3) ≤ cnt * (86 * K + cvB q d n L + 120) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · have hy' := hy
      simp only [sumFr] at hy'
      have h1 : y ≠ sT := by omega
      simp only [St.set_reg, if_neg h1]; exact hfr y hy

end

end SS.Fast.Impl.HL
