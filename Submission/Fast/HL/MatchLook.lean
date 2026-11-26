import Submission.Fast.HL.MatchGrp

/-!
# The `t`-th match key

`lookupC aHK aLK aPS`: a lower-bound search for `t + 1` in the group prefix sums `aPS` gives the block `i`
(`allK_lookup`), then a lower-bound search in the low keys gives the offset; `lkX := (allK B Rq HK LK)[t]`.
-/

namespace SS.Fast.Impl.HL

open SS.Fast.Det

scoped notation "lkT" => (1110 : ℕ)
scoped notation "lkI" => (1111 : ℕ)
scoped notation "lkH" => (1112 : ℕ)
scoped notation "lkS" => (1113 : ℕ)
scoped notation "lkX" => (1114 : ℕ)

def lookupC (aHK aLK aPS : ℕ) : Cm :=
  .seq (.asg bN (.bin .add (.r mgN) (.k 1)))
  (.seq (.asg bS (.r mgK))
  (.seq (.asg bV (.bin .add (.r lkT) (.k 1)))
  (.seq (bsC aPS)
  (.seq (.asg lkI (.bin .sub (.r bLo) (.k 1)))
  (.seq (.asg lkH (.ld aHK (.r lkI)))
  (.seq (.asg lkS (.ld aPS (.r lkI)))
  (.seq (.asg bN (.r mgL))
  (.seq (.asg bV (.bin .mul (.bin .rem (.r lkH) (.r mgR)) (.r mgB)))
  (.seq (bsC aLK)
    (.asg lkX (.bin .add (.bin .mul (.r lkH) (.r mgB))
      (.bin .rem (.ld aLK (.bin .add (.r bLo) (.bin .sub (.r lkT) (.r lkS)))) (.r mgB)))))))))))))

/-- The registers `lookupC` may write. -/
def lkW : List ℕ := [bN, bS, bV, bLo, bHi, bMid, bR, lkI, lkH, lkS, lkX]

section
variable {E : Env}

theorem lookupC_den (aHK aLK aPS : ℕ) (HK LK : List ℕ) (B Rq K t : ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hB : 0 < B) (hRw : Rq < 2 ^ E.w)
    (hHw : ∀ x ∈ HK, x * B + B < 2 ^ E.w) (hLw : ∀ x ∈ LK, x < 2 ^ E.w) (hL : SSorted LK)
    (hAH : E.A * (2 * HK.length + 4) ≤ 2 ^ (E.w - 1)) (hAL : E.A * (2 * LK.length + 2) ≤ 2 ^ (E.w - 1))
    (hMw : (allK B Rq HK LK).length < 2 ^ E.w)
    (hHa : ArrL aHK HK σ) (hLa : ArrL aLK LK σ)
    (hPS : ∀ j, j ≤ HK.length → σ.arr aPS j = preLen (grps B Rq HK LK) j)
    (xN : σ.reg mgN = HK.length) (xB : σ.reg mgB = B) (xR : σ.reg mgR = Rq) (xL : σ.reg mgL = LK.length)
    (xK : σ.reg mgK = K) (hKw : K < 2 ^ E.w) (hLK : LK.length < 2 ^ K) (hHK : HK.length + 1 < 2 ^ K)
    (xT : σ.reg lkT = t) (ht : t < (allK B Rq HK LK).length) :
    ∃ τ c, den E (lookupC aHK aLK aPS) σ = (.ok τ, c) ∧ c ≤ 86 * K + 80 ∧
      τ.reg lkX = (allK B Rq HK LK)[t] ∧
      (∀ y, y ∉ lkW → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hA1 : 2 * HK.length + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAH
  have hA2 : 2 * LK.length + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAL
  have hs : LK.Pairwise (· ≤ ·) := List.Pairwise.imp (fun h => le_of_lt h) hL
  set G := grps B Rq HK LK with hG
  set S := preLen G with hS
  set l := (List.range (HK.length + 1)).map S with hl
  have hlen : l.length = HK.length + 1 := by simp [hl]
  have hla : ArrL aPS l σ := fun i hi => by
    rw [hlen] at hi; simp only [hl, List.getElem_map, List.getElem_range]; exact hPS i (by omega)
  have hls : l.Pairwise (· ≤ ·) := by
    rw [hl, List.pairwise_map]
    exact (List.pairwise_lt_range (n := HK.length + 1)).imp fun h => preLen_mono _ (le_of_lt h)
  have hmono : Monotone S := fun a b h => preLen_mono _ h
  have hS0 : S 0 = 0 := preLen_zero _
  suffices hR : Runs E (lookupC aHK aLK aPS) σ fun τ c => c ≤ 86 * K + 80 ∧
      τ.reg lkX = (allK B Rq HK LK)[t] ∧
      (∀ y, y ∉ lkW → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos by
    obtain ⟨τ, c, hd, hq⟩ := hR; exact ⟨τ, c, hd, hq⟩
  unfold lookupC
  refine runs_asg_seq (by okt [xN]; omega) ?_
  refine runs_asg_seq (by okt [xK]; omega) ?_
  refine runs_asg_seq (by okt [xT]; omega) ?_
  refine runs_seq (Runs.mono (bs_run aPS l (t + 1) K _ hA hw (by rw [hlen]; nlinarith)
    (ArrL.of_arr hla (by simp)) hls (by simp [xN, hlen]) (by simp [xT]) (by omega) (by simp [xK]) hKw
    (by rw [hlen]; exact hHK)) ?_)
  intro τ1 c1 ⟨hc1, hlo1, hfr1, ha1, hp1⟩
  -- the block index
  set cnt := (l.filter (· < t + 1)).length with hcnt
  have hcnt1 : 1 ≤ cnt := by
    have := ((OM.cnt_mono S hmono (t + 1) (HK.length + 1)).2 0 (by omega)).1 (by rw [hS0]; omega)
    exact this
  obtain ⟨hiL, hSi, hSt, h', hget⟩ := OM.allK_lookup HK LK hL t ht (cnt - 1) (by have : cnt = (((List.range (HK.length + 1)).map (preLen (grps B Rq HK LK))).filter (· < t + 1)).length := rfl; omega)
  have e1 : ∀ y, y ≠ bLo → y ≠ bHi → y ≠ bMid → y ≠ bR → y ≠ bN → y ≠ bS → y ≠ bV → τ1.reg y = σ.reg y := by
    intro y a1 a2 a3 a4 a5 a6 a7
    rw [hfr1 y a1 a2 a3 a4]; simp only [St.set_reg]; rw [if_neg a7, if_neg a6, if_neg a5]
  have hcntle : cnt ≤ HK.length + 1 := by
    have : cnt ≤ l.length := List.length_filter_le _ _
    omega
  have hHi : HK[cnt - 1] * B + B < 2 ^ E.w := hHw _ (List.getElem_mem _)
  have hv1 : HK[cnt - 1] % Rq * B ≤ HK[cnt - 1] * B := Nat.mul_le_mul_right _ (Nat.mod_le _ _)
  have hSi' : S (cnt - 1) ≤ t := hSi
  have hHi' : HK[cnt - 1] < 2 ^ E.w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right _ hB) (Nat.le_add_right _ _)) hHi
  have hSa : S (cnt - 1) ≤ (allK B Rq HK LK).length := by omega
  have t1H : τ1.arr aHK (cnt - 1) = HK[cnt - 1] := by rw [ha1]; simp only [St.set_arr]; exact hHa _ hiL
  have t1S : τ1.arr aPS (cnt - 1) = S (cnt - 1) := by rw [ha1]; simp only [St.set_arr]; exact hPS _ (by omega)
  have hiA : E.A * (cnt - 1 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAH
  refine runs_asg_seq (by okt [hlo1]; omega) ?_
  refine runs_asg_seq (by okt [hlo1, t1H]; exact ⟨by omega, hiA, hHi'⟩) ?_
  refine runs_asg_seq (by okt [hlo1, t1S]; (try constructorm* _ ∧ _) <;> omega) ?_
  have t1L : τ1.reg mgL = LK.length := by
    rw [e1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), xL]
  have t1R : τ1.reg mgR = Rq := by
    rw [e1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), xR]
  have t1B : τ1.reg mgB = B := by
    rw [e1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), xB]
  have t1T : τ1.reg lkT = t := by
    rw [e1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), xT]
  have t1K : τ1.reg bS = K := by
    rw [hfr1 _ (by decide) (by decide) (by decide) (by decide)]; simp [xK]
  refine runs_asg_seq (by okt [t1L]; omega) ?_
  refine runs_asg_seq (by okt [hlo1, t1H, t1R, t1B]; exact ⟨⟨hHi', hRw⟩, by omega, by omega⟩) ?_
  refine runs_seq (Runs.mono (bs_run aLK LK (HK[cnt - 1] % Rq * B) K _ hA hw hAL
    (ArrL.of_arr hLa (by simp [ha1])) hs (by simp [t1L]) (by simp [t1H, t1R, t1B, hlo1]) (by omega)
    (by simp [t1K]) hKw hLK) ?_)
  intro τ2 c2 ⟨hc2, hlo2, hfr2, ha2, hp2⟩
  have e2 : ∀ y, y ≠ bLo → y ≠ bHi → y ≠ bMid → y ≠ bR → y ≠ bN → y ≠ bS → y ≠ bV → y ≠ lkI → y ≠ lkH →
      y ≠ lkS → τ2.reg y = σ.reg y := by
    intro y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    rw [hfr2 y a1 a2 a3 a4]; simp only [St.set_reg]
    rw [if_neg a7, if_neg a5, if_neg a10, if_neg a9, if_neg a8, e1 y a1 a2 a3 a4 a5 a6 a7]
  have t2H : τ2.reg lkH = HK[cnt - 1] := by
    rw [hfr2 _ (by decide) (by decide) (by decide) (by decide)]; simp [t1H, hlo1]
  have t2S : τ2.reg lkS = S (cnt - 1) := by
    rw [hfr2 _ (by decide) (by decide) (by decide) (by decide)]; simp [t1S, hlo1]
  have t2B : τ2.reg mgB = B := by
    rw [e2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), xB]
  have t2T : τ2.reg lkT = t := by
    rw [e2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), xT]
  set lo := (LK.filter (· < HK[cnt - 1] % Rq * B)).length with hlo
  have h'' : lo + (t - S (cnt - 1)) < LK.length := h'
  have t2L : τ2.arr aLK (lo + (t - S (cnt - 1))) = LK[lo + (t - S (cnt - 1))] := by
    rw [ha2]; simp only [St.set_arr]; rw [ha1]; exact hLa _ h'
  have hLi : LK[lo + (t - S (cnt - 1))] < 2 ^ E.w := hLw _ (List.getElem_mem _)
  have hmB : LK[lo + (t - S (cnt - 1))] % B < B := Nat.mod_lt _ hB
  have hiA2 : E.A * (lo + (t - S (cnt - 1)) + 1) ≤ 2 ^ (E.w - 1) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) hAL
  have hlole : lo ≤ LK.length := filter_lt_le_len LK _
  have hHB : HK[cnt - 1] * B + B < 2 ^ E.w := hHi
  refine runs_asg (by
    okt [t2H, t2S, t2B, t2T, hlo2, t2L]
    refine ⟨⟨hHi', ?_, ?_⟩, ⟨⟨⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩, hiA2, hLi⟩, ?_⟩, ?_⟩ <;> omega) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [ecost, cc_one]; omega
  · simp only [St.set_reg, if_true, evn_add, evn_mul, evn_rem, evn_ld, evn_sub, evn_r, t2H, t2S, t2B, t2T,
      hlo2, t2L]
    rw [hget]
  · intro y hy
    simp only [lkW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hy
    simp only [St.set_reg]; rw [if_neg b11]; exact e2 y b4 b5 b6 b7 b1 b2 b3 b8 b9 b10
  · simp [ha2, ha1]
  · simp [hp2, hp1]

end

end SS.Fast.Impl.HL
