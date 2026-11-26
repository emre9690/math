import Submission.Fast.HL.ChkStA

/-!
# Pattern step, stage B: the output sum of a pattern (`sumP`)
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

section
variable (E : Env) (ρw : ℕ → BitVec E.w)

/-- The drawn indices of a block are below the sample count. -/
theorem blk_lt (m MM K N r : ℕ) (hm : m ≤ MM) (l : List (Fin MM))
    (h : (dfold ρw (fun _ => idxSamp (w := E.w) m MM K) N (some [], r)).1 = some l) : ∀ x ∈ l, x.val < m := by
  induction N generalizing l with
  | zero => simp [dfold] at h; subst h; simp
  | succ N ih =>
    rw [dfold_succ] at h
    rcases hd : dfold ρw (fun _ => idxSamp (w := E.w) m MM K) N (some [], r) with ⟨_ | l', r'⟩
    · rw [hd] at h; simp [dstep] at h
    · rw [hd] at h
      simp only [dstep, Option.map_eq_some_iff] at h
      obtain ⟨x, hx1, hx⟩ := h
      have h1 := ih l' (by rw [hd])
      subst hx
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact h1 y hy
      · rw [List.mem_singleton] at hy; subst hy
        have h2 := (runP_idxSamp E ρw m MM K r' hm).2
        rw [hx1] at h2
        exact runP_unifCapped_lt E ρw m (bitsFor m) K r' y.val (by rw [← h2]; rfl)

end

variable {E : Env} {P : ℕ} [NeZero P]

theorem ValH.congrA {q d s n : ℕ} {e : Fin n ≃ Co q d s} {F L : ℕ} {b φ : Co q d s → ZMod P}
    {ω : LI q d → Option (ZMod P)} {ρ : ZMod P} {pt : Pat q d}
    {aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm : ℕ} {σ τ : St}
    (H : ValH E e F L b φ ω ρ pt aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm σ)
    (ha : ∀ a, a ∈ [aPhi, aB, aOm, aF, aG, aD, aA, aE, aPD, aPA, aPE, aRZ, aCP, aCB, aRe, aIm] →
      τ.arr a = σ.arr a)
    (hr : ∀ y, y ∈ [rQ, rD, rOff, rAQ, rBQ, rPat, 514, fF, fQ, fH, fL, rBz, vaRB, vaN, vaRo] →
      τ.reg y = σ.reg y) :
    ValH E e F L b φ ω ρ pt aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm τ where
  pass := H.pass.congrA (ha _ (by simp))
    (by intro y hy; exact hr y (by rcases hy with h | h | h | h | h | h | h <;> simp [h]))
  fix := H.fix.of (hr _ (by simp)) (hr _ (by simp)) (hr _ (by simp)) (hr _ (by simp))
  tab := fun m hm => by rw [ha aRe (by simp), ha aIm (by simp)]; exact H.tab m hm
  rBz' := by rw [hr _ (by simp)]; exact H.rBz'
  rRB := by rw [hr _ (by simp)]; exact H.rRB
  hRBw := H.hRBw
  rN := by rw [hr _ (by simp)]; exact H.rN
  rRo := by rw [hr _ (by simp)]; exact H.rRo
  phi := fun j i => by rw [ha aPhi (by simp)]; exact H.phi j i
  ba := fun j i => by rw [ha aB (by simp)]; exact H.ba j i
  tF := fun i hi => by rw [ha aF (by simp)]; exact H.tF i hi
  tG := fun i hi => by rw [ha aG (by simp)]; exact H.tG i hi
  tD := fun i hi => by rw [ha aD (by simp)]; exact H.tD i hi
  tA := fun i hi => by rw [ha aA (by simp)]; exact H.tA i hi
  tE := fun i hi => by rw [ha aE (by simp)]; exact H.tE i hi
  «pD» := fun j => by rw [ha aPD (by simp)]; exact H.pD j
  «pA» := fun j => by rw [ha aPA (by simp)]; exact H.pA j
  «pE» := fun j => by rw [ha aPE (by simp)]; exact H.pE j
  rz := fun j => by rw [ha aRZ (by simp)]; exact H.rz j
  «cP» := fun i hi => by rw [ha aCP (by simp)]; exact H.cP i hi
  cB := fun i hi => by rw [ha aCB (by simp)]; exact H.cB i hi
  hA0 := H.hA0
  hAL := H.hAL
  hAN := H.hAN
  hPw := H.hPw
  hMw := H.hMw
  hD := H.hD

end SS.Fast.Impl.HL

namespace SS.Fast.Impl.HL

variable {E : Env} {P : ℕ} [NeZero P]

section
variable {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P))
  (ρ : ZMod P) (pt : Pat q d)

open Classical in
/-- **The output of one pattern**, added to the accumulator. -/
theorem sumP_run (A : GA) (HK LK : List ℕ) (N MM Kb : ℕ) (x0 : Fin MM) (σ : St) (Ac : ℤ × ℤ)
    (H : ValH E e F L b φ ω ρ pt A.aPhi A.aB A.aOm A.aF A.aG A.aD A.aA A.aE A.aPD A.aPA A.aPE A.aRZ A.aPhi A.aB
      A.aRe A.aIm σ)
    (HL : LkH E A.aHK A.aLK A.aPS HK LK (Bz s pt) (Rmax d ^ q) Kb σ)
    (hK : KeysOK b φ ω pt HK LK) (hV : Checksum.Valid pt) (hT : TabOK pt)
    (hMd : σ.reg sMd = if Samp s pt ∧ 0 < Mc b φ ω pt then 1 else 0)
    (hMc : σ.reg cMc = Mc b φ ω pt) (hN : σ.reg cN = N) (hN0 : 0 < N)
    (l : List (Fin MM)) (hl : l.length = N) (hU : ∀ t (h : t < l.length), σ.arr A.aU t = (l[t]).val)
    (hlt : ∀ x ∈ l, x.val < max (Mc b φ ω pt) 1)
    (hA1 : σ.reg cA1 = zenc E.w Ac.1) (hA2 : σ.reg cA2 = zenc E.w Ac.2)
    (hMw : Mc b φ ω pt < 2 ^ E.w) (hNw : N < 2 ^ (E.w - 2)) (hNA : E.A * (N + 1) ≤ 2 ^ (E.w - 1))
    (hMMw : MM < 2 ^ E.w) (hxw : ∀ x ∈ allK (Bz s pt) (Rmax d ^ q) HK LK, x < 2 ^ E.w)
    (hBd : N * (Mc b φ ω pt * 2 ^ (F + 1)) < 2 ^ (E.w - 2)) :
    Runs E (sumP A) σ fun τ c => c ≤ (N + (if Samp s pt then 0 else Mc b φ ω pt)) * (86 * Kb + cvB q d n L + 120) + 100 ∧
      τ.reg cA1 = zenc E.w (Ac + outPt e F L N MM b φ ω ρ pt (fun t => l.getD t.val x0)).1 ∧
      τ.reg cA2 = zenc E.w (Ac + outPt e F L N MM b φ ω ρ pt (fun t => l.getD t.val x0)).2 ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos ∧
      (∀ y, sumFr y → y ≠ sCt → y ≠ vaC → y ≠ cA1 → y ≠ cA2 → τ.reg y = σ.reg y) := by
  set M := Mc b φ ω pt with hM
  set AK := allK (Bz s pt) (Rmax d ^ q) HK LK with hAK
  have hlen : AK.length = M := length_allK b φ ω pt HK LK hK
  have hFx := H.fix
  have hw2 : 2 ≤ E.w := by have := hFx.hw; omega
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hw22 : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hF1 : 2 ^ (F + 1) < 2 ^ (E.w - 2) := Nat.pow_lt_pow_right (by norm_num) (by have := hFx.hw; omega)
  have hNw' : N < 2 ^ E.w := by omega
  have hmu := valC_mu_pos b φ ω pt HK LK hK
  have hO := OM.outPt_eq e F L b φ ω ρ pt HK LK hK N MM (fun t => l.getD t.val x0)
  have hgv : ∀ t (h : t < N), (l.getD t x0).val = σ.arr A.aU t := fun t h => by
    rw [List.getD_eq_getElem _ _ (by omega), hU t (by omega)]
  have hfr0 : ∀ y, sumFr y → y ∈ [rQ, rD, rOff, rAQ, rBQ, rPat, 514, fF, fQ, fH, fL, rBz, vaRB, vaN, vaRo] →
      True := fun _ _ _ => trivial
  clear hfr0
  have hmemt : ∀ t, t < N → l.getD t x0 ∈ l := fun t ht => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  unfold sumP
  by_cases hmd : Samp s pt ∧ 0 < M
  · rw [if_pos hmd] at hMd
    have hM1 : 1 ≤ M := hmd.2
    have hMw2 : M * 2 ^ (F + 1) < 2 ^ (E.w - 2) :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hN0) hBd
    refine runs_seq ?_
    refine runs_ite (by okt [hMd]; omega) (by okt []; omega) (fun h => by simp [hMd] at h) fun _ => ?_
    refine runs_asg_seq' E N (by okt [hN]; omega) (by simp [hN]) fun σ1 h1 h1f h1a h1p => ?_
    have h1M : σ1.reg cMc = M := by rw [h1f _ (by decide), hMc]
    refine runs_asg' M (by okt [h1M]; omega) (by simp [h1M]) fun σ2 h2 h2f h2a h2p => ?_
    have f2 : ∀ y, y ≠ sCt → y ≠ vaC → σ2.reg y = σ.reg y := fun y a1 a2 => by rw [h2f y a2, h1f y a1]
    have a2 : σ2.arr = σ.arr := by rw [h2a, h1a]
    have H2 : ValH E e F L b φ ω ρ pt A.aPhi A.aB A.aOm A.aF A.aG A.aD A.aA A.aE A.aPD A.aPA A.aPE A.aRZ A.aPhi
        A.aB A.aRe A.aIm σ2 := H.congr a2 (fun y hy => f2 y (by simp at hy; omega) (by simp at hy; omega))
    have HL2 : LkH E A.aHK A.aLK A.aPS HK LK (Bz s pt) (Rmax d ^ q) Kb σ2 :=
      HL.congr (by rw [a2]) (by rw [a2]) (by rw [a2]) (fun y hy => f2 y (by omega) (by omega))
    refine runs_seq ?_
    obtain ⟨τ3, c3, hd3, hc3, hS1, hS2, ha3, hp3, hf3⟩ :=
      sumC_run e F L b φ ω ρ pt A.V A.aU A.aHK A.aLK A.aPS HK LK Kb σ2 H2 HL2 1 N M (le_refl _)
        (by rw [f2 _ (by decide) (by decide), hMd]) (by rw [h2f _ (by decide)]; exact h1) hNw' h2 hMw2 (fun _ => hNA)
        (fun _ t ht => by rw [a2, ← hgv t ht]; exact lt_trans (l.getD t x0).isLt hMMw)
        (fun t ht => by
          simp only [if_true]; rw [a2, ← hgv t ht, hlen]
          have := hlt _ (hmemt t ht); omega)
        hxw hmu
    refine ⟨τ3, c3, hd3, ?_⟩
    have g3 : ∀ y, sumFr y → y ≠ sCt → y ≠ vaC → τ3.reg y = σ.reg y := fun y hy a1 a2 => by
      rw [hf3 y hy, f2 y a1 a2]
    set v := vSum e F L b φ ω ρ pt AK M (fun t => if 1 = 1 then σ2.arr A.aU t else t) N with hv
    have hvb := vSum_bd e F L b φ ω ρ pt hFx.hF hFx.hL H.hD AK M
      (fun t => if 1 = 1 then σ2.arr A.aU t else t) N
    rw [← hv] at hvb
    have hb1 : |v.1| < 2 ^ (E.w - 2) := by
      have : (((N * (M * 2 ^ (F + 1)) : ℕ) : ℤ)) < 2 ^ (E.w - 2) := by exact_mod_cast hBd
      push_cast at this; linarith [hvb.1]
    have hb2 : |v.2| < 2 ^ (E.w - 2) := by
      have : (((N * (M * 2 ^ (F + 1)) : ℕ) : ℤ)) < 2 ^ (E.w - 2) := by exact_mod_cast hBd
      push_cast at this; linarith [hvb.2]
    have h3md : τ3.reg sMd = 1 := by rw [g3 _ (by simp [sumFr]) (by decide) (by decide), hMd]
    have h3N : τ3.reg cN = N := by rw [g3 _ (by simp [sumFr]) (by decide) (by decide), hN]
    have h3H : τ3.reg fH = 2 ^ (E.w - 1) := by
      rw [g3 _ (by simp [sumFr]) (by decide) (by decide)]; exact hFx.rH
    refine runs_seq ?_
    refine runs_ite (by okt [h3md]; omega) (by okt []; omega) (fun h => by simp [h3md] at h) fun _ => ?_
    refine runs_seq ?_
    obtain ⟨c4, hd4, hc4⟩ := sdivC_den E hw2 sS1 sS1 cN fH τ3 v.1 N hS1 h3N hN0 hNw h3H
      (by have := (abs_lt.1 hb1).1; linarith) (abs_lt.1 hb1).2
    refine ⟨_, c4, hd4, ?_⟩
    obtain ⟨c5, hd5, hc5⟩ := sdivC_den E hw2 sS2 sS2 cN fH (τ3.set sS1 (zenc E.w (v.1 / N))) v.2 N
      (by simpa using hS2) (by simpa using h3N) hN0 hNw (by simpa using h3H)
      (by have := (abs_lt.1 hb2).1; linarith) (abs_lt.1 hb2).2
    refine ⟨_, c5, hd5, ?_⟩
    set τ5 := (τ3.set sS1 (zenc E.w (v.1 / N))).set sS2 (zenc E.w (v.2 / N)) with hτ5
    have h5A1 : τ5.reg cA1 = zenc E.w Ac.1 := by
      simp only [hτ5, St.set_reg]; rw [g3 _ (by simp [sumFr]) (by decide) (by decide), hA1]; rfl
    have h5A2 : τ5.reg cA2 = zenc E.w Ac.2 := by
      simp only [hτ5, St.set_reg]; rw [g3 _ (by simp [sumFr]) (by decide) (by decide), hA2]; rfl
    refine runs_seq (runs_addZ _ _ h5A1 (show τ5.reg sS1 = zenc E.w (v.1 / N) by simp [hτ5]) ?_)
    refine runs_addZ _ _ (by simpa using h5A2) (show _ = zenc E.w (v.2 / N) by simp [hτ5]) ?_
    have hval : outPt e F L N MM b φ ω ρ pt (fun t => l.getD t.val x0) = dvZ v N := by
      rw [hO]
      unfold OM.outL
      rw [if_pos ⟨hV, hT, hmd.1, by rw [hlen]; exact hmd.2⟩, hlen, hv]
      unfold vSum
      congr 1
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only
      have hgt := hgv t.val t.isLt
      have hlt' : (l.getD t.val x0).val < M := by have := hlt _ (hmemt t.val t.isLt); omega
      rw [if_pos hlt']
      simp only [if_true]
      rw [a2, hgt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ecost_r, ecost_k, cc_one, ecost_bin]
      have : N * (86 * Kb + cvB q d n L + 120) ≤ (N + (if Samp s pt then 0 else M)) * (86 * Kb + cvB q d n L + 120) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [St.set_reg, if_neg (show ¬ (1210 : ℕ) = 1209 by decide), if_true, hval, dvZ]; rfl
    · simp only [St.set_reg, if_true, hval, dvZ]; rfl
    · simp [hτ5, ha3, a2]
    · simp [hτ5, hp3, h2p, h1p]
    · intro y hy b1 b2 b3 b4
      simp only [hτ5, St.set_reg, if_neg b4, if_neg b3]
      have : y ≠ sS1 := by simp only [sumFr] at hy; omega
      have : y ≠ sS2 := by simp only [sumFr] at hy; omega
      simp only [if_neg ‹y ≠ sS1›, if_neg ‹y ≠ sS2›]
      exact g3 y hy b1 b2
  · rw [if_neg hmd] at hMd
    have hMw2 : 1 * 2 ^ (F + 1) < 2 ^ (E.w - 2) := by simpa using hF1
    refine runs_seq ?_
    refine runs_ite (by okt [hMd]; omega) (by okt []; omega) (fun _ => ?_) (fun h => by simp [hMd] at h)
    refine runs_asg_seq' E M (by okt [hMc]; omega) (by simp [hMc]) fun σ1 h1 h1f h1a h1p => ?_
    refine runs_asg' 1 (by okt []; omega) (by simp) fun σ2 h2 h2f h2a h2p => ?_
    have f2 : ∀ y, y ≠ sCt → y ≠ vaC → σ2.reg y = σ.reg y := fun y a1 a2 => by rw [h2f y a2, h1f y a1]
    have a2 : σ2.arr = σ.arr := by rw [h2a, h1a]
    have H2 : ValH E e F L b φ ω ρ pt A.aPhi A.aB A.aOm A.aF A.aG A.aD A.aA A.aE A.aPD A.aPA A.aPE A.aRZ A.aPhi
        A.aB A.aRe A.aIm σ2 := H.congr a2 (fun y hy => f2 y (by simp at hy; omega) (by simp at hy; omega))
    have HL2 : LkH E A.aHK A.aLK A.aPS HK LK (Bz s pt) (Rmax d ^ q) Kb σ2 :=
      HL.congr (by rw [a2]) (by rw [a2]) (by rw [a2]) (fun y hy => f2 y (by omega) (by omega))
    refine runs_seq ?_
    obtain ⟨τ3, c3, hd3, hc3, hS1, hS2, ha3, hp3, hf3⟩ :=
      sumC_run e F L b φ ω ρ pt A.V A.aU A.aHK A.aLK A.aPS HK LK Kb σ2 H2 HL2 0 M 1 (by omega)
        (by rw [f2 _ (by decide) (by decide), hMd]) (by rw [h2f _ (by decide)]; exact h1) hMw h2 hMw2
        (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
        (fun t ht => by simp only [if_neg (show ¬ (0 : ℕ) = 1 by decide)]; rw [hlen]; exact ht)
        hxw hmu
    refine ⟨τ3, c3, hd3, ?_⟩
    have g3 : ∀ y, sumFr y → y ≠ sCt → y ≠ vaC → τ3.reg y = σ.reg y := fun y hy a1 a2 => by
      rw [hf3 y hy, f2 y a1 a2]
    set v := vSum e F L b φ ω ρ pt AK 1 (fun t => if 0 = 1 then σ2.arr A.aU t else t) M with hv
    have h3md : τ3.reg sMd = 0 := by rw [g3 _ (by simp [sumFr]) (by decide) (by decide), hMd]
    have h3A1 : τ3.reg cA1 = zenc E.w Ac.1 := by rw [g3 _ (by simp [sumFr]) (by decide) (by decide), hA1]
    have h3A2 : τ3.reg cA2 = zenc E.w Ac.2 := by rw [g3 _ (by simp [sumFr]) (by decide) (by decide), hA2]
    refine runs_seq ?_
    refine runs_ite (by okt [h3md]; omega) (by okt []; omega) (fun _ => runs_skip ?_) (fun h => by simp [h3md] at h)
    refine runs_seq (runs_addZ _ _ h3A1 hS1 ?_)
    refine runs_addZ _ _ (by simpa using h3A2) (by simpa using hS2) ?_
    have hval : outPt e F L N MM b φ ω ρ pt (fun t => l.getD t.val x0) = v := by
      rw [hO]
      unfold OM.outL
      rw [if_neg (by rw [hlen]; exact fun h => hmd ⟨h.2.2.1, h.2.2.2⟩), if_pos ⟨hV, hT⟩, sum_map_range, hlen, hv]
      unfold vSum
      simp only [if_neg (show ¬ (0 : ℕ) = 1 by decide)]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ecost_r, ecost_k, cc_one, cc_zero, ecost_bin]
      have : M * (86 * Kb + cvB q d n L + 120) ≤ (N + (if Samp s pt then 0 else M)) * (86 * Kb + cvB q d n L + 120) :=
        Nat.mul_le_mul_right _ (by by_cases hs : Samp s pt
                                   · rw [if_pos hs]; have : ¬ 0 < M := fun h => hmd ⟨hs, h⟩
                                     omega
                                   · rw [if_neg hs]; omega)
      omega
    · simp only [St.set_reg, if_neg (show ¬ (1209 : ℕ) = 1210 by decide), if_true, hval]; rfl
    · simp only [St.set_reg, if_true, hval]; rfl
    · simp [ha3, a2]
    · simp [hp3, h2p, h1p]
    · intro y hy b1 b2 b3 b4
      simp only [St.set_reg, if_neg b4, if_neg b3]
      exact g3 y hy b1 b2
end

end SS.Fast.Impl.HL
