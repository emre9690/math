import Submission.Fast.HL.AlFastPrF

/-!
# Fast alias output routine `outFA`

`outFA`: setup, the right residue, the left side (`0 ≤ nmC < b/2` against `M ∪ (b/2 ≤ nmC < b)`), the right side
(`b ≤ nmC < b + (n-b)/2` against `M ∪ (b + (n-b)/2 ≤ nmC < n)`), each a meet-in-the-middle join on residues, then
the sorted-key pairing `prF` when both sides fit. `outF_den`: what it computes, in terms of masks.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "zfR" => (1650 : ℕ)

/-- Left side parameters: prime, residue `j`, level `k`, split `0 ≤ · < b/2 ≤ · < b`. -/
def oPL : Cm :=
  .seq (asR yP atp) (.seq (asR yRho atj) (.seq (asR yLev atk) (.seq (.asg fA1 (.k 0))
  (.seq (.asg fB2 (.ld zaBal (.r atk))) (.asg fB1 (.bin .div (.r fB2) (.k 2)))))))

/-- Right side parameters: residue, level `h - k`, split `b ≤ · < b + (n-b)/2 ≤ · < n`. -/
def oPR : Cm :=
  .seq (asR yRho zfR) (.seq (.asg yLev (.bin .sub (.r zqH) (.r atk))) (.seq (asR fA1 fB2)
  (.seq (asR fB2 afN) (.asg fB1 (.bin .add (.r fA1) (.bin .div (.bin .sub (.r fB2) (.r fA1)) (.k 2)))))))

def finF : Cm :=
  .ite (.r zqCap) (.r zqCL) .skip (.ite (.r zqCap) (.r zqCR) .skip
    (.seq (asR lpNL zqCL) (.seq (asR lpNR zqCR) prF)))

/-- The fast output routine. -/
def outFA : Cm :=
  .seq oSetC (.seq (.asg zfR rhoE) (.seq oPL (.seq (sideC yaLX yaLB yaLC) (.seq (asR zqCL yCnt)
  (.seq oPR (.seq (sideC yaRX yaRB yaRC) (.seq (asR zqCR yCnt) finF)))))))

/-- Boolean test for "no random words". -/
def nrB : Cm → Bool
  | .rnd _ => false
  | .seq s t => nrB s && nrB t
  | .ite _ _ s t => nrB s && nrB t
  | .rep _ _ s => nrB s
  | _ => true

theorem nrB_noRnd : ∀ s : Cm, nrB s = true → noRnd s
  | .asg _ _, _ => by simp [noRnd]
  | .sto _ _ _, _ => by simp [noRnd]
  | .rnd _, h => by simp [nrB] at h
  | .seq s t, h => by
    simp only [nrB, Bool.and_eq_true] at h; exact ⟨nrB_noRnd s h.1, nrB_noRnd t h.2⟩
  | .ite _ _ s t, h => by
    simp only [nrB, Bool.and_eq_true] at h; exact ⟨nrB_noRnd s h.1, nrB_noRnd t h.2⟩
  | .rep _ _ s, h => by simp only [nrB] at h; exact nrB_noRnd s h
  | .halt _, _ => by simp [noRnd]
  | .skip, _ => by simp [noRnd]

theorem outFA_noRnd : noRnd outFA := nrB_noRnd _ (by decide)

section
variable {E : Env}

theorem oPL_den (σ : St) (p j k b : ℕ) (hw : 2 ≤ E.w) (hP : σ.reg atp = p) (hpw : p < 2 ^ E.w)
    (hj : σ.reg atj = j) (hjw : j < 2 ^ E.w) (hk : σ.reg atk = k) (hkw : k < 2 ^ E.w)
    (hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1)) (hb : σ.arr zaBal k = b) (hbw : b < 2 ^ E.w) :
    ∃ τ c, den E oPL σ = (.ok τ, c) ∧ c ≤ 40 ∧ τ.reg yP = p ∧ τ.reg yRho = j ∧ τ.reg yLev = k ∧
      τ.reg fA1 = 0 ∧ τ.reg fB2 = b ∧ τ.reg fB1 = b / 2 ∧
      (∀ y, y ∉ [yP, yRho, yLev, fA1, fB2, fB1] → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr := by
  have h2 : 2 < 2 ^ E.w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hw; omega
  have d1 := al_movr (E := E) σ yP atp (by rw [hP]; exact hpw)
  set τ1 := σ.set yP (σ.reg atp)
  have d2 := al_movr (E := E) τ1 yRho atj (by simp [τ1, hj, hjw])
  set τ2 := τ1.set yRho (τ1.reg atj)
  have d3 := al_movr (E := E) τ2 yLev atk (by simp [τ2, τ1, hk, hkw])
  set τ3 := τ2.set yLev (τ2.reg atk)
  have d4 := al_set0 (E := E) τ3 fA1
  set τ4 := τ3.set fA1 0
  have ek : ev E τ4 (.r atk) = k := ev_r' (by simp [τ4, τ3, τ2, τ1, hk]) hkw
  have hv5 : ev E τ4 (.ld zaBal (.r atk)) = b := by rw [ev_ld ek]; simp [τ4, τ3, τ2, τ1, hb]
  have d5 := den_asg_eq (E := E) (x := fB2) (σ := τ4) (by simp [sf, ek, hAk]) hv5 hbw
  set τ5 := τ4.set fB2 b
  have hv6 : ev E τ5 (.bin .div (.r fB2) (.k 2)) = b / 2 := ev_div (ev_r' (by simp [τ5]) hbw) (ev_k h2)
  have d6 := den_asg_eq (E := E) (x := fB1) (σ := τ5) rfl hv6 (lt_of_le_of_lt (Nat.div_le_self _ _) hbw)
  refine ⟨τ5.set fB1 (b / 2), _, by
    rw [oPL, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4, den_seq_ok d5, d6], ?_,
    by simp [τ5, τ4, τ3, τ2, τ1, hP], by simp [τ5, τ4, τ3, τ2, τ1, hj], by simp [τ5, τ4, τ3, τ2, τ1, hk],
    by simp [τ5, τ4], by simp [τ5], by simp, ?_, by simp [τ5, τ4, τ3, τ2, τ1]⟩
  · simp only [ecost, cc]; norm_num
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [τ5, τ4, τ3, τ2, τ1, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2]

theorem oPR_den (σ : St) (ρ k h b n : ℕ) (hw : 2 ≤ E.w) (hR : σ.reg zfR = ρ) (hρw : ρ < 2 ^ E.w)
    (hH : σ.reg zqH = h) (hhw : h < 2 ^ E.w) (hk : σ.reg atk = k) (hkh : k ≤ h)
    (hb : σ.reg fB2 = b) (hN : σ.reg afN = n) (hbn : b ≤ n) (hnw : n < 2 ^ E.w) :
    ∃ τ c, den E oPR σ = (.ok τ, c) ∧ c ≤ 40 ∧ τ.reg yRho = ρ ∧ τ.reg yLev = h - k ∧
      τ.reg fA1 = b ∧ τ.reg fB2 = n ∧ τ.reg fB1 = b + (n - b) / 2 ∧
      (∀ y, y ∉ [yRho, yLev, fA1, fB2, fB1] → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr := by
  have h2 : 2 < 2 ^ E.w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hw; omega
  have d1 := al_movr (E := E) σ yRho zfR (by rw [hR]; exact hρw)
  set τ1 := σ.set yRho (σ.reg zfR)
  have hv2 : ev E τ1 (.bin .sub (.r zqH) (.r atk)) = h - k :=
    ev_sub (ev_r' (by simp [τ1, hH]) hhw) (ev_r' (by simp [τ1, hk]) (by omega)) hkh hhw
  have d2 := den_asg_eq (E := E) (x := yLev) (σ := τ1) rfl hv2 (by omega)
  set τ2 := τ1.set yLev (h - k)
  have d3 := al_movr (E := E) τ2 fA1 fB2 (by simp [τ2, τ1, hb]; omega)
  set τ3 := τ2.set fA1 (τ2.reg fB2)
  have d4 := al_movr (E := E) τ3 fB2 afN (by simp [τ3, τ2, τ1, hN, hnw])
  set τ4 := τ3.set fB2 (τ3.reg afN)
  have e1 : τ4.reg fA1 = b := by simp [τ4, τ3, τ2, τ1, hb]
  have e2 : τ4.reg fB2 = n := by simp [τ4, τ3, τ2, τ1, hN]
  have hv5 : ev E τ4 (.bin .add (.r fA1) (.bin .div (.bin .sub (.r fB2) (.r fA1)) (.k 2))) = b + (n - b) / 2 :=
    ev_add (ev_r' e1 (by omega)) (ev_div (ev_sub (ev_r' e2 hnw) (ev_r' e1 (by omega)) hbn hnw) (ev_k h2)) (by omega)
  have d5 := den_asg_eq (E := E) (x := fB1) (σ := τ4) rfl hv5 (by omega)
  refine ⟨τ4.set fB1 (b + (n - b) / 2), _, by
    rw [oPR, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4, d5], ?_,
    by simp [τ4, τ3, τ2, τ1, hR], by simp [τ4, τ3, τ2], by simp [e1], by simp [e2], by simp, ?_,
    by simp [τ4, τ3, τ2, τ1]⟩
  · simp only [ecost, cc]; norm_num
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [τ4, τ3, τ2, τ1, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2]

/-- One side, in terms of masks: the list of joined masks, its weights, and the saturating count. -/
theorem sideF {n : ℕ} (c : Fin n → ℤ) (P : ℤ) (F M : Finset (Fin n)) (aOX aOB aOC a1 b1 b2 lev ρ p W cap Z : ℕ)
    (σ : St) (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w) (hnw : n < E.w)
    (hN : σ.reg afN = n) (hM : σ.reg apM = finsetToMask M) (hMw : finsetToMask M < 2 ^ E.w)
    (h1 : σ.reg fA1 = a1) (h2 : σ.reg fB1 = b1) (h3 : σ.reg fB2 = b2) (hab : a1 ≤ b1) (hbb : b1 ≤ b2)
    (hbw : b2 < 2 ^ E.w)
    (hF : σ.reg awF = finsetToMask F) (hFw : finsetToMask F < 2 ^ E.w) (hMa : σ.reg awM = finsetToMask M)
    (hNa : σ.reg awN = n) (hAN : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hBa : ∀ j < n, σ.arr zaWb j = zenc E.w (extF (bred c P) j)) (hCa : ∀ j < n, σ.arr zaWc j = zenc E.w (extF c j))
    (hW : σ.reg zqW = W) (hWa : ∀ x, |wR (extF (bred c P)) (finsetToMask F) x n| ≤ W)
    (hWw : (p + 1) * W < 2 ^ E.w)
    (hP : σ.reg yP = p) (hp : 0 < p) (hLv : σ.reg yLev = lev) (hlw : lev < 2 ^ E.w)
    (hR : σ.reg yRho = ρ) (hρp : ρ < p)
    (hzc : σ.reg zqCap = cap) (hcw : cap + 1 + Z < 2 ^ E.w) (hAc : E.A * (cap + 1) ≤ 2 ^ (E.w - 1))
    (hZ1 : 2 ^ (lsA (finsetToMask M) a1 b1 n).length ≤ Z) (hZ2 : 2 ^ (lsB (finsetToMask M) b1 b2 n).length ≤ Z)
    (hAZ : E.A * (4 * Z + 4) ≤ 2 ^ (E.w - 1)) (hpZ : (p + 1) * (Z + 1) < 2 ^ E.w)
    (hO : aOX ≠ aOB ∧ aOX ≠ aOC ∧ aOB ≠ aOC)
    (hOU : ∀ a ∈ [yaSrt, yaUX, yaUB, yaUC, yaVX, yaVB, yaVC], a ≠ aOX ∧ a ≠ aOB ∧ a ≠ aOC) :
    ∃ τ cc, ∃ LX : List ℕ, den E (sideC aOX aOB aOC) σ = (.ok τ, cc) ∧
      cc ≤ Z * (700 * n + 800) + 48 * cap + 50 * n + 600 ∧ LX.Nodup ∧
      (∀ x, x ∈ LX ↔ x ∈ maskL c P F (gset n (lsA (finsetToMask M) a1 b1 n) ∪
        (gset n (lsB (finsetToMask M) b1 b2 n) \ M)) M lev p (ρ : ℤ)) ∧
      (LX.length ≤ cap → τ.reg yCnt = LX.length ∧ ArrL aOX LX τ ∧
         ArrL aOB (LX.map fun x => zenc E.w (wR (extF (bred c P)) (finsetToMask F) x n)) τ ∧
         ArrL aOC (LX.map fun x => zenc E.w (wR (extF c) (finsetToMask F) x n)) τ) ∧
      (cap < LX.length → τ.reg yCnt = cap + 1) := by
  obtain ⟨τ, cc, S, hd, hc, hSs, hSm, hO'⟩ := sideC_den (E := E) aOX aOB aOC (extF (bred c P)) (extF c)
    (finsetToMask F) (finsetToMask M) n a1 b1 b2 lev ρ p W cap Z σ hA1 hw hnw hN hM hMw h1 h2 h3 hab hbb hbw hF hFw
    hMa hNa hAN hBa hCa hW hWa hWw hP hp hLv hlw hR hρp hzc hcw hAc hZ1 hZ2 hAZ hpZ hO hOU
  obtain ⟨m1, m2, m3, m4⟩ := sideM c P F M E.w a1 b1 b2 lev ρ p W hp hρp hWa hWw S hSs hSm
  refine ⟨τ, cc, _, hd, hc, m2, m1, fun hl => ?_, fun hl => ?_⟩
  · unfold SlOut at hO'; rw [if_pos hl] at hO'; rw [← m3, ← m4]; exact hO'
  · unfold SlOut at hO'; rw [if_neg (by omega)] at hO'; exact hO'

theorem nodup_len_pow {n : ℕ} (l : List ℕ) (hnd : l.Nodup) (hl : ∀ x ∈ l, x < 2 ^ n) : l.length < 2 ^ (n + 1) := by
  have hs : l ⊆ List.range (2 ^ n) := fun x hx => List.mem_range.mpr (hl x hx)
  have := (hnd.subperm hs).length_le
  rw [List.length_range] at this
  have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- The fast output routine, in terms of masks. -/
theorem outFA_den {n : ℕ} (c : Fin n → ℤ) (P : ℤ) (F M : Finset (Fin n)) (m h k p j W cap f0 Z : ℕ) (T t : ℤ)
    (σ : St) (hA1 : 1 ≤ E.A) (hw : 3 ≤ E.w) (hnw : n < E.w) (h2n : 2 ^ n + 1 < 2 ^ E.w)
    (hF : σ.reg afF = finsetToMask F) (hM : σ.reg apM = finsetToMask M) (hMc : M.card = m)
    (hN : σ.reg afN = n) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hk : σ.reg atk = k) (hkh : k ≤ h) (hhw : h < 2 ^ E.w) (hAh : E.A * (h + 1) ≤ 2 ^ (E.w - 1))
    (hH : σ.reg zqH = h) (hP : σ.reg atp = p) (hp : 0 < p) (hj : σ.reg atj = j) (hjp : j < p)
    (hB : ∀ i < n, σ.arr zaWb i = zenc E.w (extF (bred c P) i)) (hC : ∀ i < n, σ.arr zaWc i = zenc E.w (extF c i))
    (hbal : σ.arr zaBal k = bal n m h k)
    (hT : σ.reg zqT = zenc E.w T) (ht : σ.reg zqt = zenc E.w t)
    (hW : σ.reg zqW = W) (hBW : ∑ i, |bred c P i| ≤ W) (hcW : ∑ i, |c i| ≤ W) (hW3 : W ≤ 2 ^ (E.w - 3))
    (hWw : (p + 1) * W < 2 ^ E.w)
    (hTB : |T + wR (extF (bred c P)) (finsetToMask F) (finsetToMask F) n| < 2 ^ (E.w - 1))
    (hTC : |t + wR (extF c) (finsetToMask F) (finsetToMask F) n| < 2 ^ (E.w - 1))
    (hcap : σ.reg zqCap = cap) (hf0 : σ.reg asF = f0) (hfw : f0 + cap + 1 < 2 ^ E.w)
    (hAf : E.A * (f0 + cap + 1) ≤ 2 ^ (E.w - 1))
    (hZ1 : 2 ^ (m + (bal n m h k - bal n m h k / 2)) ≤ Z)
    (hZ2 : 2 ^ (m + (n - bal n m h k - (n - bal n m h k) / 2)) ≤ Z)
    (hAZ : E.A * (4 * Z + 4) ≤ 2 ^ (E.w - 1)) (hpZ : (p + 1) * (Z + 1) < 2 ^ E.w) (hcw : cap + 1 + Z < 2 ^ E.w)
    (hAc : E.A * (4 * cap + 4) ≤ 2 ^ (E.w - 1))
    (hKw : ((2 * W + 1) * (2 * W + 1) + 1) * (cap + 1) < 2 ^ E.w) :
    ∃ τ cc, ∃ LL RL : List ℕ, den E outFA σ = (.ok τ, cc) ∧
      cc ≤ 2 * (Z * (700 * n + 800)) + cap * (600 * n + 1000) + 200 * n + 3000 ∧
      LL.Nodup ∧ RL.Nodup ∧ (∀ x, x ∈ LL ↔ x ∈ maskL c P F (balSel n m h M k) M k p (j : ℤ)) ∧
      (∀ y, y ∈ RL ↔ y ∈ maskL c P F (Rset (balSel n m h) M k) M (h - k) p
        ((zenc E.w (T + wR (extF (bred c P)) (finsetToMask F) (finsetToMask F) n - j + (p * W : ℕ)) % p : ℕ) : ℤ)) ∧
      (LL.length ≤ cap → RL.length ≤ cap →
        pcntL (fun x => wR (extF (bred c P)) (finsetToMask F) x n) (fun x => wR (extF c) (finsetToMask F) x n)
          (T + wR (extF (bred c P)) (finsetToMask F) (finsetToMask F) n)
          (t + wR (extF c) (finsetToMask F) (finsetToMask F) n) LL RL ≤ cap →
        ∃ L' : List ℕ, L'.Perm (pfndL (fun x => wR (extF (bred c P)) (finsetToMask F) x n)
          (fun x => wR (extF c) (finsetToMask F) x n) (T + wR (extF (bred c P)) (finsetToMask F) (finsetToMask F) n)
          (t + wR (extF c) (finsetToMask F) (finsetToMask F) n) (finsetToMask F) LL RL) ∧
          τ.reg asF = f0 + L'.length ∧ ∀ i (hi : i < L'.length), τ.arr zaFnd (f0 + i) = L'[i]) ∧
      (¬ (LL.length ≤ cap ∧ RL.length ≤ cap ∧
        pcntL (fun x => wR (extF (bred c P)) (finsetToMask F) x n) (fun x => wR (extF c) (finsetToMask F) x n)
          (T + wR (extF (bred c P)) (finsetToMask F) (finsetToMask F) n)
          (t + wR (extF c) (finsetToMask F) (finsetToMask F) n) LL RL ≤ cap) → τ.reg asF = f0) ∧
      (∀ i < f0, τ.arr zaFnd i = σ.arr zaFnd i) := by
  set Fm := finsetToMask F with hFm'
  set b := bal n m h k with hb
  set TB := T + wR (extF (bred c P)) Fm Fm n with hTBd
  set TC := t + wR (extF c) Fm Fm n with hTCd
  set ρR := zenc E.w (TB - j + (p * W : ℕ)) % p with hρR
  have hw1 : 1 ≤ E.w := by omega
  have hw2 : 2 ≤ E.w := by omega
  have hwn : E.w < 2 ^ E.w := Nat.lt_two_pow_self
  have h2nw : 2 ^ n < 2 ^ E.w := by omega
  have hFw : Fm < 2 ^ E.w := lt_trans (finsetToMask_lt F) h2nw
  have hMw : (finsetToMask M) < 2 ^ E.w := lt_trans (finsetToMask_lt M) h2nw
  have hnW : n < 2 ^ E.w := by omega
  have hbn : b ≤ n := le_trans (bal_le n m h k) (Nat.sub_le _ _)
  have hbw : b < 2 ^ E.w := by omega
  have hpZ' : p + 1 ≤ (p + 1) * (Z + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hpw : p < 2 ^ E.w := by omega
  have hWw' : W < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hWw
  have hpW : p * W < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ p)) hWw
  have hcapw : cap + 1 < 2 ^ E.w := by omega
  have hf0w : f0 < 2 ^ E.w := by omega
  have hjw : j < 2 ^ E.w := by omega
  have hkw : k < 2 ^ E.w := by omega
  have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAh
  have hAc1 : E.A * (cap + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAc
  have hWa : ∀ x, |wR (extF (bred c P)) Fm x n| ≤ (W : ℤ) := fun x => by
    rw [← wM_eq_wR]; exact (abs_wM_le F _ x).trans hBW
  have hWc : ∀ x, |wR (extF c) Fm x n| ≤ (W : ℤ) := fun x => by
    rw [← wM_eq_wR]; exact (abs_wM_le F _ x).trans hcW
  -- setup
  obtain ⟨τ1, c1, hd1, hc1, s1F, s1M, s1N, s1TB, s1TC, s1O, -, s1z, -, s1a, -, s1r⟩ :=
    setup_den (E := E) (extF (bred c P)) (extF c) Fm (finsetToMask M) n p W cap f0 T t σ hw1 hF hFw hM hMw hN hnW hA hB hC hT ht
      hP hpw hW hWw' hpW hcap hcapw hf0 hf0w
  -- the right residue
  have hv2 : ev E τ1 rhoE = ρR := ev_rhoE (E := E) τ1 TB j p W s1TB (by rw [s1r _ (by decide), hj]) hjw s1O hpW
    (by rw [s1r _ (by decide), hP]) hpw
  have hρp : ρR < p := Nat.mod_lt _ hp
  have hd2 := den_asg_eq (E := E) (x := zfR) (e := rhoE) (σ := τ1) rfl hv2 (by omega)
  set τ2 := τ1.set zfR ρR
  -- left parameters
  obtain ⟨τ3, c3, hd3, hc3, p3P, p3R, p3L, p3A, p3B2, p3B1, p3r, p3a⟩ := oPL_den (E := E) τ2 p j k b hw2
    (by simp [τ2]; rw [s1r _ (by decide), hP]) hpw (by simp [τ2]; rw [s1r _ (by decide), hj]) hjw
    (by simp [τ2]; rw [s1r _ (by decide), hk]) hkw hAk (by simp [τ2, s1a, hbal]) hbw
  have q3 : ∀ y, y ≠ zfR → y ∉ [yP, yRho, yLev, fA1, fB2, fB1] → τ3.reg y = τ1.reg y := fun y h1 h2 => by
    rw [p3r y h2]; simp [τ2, h1]
  have a3 : τ3.arr = σ.arr := by rw [p3a, show τ2.arr = τ1.arr by simp [τ2], s1a]
  have σ3 : ∀ y, y ∉ suL → y ≠ zfR → y ∉ [yP, yRho, yLev, fA1, fB2, fB1] → τ3.reg y = σ.reg y :=
    fun y h0 h1 h2 => by rw [q3 y h1 h2, s1r y h0]
  -- the left side
  have lA := lsA_len_sub (finsetToMask M) 0 (b / 2) n
  have lB := lsB_len_sub M (b / 2) b
  rw [hMc] at lB
  obtain ⟨τ4, c4, LL, hd4, hc4, hLnd, hLm, hLg, hLb⟩ := sideF (E := E) c P F M yaLX yaLB yaLC 0 (b / 2) b k j p W
    cap Z τ3 hA1 hw1 hnw (by rw [σ3 _ (by decide) (by decide) (by decide), hN])
    (by rw [σ3 _ (by decide) (by decide) (by decide), hM]) hMw p3A p3B1 p3B2 (Nat.zero_le _) (Nat.div_le_self _ _)
    hbw (by rw [q3 _ (by decide) (by decide), s1F]) hFw (by rw [q3 _ (by decide) (by decide), s1M])
    (by rw [q3 _ (by decide) (by decide), s1N]) hA (fun i hi => by rw [a3]; exact hB i hi)
    (fun i hi => by rw [a3]; exact hC i hi) (by rw [σ3 _ (by decide) (by decide) (by decide), hW]) hWa hWw p3P hp
    p3L hkw p3R hjp (by rw [σ3 _ (by decide) (by decide) (by decide), hcap]) hcw hAc1
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hZ1)
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hZ1) hAZ hpZ (by decide) (by decide)
  rw [setL m h M k (b / 2) (Nat.div_le_self _ _)] at hLm
  have g4 : ∀ y, y ∉ wr (sideC yaLX yaLB yaLC) → τ4.reg y = τ3.reg y := den_frame _ _ _ (by rw [hd4])
  have a4 : ∀ a, a ∉ sa (sideC yaLX yaLB yaLC) → τ4.arr a = τ3.arr a := den_arrF E _ _ _ (by rw [hd4])
  have hyL : τ4.reg yCnt ≤ cap + 1 := by
    by_cases hl : LL.length ≤ cap
    · rw [(hLg hl).1]; omega
    · rw [hLb (by omega)]
  have hd5 := al_movr (E := E) τ4 zqCL yCnt (by omega)
  set τ5 := τ4.set zqCL (τ4.reg yCnt)
  -- right parameters
  obtain ⟨τ6, c6, hd6, hc6, p6R, p6L, p6A, p6B2, p6B1, p6r, p6a⟩ := oPR_den (E := E) τ5 ρR k h b n hw2
    (by simp [τ5]; rw [g4 _ (by decide), p3r _ (by decide)]; simp [τ2]) (by omega)
    (by simp [τ5]; rw [g4 _ (by decide), σ3 _ (by decide) (by decide) (by decide), hH]) hhw
    (by simp [τ5]; rw [g4 _ (by decide), σ3 _ (by decide) (by decide) (by decide), hk]) hkh
    (by simp [τ5]; rw [g4 _ (by decide), p3B2])
    (by simp [τ5]; rw [g4 _ (by decide), σ3 _ (by decide) (by decide) (by decide), hN]) hbn hnW
  have q6 : ∀ y, y ∉ [yRho, yLev, fA1, fB2, fB1] → y ≠ zqCL → y ∉ wr (sideC yaLX yaLB yaLC) →
      τ6.reg y = τ3.reg y := fun y h1 h2 h3 => by rw [p6r y h1]; simp [τ5, h2]; exact g4 y h3
  have a6 : ∀ a, a ∉ sa (sideC yaLX yaLB yaLC) → τ6.arr a = σ.arr a := fun a h => by
    rw [p6a]; simp only [τ5, St.set_arr]; rw [a4 a h, a3]
  -- the right side
  have rA := lsA_len_sub (finsetToMask M) b (b + (n - b) / 2) n
  have rB := lsB_len_sub M (b + (n - b) / 2) n
  rw [hMc] at rB
  obtain ⟨τ7, c7, RL, hd7, hc7, hRnd, hRm, hRg, hRb⟩ := sideF (E := E) c P F M yaRX yaRB yaRC b (b + (n - b) / 2) n
    (h - k) ρR p W cap Z τ6 hA1 hw1 hnw
    (by rw [q6 _ (by decide) (by decide) (by decide), σ3 _ (by decide) (by decide) (by decide), hN])
    (by rw [q6 _ (by decide) (by decide) (by decide), σ3 _ (by decide) (by decide) (by decide), hM]) hMw
    p6A p6B1 p6B2 (by omega) (by omega) hnW
    (by rw [q6 _ (by decide) (by decide) (by decide), q3 _ (by decide) (by decide), s1F]) hFw
    (by rw [q6 _ (by decide) (by decide) (by decide), q3 _ (by decide) (by decide), s1M])
    (by rw [q6 _ (by decide) (by decide) (by decide), q3 _ (by decide) (by decide), s1N]) hA
    (fun i hi => by rw [a6 _ (by decide)]; exact hB i hi) (fun i hi => by rw [a6 _ (by decide)]; exact hC i hi)
    (by rw [q6 _ (by decide) (by decide) (by decide), σ3 _ (by decide) (by decide) (by decide), hW]) hWa hWw
    (by rw [q6 _ (by decide) (by decide) (by decide), p3P]) hp p6L (by omega) p6R hρp
    (by rw [q6 _ (by decide) (by decide) (by decide), σ3 _ (by decide) (by decide) (by decide), hcap]) hcw hAc1
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hZ2)
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hZ2) hAZ hpZ (by decide) (by decide)
  rw [setR m h M k (b + (n - b) / 2) (Nat.le_add_right _ _)] at hRm
  have g7 : ∀ y, y ∉ wr (sideC yaRX yaRB yaRC) → τ7.reg y = τ6.reg y := den_frame _ _ _ (by rw [hd7])
  have a7 : ∀ a, a ∉ sa (sideC yaRX yaRB yaRC) → τ7.arr a = τ6.arr a := den_arrF E _ _ _ (by rw [hd7])
  have hyR : τ7.reg yCnt ≤ cap + 1 := by
    by_cases hl : RL.length ≤ cap
    · rw [(hRg hl).1]; omega
    · rw [hRb (by omega)]
  have hd8 := al_movr (E := E) τ7 zqCR yCnt (by omega)
  set τ8 := τ7.set zqCR (τ7.reg yCnt)
  -- registers after both sides
  have q8 : ∀ y, y ≠ zqCR → y ∉ wr (sideC yaRX yaRB yaRC) → y ∉ [yRho, yLev, fA1, fB2, fB1] → y ≠ zqCL →
      y ∉ wr (sideC yaLX yaLB yaLC) → τ8.reg y = τ3.reg y := fun y h1 h2 h3 h4 h5 => by
    simp only [τ8, St.set_reg]; rw [if_neg h1, g7 y h2, q6 y h3 h4 h5]
  have a8 : ∀ a, a ∉ sa (sideC yaRX yaRB yaRC) → a ∉ sa (sideC yaLX yaLB yaLC) → τ8.arr a = σ.arr a :=
    fun a h1 h2 => by simp only [τ8, St.set_arr]; rw [a7 a h1, a6 a h2]
  have e8L : τ8.reg zqCL = τ4.reg yCnt := by
    simp only [τ8, St.set_reg]; rw [if_neg (by decide), g7 _ (by decide), p6r _ (by decide)]; simp [τ5]
  have e8R : τ8.reg zqCR = τ7.reg yCnt := by simp [τ8]
  have e8c : τ8.reg zqCap = cap := by
    rw [q8 _ (by decide) (by decide) (by decide) (by decide) (by decide), σ3 _ (by decide) (by decide) (by decide),
      hcap]
  have e8f : τ8.reg asF = f0 := by
    rw [q8 _ (by decide) (by decide) (by decide) (by decide) (by decide), σ3 _ (by decide) (by decide) (by decide),
      hf0]
  have hz8 : ∀ i, τ8.arr zaFnd i = σ.arr zaFnd i := fun i => by rw [a8 _ (by decide) (by decide)]
  have hcost : c1 + (ecost rhoE + 1) + c3 + c4 + 2 + c6 + c7 + 2 ≤
      2 * (Z * (700 * n + 800)) + 96 * cap + 163 * n + 1500 := by
    simp only [rhoE, ecost]; omega
  have hcm : 96 * cap ≤ cap * (600 * n + 1000) := by
    have h96 : cap * 96 ≤ cap * (600 * n + 1000) := Nat.mul_le_mul_left cap (by omega)
    rw [Nat.mul_comm 96 cap]; exact h96
  -- the pairing
  by_cases hgL : LL.length ≤ cap
  · by_cases hgR : RL.length ≤ cap
    · obtain ⟨y1, y2, y3, y4⟩ := hLg hgL
      obtain ⟨z1, z2, z3, z4⟩ := hRg hgR
      have hd9 := al_movr (E := E) τ8 lpNL zqCL (by rw [e8L, y1]; omega)
      rw [e8L, y1] at hd9
      set τ9 := τ8.set lpNL LL.length
      have hd10 := al_movr (E := E) τ9 lpNR zqCR (by simp [τ9, e8R, z1]; omega)
      rw [show τ9.reg zqCR = RL.length by simp [τ9, e8R, z1]] at hd10
      set τ10 := τ9.set lpNR RL.length
      have q10 : ∀ y, y ≠ lpNR → y ≠ lpNL → τ10.reg y = τ8.reg y := fun y h1 h2 => by simp [τ10, τ9, h1, h2]
      have a10 : τ10.arr = τ8.arr := by simp [τ10, τ9]
      have arL : ∀ a l, a ∉ sa (sideC yaRX yaRB yaRC) → ArrL a l τ4 → ArrL a l τ10 := fun a l h hl i hi => by
        rw [a10]; simp only [τ8, St.set_arr]; rw [a7 a h, p6a]; simp only [τ5, St.set_arr]; exact hl i hi
      have arR : ∀ a l, ArrL a l τ7 → ArrL a l τ10 := fun a l hl i hi => by
        rw [a10]; simp only [τ8, St.set_arr]; exact hl i hi
      have r10 : ∀ y, y ≠ lpNR → y ≠ lpNL → y ≠ zqCR → y ∉ wr (sideC yaRX yaRB yaRC) →
          y ∉ [yRho, yLev, fA1, fB2, fB1] → y ≠ zqCL → y ∉ wr (sideC yaLX yaLB yaLC) → y ≠ zfR →
          y ∉ [yP, yRho, yLev, fA1, fB2, fB1] → τ10.reg y = τ1.reg y :=
        fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 => by rw [q10 y h1 h2, q8 y h3 h4 h5 h6 h7, q3 y h8 h9]
      have hLlt : ∀ x ∈ LL, x < 2 ^ n := fun x hx => by
        have := (hLm x).mp hx
        exact ((mem_maskL c P F (disjoint_of_subset_left (balSel_sub n m h M k) disjoint_compl_left) _ _ _ x).mp
          this).1
      have hRlt : ∀ y ∈ RL, y < 2 ^ n := fun y hy => by
        have := (hRm y).mp hy
        exact ((mem_maskL c P F (disjoint_of_subset_left (show Rset (balSel n m h) M k ⊆ Mᶜ from sdiff_subset)
          disjoint_compl_left) _ _ _ y).mp this).1
      obtain ⟨τ11, c11, L', hd11, hc11, hperm, hgood, hbad, hpre⟩ := prF_den (E := E) τ10 LL RL
        (fun x => wR (extF (bred c P)) Fm x n) (fun x => wR (extF c) Fm x n) TB TC W cap Fm f0 n hA1 hw
        (arL _ _ (by decide) y2) (arL _ _ (by decide) y3) (arL _ _ (by decide) y4) (arR _ _ z2) (arR _ _ z3)
        (arR _ _ z4) (by simp [τ10, τ9]) (by simp [τ10])
        (by rw [r10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), s1TB])
        (by rw [r10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), s1TC]) hTB hTC
        (by rw [r10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), s1r _ (by decide), hW]) hW3 (fun x _ => ⟨hWa x, hWc x⟩) (fun y _ => ⟨hWa y, hWc y⟩) hKw
        (by rw [r10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), s1r _ (by decide), hN]) (nodup_len_pow RL hRnd hRlt) (by omega)
        (by rw [r10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), s1r _ (by decide), hF]) hFw
        (by rw [r10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), s1r _ (by decide), hcap])
        (by rw [r10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), s1r _ (by decide), hf0])
        (by rw [r10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), s1z]) hgL hgR hAc hfw hAf
        (fun v hv => lt_trans (hLlt v hv) h2nw) (fun v hv => lt_trans (hRlt v hv) h2nw)
      have hd9' := al_ite_rr_f (E := E) (a := zqCap) (b := zqCL) (s := .skip)
        (t := .ite (.r zqCap) (.r zqCR) .skip (.seq (asR lpNL zqCL) (.seq (asR lpNR zqCR) prF))) (σ := τ8)
        (by rw [e8c]; omega) (by rw [e8L, y1]; omega) (by rw [e8c, e8L, y1]; omega)
      have hd9'' := al_ite_rr_f (E := E) (a := zqCap) (b := zqCR) (s := .skip)
        (t := .seq (asR lpNL zqCL) (.seq (asR lpNR zqCR) prF)) (σ := τ8)
        (by rw [e8c]; omega) (by rw [e8R, z1]; omega) (by rw [e8c, e8R, z1]; omega)
      have hden : den E outFA σ = (.ok τ11, (den E outFA σ).2) := Prod.ext (by
        rw [outFA, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5,
          den_seq_ok hd6, den_seq_ok hd7, den_seq_ok hd8, finF, hd9', hd9'', den_seq_ok hd9, den_seq_ok hd10, hd11]) rfl
      refine ⟨τ11, (den E outFA σ).2, LL, RL, hden, ?_, hLnd, hRnd, hLm, hRm, fun _ _ hc => ⟨L', hperm, hgood hc⟩,
        fun hn => hbad (by omega), fun i hi => by rw [hpre i hi, a10, hz8]⟩
      rw [outFA, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5,
        den_seq_ok hd6, den_seq_ok hd7, den_seq_ok hd8, finF, hd9', hd9'', den_seq_ok hd9, den_seq_ok hd10, hd11]
      simp only
      have m1 : RL.length * (n + 1) ≤ cap * n + cap :=
        calc RL.length * (n + 1) ≤ cap * (n + 1) := Nat.mul_le_mul_right _ hgR
          _ = cap * n + cap := by ring
      have m2 : LL.length * (172 * (n + 1) + 181) ≤ 172 * (cap * n) + 353 * cap :=
        calc LL.length * (172 * (n + 1) + 181) ≤ cap * (172 * (n + 1) + 181) := Nat.mul_le_mul_right _ hgL
          _ = 172 * (cap * n) + 353 * cap := by ring
      have m3 : cap * (600 * n + 1000) = 600 * (cap * n) + 1000 * cap := by ring
      omega
    · have hR1 : τ7.reg yCnt = cap + 1 := hRb (by omega)
      have hL1 : τ4.reg yCnt = LL.length := (hLg hgL).1
      have hd9' := al_ite_rr_f (E := E) (a := zqCap) (b := zqCL) (s := .skip)
        (t := .ite (.r zqCap) (.r zqCR) .skip (.seq (asR lpNL zqCL) (.seq (asR lpNR zqCR) prF))) (σ := τ8)
        (by rw [e8c]; omega) (by rw [e8L, hL1]; omega) (by rw [e8c, e8L, hL1]; omega)
      have hd9'' := al_ite_rr_t (E := E) (a := zqCap) (b := zqCR) (s := .skip)
        (t := .seq (asR lpNL zqCL) (.seq (asR lpNR zqCR) prF)) (σ := τ8)
        (by rw [e8c]; omega) (by rw [e8R, hR1]; omega) (by rw [e8c, e8R, hR1]; omega)
      have hden : den E outFA σ = (.ok τ8, (den E outFA σ).2) := Prod.ext (by
        rw [outFA, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5,
          den_seq_ok hd6, den_seq_ok hd7, den_seq_ok hd8, finF, hd9', hd9'', den_skip']) rfl
      refine ⟨τ8, (den E outFA σ).2, LL, RL, hden, ?_, hLnd, hRnd, hLm, hRm, fun _ h' => absurd h' hgR,
        fun _ => e8f, fun i _ => hz8 i⟩
      rw [outFA, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5,
        den_seq_ok hd6, den_seq_ok hd7, den_seq_ok hd8, finF, hd9', hd9'', den_skip']
      simp only
      omega
  · have hL1 : τ4.reg yCnt = cap + 1 := hLb (by omega)
    have hd9' := al_ite_rr_t (E := E) (a := zqCap) (b := zqCL) (s := .skip)
      (t := .ite (.r zqCap) (.r zqCR) .skip (.seq (asR lpNL zqCL) (.seq (asR lpNR zqCR) prF))) (σ := τ8)
      (by rw [e8c]; omega) (by rw [e8L, hL1]; omega) (by rw [e8c, e8L, hL1]; omega)
    have hden : den E outFA σ = (.ok τ8, (den E outFA σ).2) := Prod.ext (by
      rw [outFA, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5,
        den_seq_ok hd6, den_seq_ok hd7, den_seq_ok hd8, finF, hd9', den_skip']) rfl
    refine ⟨τ8, (den E outFA σ).2, LL, RL, hden, ?_, hLnd, hRnd, hLm, hRm, fun h' => absurd h' hgL,
      fun _ => e8f, fun i _ => hz8 i⟩
    rw [outFA, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5,
      den_seq_ok hd6, den_seq_ok hd7, den_seq_ok hd8, finF, hd9', den_skip']
    simp only
    omega

end
end SS.Fast.Impl.HL
