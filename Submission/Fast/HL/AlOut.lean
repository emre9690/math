import Submission.Fast.HL.AlPair

/-!
# The output routine of the alias trial on the machine

`outC` runs after a successful trial draw `(M, F, k, p, j)`: it builds the two index lists `glL`/`grL`
(`glC`), enumerates the masks of each side with the right level and residue (`enC`, twice), and, when both
lists fit in `cap`, pairs them (`pairC`), appending the found masks to `aFnd`; if more than `cap` pairs are
visited the appended masks are dropped.  `outC_spec` is the `OSpec` for `outBal`, and `stage_outC` the whole
stage on the machine.  Registers 1410–1417, arrays 1450–1461.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "zqW" => (1410 : ℕ)
scoped notation "zqCap" => (1411 : ℕ)
scoped notation "zqH" => (1412 : ℕ)
scoped notation "zqT" => (1413 : ℕ)
scoped notation "zqt" => (1414 : ℕ)
scoped notation "zqF0" => (1415 : ℕ)
scoped notation "zqCL" => (1416 : ℕ)
scoped notation "zqCR" => (1417 : ℕ)

scoped notation "zaWb" => (1450 : ℕ)
scoped notation "zaWc" => (1451 : ℕ)
scoped notation "zaBal" => (1452 : ℕ)
scoped notation "zaGL" => (1453 : ℕ)
scoped notation "zaGR" => (1454 : ℕ)
scoped notation "zaLX" => (1455 : ℕ)
scoped notation "zaLB" => (1456 : ℕ)
scoped notation "zaLC" => (1457 : ℕ)
scoped notation "zaRX" => (1458 : ℕ)
scoped notation "zaRB" => (1459 : ℕ)
scoped notation "zaRC" => (1460 : ℕ)
scoped notation "zaFnd" => (1461 : ℕ)

def asR (x y : ℕ) : Cm := .asg x (.r y)

def suL : List ℕ := [awF, awM, awN, awX, awB, awC, awK, awI, lpTB, lpTC, eOff, eCap1, zqF0, lpCnt]

/-- Setup: weight registers, the targets `T - ΣF bred` and `t - ΣF c`, offset, cap, saved length. -/
def oSetC : Cm :=
  .seq (asR awF afF) (.seq (asR awM apM) (.seq (asR awN afN) (.seq (asR awX afF) (.seq (wtC zaWb zaWc)
    (.seq (.asg lpTB (.bin .add (.r zqT) (.r awB))) (.seq (.asg lpTC (.bin .add (.r zqt) (.r awC)))
    (.seq (.asg eOff (.bin .mul (.r atp) (.r zqW))) (.seq (.asg eCap1 (.bin .add (.r zqCap) (.k 1)))
    (.seq (asR zqF0 asF) (.asg lpCnt (.k 0)))))))))))

/-- The left enumeration. -/
def encL : Cm :=
  .seq (asR amL gNL) (.seq (asR eLev atk) (.seq (asR eRho atj)
    (.seq (enC zaGL zaLX zaLB zaLC zaWb zaWc) (asR zqCL eCnt))))

/-- The right residue `(TB - j + p W) % p`. -/
def rhoE : Ex := .bin .rem (.bin .add (.bin .sub (.r lpTB) (.r atj)) (.r eOff)) (.r atp)

/-- The right enumeration. -/
def encR : Cm :=
  .seq (asR amL gNR) (.seq (.asg eLev (.bin .sub (.r zqH) (.r atk))) (.seq (.asg eRho rhoE)
    (.seq (enC zaGR zaRX zaRB zaRC zaWb zaWc) (asR zqCR eCnt))))

/-- Pairing when both sides fit. -/
def finC : Cm :=
  .ite (.r zqCL) (.r eCap1) (.ite (.r zqCR) (.r eCap1)
    (.seq (asR lpNL zqCL) (.seq (asR lpNR zqCR) (.seq (pairC zaLX zaLB zaLC zaRX zaRB zaRC zaFnd)
      (.ite (.r zqCap) (.r lpCnt) (asR asF zqF0) .skip)))) .skip) .skip

/-- The output routine. -/
def outC : Cm := .seq oSetC (.seq (glC zaGL zaGR zaBal) (.seq encL (.seq encR finC)))

section
variable {E : Env}

theorem al_movr (σ : St) (x y : ℕ) (h : σ.reg y < 2 ^ E.w) :
    den E (asR x y) σ = (.ok (σ.set x (σ.reg y)), 2) := al_mov σ x y h

theorem setup_den (gb gc : ℕ → ℤ) (Fm Mm n p W cap f0 : ℕ) (T t : ℤ) (σ : St) (hw : 1 ≤ E.w)
    (hF : σ.reg afF = Fm) (hFw : Fm < 2 ^ E.w) (hM : σ.reg apM = Mm) (hMw : Mm < 2 ^ E.w)
    (hN : σ.reg afN = n) (hNw : n < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hB : ∀ j < n, σ.arr zaWb j = zenc E.w (gb j)) (hC : ∀ j < n, σ.arr zaWc j = zenc E.w (gc j))
    (hT : σ.reg zqT = zenc E.w T) (ht : σ.reg zqt = zenc E.w t) (hP : σ.reg atp = p) (hpw : p < 2 ^ E.w)
    (hW : σ.reg zqW = W) (hWw : W < 2 ^ E.w) (hpW : p * W < 2 ^ E.w)
    (hcap : σ.reg zqCap = cap) (hcw : cap + 1 < 2 ^ E.w) (hf0 : σ.reg asF = f0) (hf0w : f0 < 2 ^ E.w) :
    ∃ τ c, den E oSetC σ = (.ok τ, c) ∧ c ≤ 63 * n + 50 ∧
      τ.reg awF = Fm ∧ τ.reg awM = Mm ∧ τ.reg awN = n ∧
      τ.reg lpTB = zenc E.w (T + wR gb Fm Fm n) ∧ τ.reg lpTC = zenc E.w (t + wR gc Fm Fm n) ∧
      τ.reg eOff = p * W ∧ τ.reg eCap1 = cap + 1 ∧ τ.reg zqF0 = f0 ∧ τ.reg lpCnt = 0 ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos ∧ (∀ y, y ∉ suL → τ.reg y = σ.reg y) := by
  have d1 := al_movr (E := E) σ awF afF (by rw [hF]; exact hFw)
  set σ1 := σ.set awF (σ.reg afF)
  have d2 := al_movr (E := E) σ1 awM apM (by simp [σ1, hM, hMw])
  set σ2 := σ1.set awM (σ1.reg apM)
  have d3 := al_movr (E := E) σ2 awN afN (by simp [σ2, σ1, hN, hNw])
  set σ3 := σ2.set awN (σ2.reg afN)
  have d4 := al_movr (E := E) σ3 awX afF (by simp [σ3, σ2, σ1, hF, hFw])
  set σ4 := σ3.set awX (σ3.reg afF)
  obtain ⟨τw, cw, dw, hcw', wB, wC, -, wfr, war, wpos⟩ := wtC_den (E := E) zaWb zaWc gb gc Fm Mm Fm n σ4 hw
    (by simp [σ4, σ3, σ2, σ1, hF]) hFw (by simp [σ4, σ3, σ2, σ1, hF]) hFw (by simp [σ4, σ3, σ2, σ1, hM]) hMw
    (by simp [σ4, σ3, σ2, σ1, hN]) hNw hA (by simpa [σ4, σ3, σ2, σ1] using hB) (by simpa [σ4, σ3, σ2, σ1] using hC)
  have rw' : ∀ y, y ≠ awF → y ≠ awM → y ≠ awN → y ≠ awX → y ≠ awB → y ≠ awC → y ≠ awK → y ≠ awI →
      τw.reg y = σ.reg y := by
    intro y h1 h2 h3 h4 h5 h6 h7 h8; rw [wfr y h5 h6 h7 h8]; simp [σ4, σ3, σ2, σ1, h1, h2, h3, h4]
  have zT := zenc_lt E.w T
  have zt := zenc_lt E.w t
  have zB := zenc_lt E.w (wR gb Fm Fm n)
  have zC := zenc_lt E.w (wR gc Fm Fm n)
  have d5 := al_asg (E := E) (x := lpTB) (e := .bin .add (.r zqT) (.r awB)) (σ := τw)
    (v := zenc E.w (T + wR gb Fm Fm n)) rfl (by
      simp only [ev]; rw [rw' zqT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hT, wB, Nat.mod_eq_of_lt zT, Nat.mod_eq_of_lt zB, zenc_add, Nat.mod_eq_of_lt (zenc_lt _ _)])
  set τ5 := τw.set lpTB (zenc E.w (T + wR gb Fm Fm n))
  have d6 := al_asg (E := E) (x := lpTC) (e := .bin .add (.r zqt) (.r awC)) (σ := τ5)
    (v := zenc E.w (t + wR gc Fm Fm n)) rfl (by
      simp only [ev, τ5, St.set_reg]; rw [if_neg (by decide), if_neg (by decide),
        rw' zqt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), ht, wC, Nat.mod_eq_of_lt zt, Nat.mod_eq_of_lt zC, zenc_add, Nat.mod_eq_of_lt (zenc_lt _ _)])
  set τ6 := τ5.set lpTC (zenc E.w (t + wR gc Fm Fm n))
  have hP6 : τ6.reg atp = p := by
    simp only [τ6, τ5, St.set_reg]; rw [if_neg (by decide), if_neg (by decide)]
    rw [rw' atp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hP]
  have hW6 : τ6.reg zqW = W := by
    simp only [τ6, τ5, St.set_reg]; rw [if_neg (by decide), if_neg (by decide)]
    rw [rw' zqW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hW]
  have d7 := al_asg (E := E) (x := eOff) (e := .bin .mul (.r atp) (.r zqW)) (σ := τ6) (v := p * W) rfl (by
      simp only [ev, opv]; rw [hP6, hW6, Nat.mod_eq_of_lt hpw, Nat.mod_eq_of_lt hWw, Nat.mod_eq_of_lt hpW,
        Nat.mod_eq_of_lt hpW])
  set τ7 := τ6.set eOff (p * W)
  have hc7 : τ7.reg zqCap = cap := by
    simp only [τ7, τ6, τ5, St.set_reg]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    rw [rw' zqCap (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcap]
  have m1 : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have d8 := al_asg (E := E) (x := eCap1) (e := .bin .add (.r zqCap) (.k 1)) (σ := τ7) (v := cap + 1) rfl (by
      simp only [ev, opv]; rw [hc7, Nat.mod_eq_of_lt (by omega : cap < 2 ^ E.w), Nat.mod_eq_of_lt m1,
        Nat.mod_eq_of_lt hcw, Nat.mod_eq_of_lt hcw])
  set τ8 := τ7.set eCap1 (cap + 1)
  have hf8 : τ8.reg asF = f0 := by
    simp only [τ8, τ7, τ6, τ5, St.set_reg]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    rw [rw' asF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hf0]
  have d9 := al_movr (E := E) τ8 zqF0 asF (by rw [hf8]; exact hf0w)
  set τ9 := τ8.set zqF0 (τ8.reg asF)
  have d10 := al_set0 (E := E) τ9 lpCnt
  refine ⟨τ9.set lpCnt 0, ?c, ?den, ?cost, ?_⟩
  case den =>
    rw [oSetC, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4, den_seq_ok dw, den_seq_ok d5,
      den_seq_ok d6, den_seq_ok d7, den_seq_ok d8, den_seq_ok d9, d10]
  case cost => simp only [ecost, cc_one, cc_zero]; omega
  have g : ∀ y, y ≠ lpCnt → y ≠ zqF0 → y ≠ eCap1 → y ≠ eOff → y ≠ lpTC → y ≠ lpTB →
      (τ9.set lpCnt 0).reg y = τw.reg y := by
    intro y h1 h2 h3 h4 h5 h6; simp [τ9, τ8, τ7, τ6, τ5, h1, h2, h3, h4, h5, h6]
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp [τ9, τ8, τ7], by simp [τ9, τ8], by simp [τ9, hf8], by simp, ?_, ?_, ?_⟩
  · rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      wfr _ (by decide) (by decide) (by decide) (by decide)]; simp [σ4, σ3, σ2, σ1, hF]
  · rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      wfr _ (by decide) (by decide) (by decide) (by decide)]; simp [σ4, σ3, σ2, σ1, hM]
  · rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      wfr _ (by decide) (by decide) (by decide) (by decide)]; simp [σ4, σ3, σ2, σ1, hN]
  · simp [τ9, τ8, τ7, τ6, τ5]
  · simp [τ9, τ8, τ7, τ6, τ5]
  · simp [τ9, τ8, τ7, τ6, τ5, war, σ4, σ3, σ2, σ1]
  · simp [τ9, τ8, τ7, τ6, τ5, wpos, σ4, σ3, σ2, σ1]
  · intro y hy
    simp only [suL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hy
    rw [g y h14 h13 h12 h11 h10 h9, rw' y h1 h2 h3 h4 h5 h6 h7 h8]

theorem ev_rhoE (σ : St) (TB : ℤ) (j p W : ℕ) (hTB : σ.reg lpTB = zenc E.w TB) (hj : σ.reg atj = j)
    (hjw : j < 2 ^ E.w) (hO : σ.reg eOff = p * W) (hpW : p * W < 2 ^ E.w) (hP : σ.reg atp = p)
    (hpw : p < 2 ^ E.w) : ev E σ rhoE = zenc E.w (TB - j + (p * W : ℕ)) % p := by
  have zj : zenc E.w (j : ℤ) = j := zenc_natCast E.w j hjw
  have zq : zenc E.w ((p * W : ℕ) : ℤ) = p * W := zenc_natCast E.w _ hpW
  have h1 := zenc_sub E.w TB j
  rw [zj] at h1
  have h2 := zenc_add E.w (TB - j) ((p * W : ℕ) : ℤ)
  rw [zq] at h2
  simp only [rhoE, ev, hTB, hj, hO, hP, Nat.mod_eq_of_lt (zenc_lt _ _), Nat.mod_eq_of_lt hjw, Nat.mod_eq_of_lt hpW,
    Nat.mod_eq_of_lt hpw]
  rw [h1, h2]; rfl

theorem den_skip' (σ : St) : den E .skip σ = (.ok σ, 0) := by simp [den]

theorem len_subsL_filter (G : List ℕ) (q : ℕ → Bool) : ((subsL G).filter q).length ≤ 2 ^ G.length :=
  (List.length_filter_le _ _).trans (by simp [subsL])

theorem lt_of_mem_subsL_filter {n : ℕ} (G : List ℕ) (hG : ∀ g ∈ G, g < n) (q : ℕ → Bool) (v : ℕ)
    (hv : v ∈ (subsL G).filter q) : v < 2 ^ n :=
  ((mem_subsL (n := n) G hG v).mp (List.mem_of_mem_filter hv)).1

theorem glL_len (Mm b N : ℕ) : (glL Mm b N).length ≤ N := (List.length_filter_le _ _).trans (by simp)
theorem grL_len (Mm b N : ℕ) : (grL Mm b N).length ≤ N := (List.length_filter_le _ _).trans (by simp)

/-- The output routine on the machine, in terms of the enumerated lists. -/
theorem outC_den (gb gc : ℕ → ℤ) (Fm Mm n k p j W cap h b f0 : ℕ) (T t : ℤ) (LL RL : List ℕ) (ρR : ℕ) (σ : St)
    (hw : 3 ≤ E.w) (hnw : n < E.w) (h2n : 2 ^ n + 1 < 2 ^ E.w)
    (hF : σ.reg afF = Fm) (hFw : Fm < 2 ^ E.w) (hM : σ.reg apM = Mm) (hMw : Mm < 2 ^ E.w)
    (hN : σ.reg afN = n) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hk : σ.reg atk = k) (hkh : k ≤ h) (hhw : h < 2 ^ E.w) (hAh : E.A * (h + 1) ≤ 2 ^ (E.w - 1))
    (hH : σ.reg zqH = h)
    (hP : σ.reg atp = p) (hp : 0 < p) (hpw : p < 2 ^ E.w) (hj : σ.reg atj = j) (hjp : j < p)
    (hB : ∀ i < n, σ.arr zaWb i = zenc E.w (gb i)) (hC : ∀ i < n, σ.arr zaWc i = zenc E.w (gc i))
    (hbal : σ.arr zaBal k = b) (hbw : b < 2 ^ E.w)
    (hT : σ.reg zqT = zenc E.w T) (ht : σ.reg zqt = zenc E.w t)
    (hW : σ.reg zqW = W) (hWa : ∀ x, |wR gb Fm x n| ≤ W) (hWw : (p + 1) * W < 2 ^ E.w)
    (hbd : ∀ x, |wR gb Fm x n| ≤ 2 ^ (E.w - 3) ∧ |wR gc Fm x n| ≤ 2 ^ (E.w - 3))
    (hTB : |T + wR gb Fm Fm n| < 2 ^ (E.w - 1)) (hTC : |t + wR gc Fm Fm n| < 2 ^ (E.w - 1))
    (hcap : σ.reg zqCap = cap) (hAc : E.A * (cap + 1) ≤ 2 ^ (E.w - 1))
    (hf0 : σ.reg asF = f0) (hfw : f0 + cap * cap + cap + 1 < 2 ^ E.w)
    (hAf : E.A * (f0 + cap * cap + cap + 1) ≤ 2 ^ (E.w - 1))
    (hLL : LL = (subsL (glL Mm b n)).filter (enP gb Fm Mm n k p (j : ℤ)))
    (hρR : ρR = zenc E.w (T + wR gb Fm Fm n - j + (p * W : ℕ)) % p)
    (hRL : RL = (subsL (grL Mm b n)).filter (enP gb Fm Mm n (h - k) p (ρR : ℤ))) :
    ∃ τ c, den E outC σ = (.ok τ, c) ∧
      c ≤ 2 ^ (glL Mm b n).length * (93 * n + 73) + 2 ^ (grL Mm b n).length * (93 * n + 73) +
        cap * (83 * cap + 11) + 106 * n + 200 ∧
      (LL.length ≤ cap → RL.length ≤ cap →
        pcntL (fun x => wR gb Fm x n) (fun x => wR gc Fm x n) (T + wR gb Fm Fm n) (t + wR gc Fm Fm n) LL RL ≤ cap →
        τ.reg asF = f0 + (pfndL (fun x => wR gb Fm x n) (fun x => wR gc Fm x n) (T + wR gb Fm Fm n)
          (t + wR gc Fm Fm n) Fm LL RL).length ∧
        ∀ i (hi : i < (pfndL (fun x => wR gb Fm x n) (fun x => wR gc Fm x n) (T + wR gb Fm Fm n)
          (t + wR gc Fm Fm n) Fm LL RL).length), τ.arr zaFnd (f0 + i) = (pfndL (fun x => wR gb Fm x n)
            (fun x => wR gc Fm x n) (T + wR gb Fm Fm n) (t + wR gc Fm Fm n) Fm LL RL)[i]) ∧
      (¬ (LL.length ≤ cap ∧ RL.length ≤ cap ∧
        pcntL (fun x => wR gb Fm x n) (fun x => wR gc Fm x n) (T + wR gb Fm Fm n) (t + wR gc Fm Fm n) LL RL ≤ cap) →
        τ.reg asF = f0) ∧
      (∀ i, i < f0 → τ.arr zaFnd i = σ.arr zaFnd i) ∧
      (∀ a', (a' < 1453 ∨ 1461 < a') → τ.arr a' = σ.arr a') ∧ τ.pos = σ.pos := by
  have hw1 : 1 ≤ E.w := by omega
  have hwn : E.w < 2 ^ E.w := Nat.lt_two_pow_self
  have hnW : n < 2 ^ E.w := by omega
  have hn1 : n + 1 < 2 ^ E.w := by omega
  have hWle : W ≤ (p + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  have hpWle : p * W ≤ (p + 1) * W := Nat.mul_le_mul_right _ (by omega)
  have hWw' : W < 2 ^ E.w := by omega
  have hpW : p * W < 2 ^ E.w := by omega
  have hkw : k < 2 ^ E.w := by omega
  have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAh
  have hjw : j < 2 ^ E.w := by omega
  have h2nw : 2 ^ n < 2 ^ E.w := by omega
  -- setup
  obtain ⟨σ1, c1, d1, hc1, s1F, s1M, s1N, s1TB, s1TC, s1O, s1C1, s1F0, s1Cnt, s1a, s1p, r1⟩ :=
    setup_den gb gc Fm Mm n p W cap f0 T t σ hw1 hF hFw hM hMw hN hnW hA hB hC hT ht hP hpw hW hWw' hpW hcap
      (by omega) hf0 (by omega)
  -- the index lists
  obtain ⟨σ2, c2, d2, hc2, g2L, g2R, g2aL, g2aR, g2fr, g2a, g2p⟩ := glC_den (E := E) zaGL zaGR zaBal Mm b k n σ1 hw1
    (by decide) (by rw [r1 _ (by decide), hM]) hMw (by rw [r1 _ (by decide), hk]) hkw hAk (by rw [s1a, hbal]) hbw
    (by rw [r1 _ (by decide), hN]) hn1 hA
  have lGL := glL_len Mm b n
  have lGR := grL_len Mm b n
  have pGL : 2 ^ (glL Mm b n).length ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) lGL
  have pGR : 2 ^ (grL Mm b n).length ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) lGR
  have r2 : ∀ y, y ∉ glW → y ∉ suL → σ2.reg y = σ.reg y := fun y h1 h2 => (g2fr y h1).trans (r1 y h2)
  have a2 : ∀ a', a' ≠ zaGL → a' ≠ zaGR → σ2.arr a' = σ.arr a' := fun a' h1 h2 => by rw [g2a a' h1 h2, s1a]
  -- the left enumeration
  have e31 := al_movr (E := E) σ2 amL gNL (by rw [g2L]; omega)
  rw [g2L] at e31
  have v32 : (σ2.set amL (glL Mm b n).length).reg atk = k := by
    simp only [St.set_reg]; rw [if_neg (by decide), r2 _ (by decide) (by decide), hk]
  have e32 := al_movr (E := E) (σ2.set amL (glL Mm b n).length) eLev atk (by rw [v32]; exact hkw)
  rw [v32] at e32
  have v33 : ((σ2.set amL (glL Mm b n).length).set eLev k).reg atj = j := by
    simp only [St.set_reg]; rw [if_neg (by decide), if_neg (by decide), r2 _ (by decide) (by decide), hj]
  have e33 := al_movr (E := E) ((σ2.set amL (glL Mm b n).length).set eLev k) eRho atj (by rw [v33]; exact hjw)
  rw [v33] at e33
  set σ3 := ((σ2.set amL (glL Mm b n).length).set eLev k).set eRho j with hσ3
  have r3 : ∀ y, y ≠ amL → y ≠ eLev → y ≠ eRho → σ3.reg y = σ2.reg y := by
    intro y h1 h2 h3; simp [hσ3, h1, h2, h3]
  obtain ⟨σ4, c4, d4, hc4, l4cnt, l4st, l4fr, l4a, l4p⟩ := enC_den (E := E) zaGL zaLX zaLB zaLC zaWb zaWc
    (glL Mm b n) gb gc Fm Mm n k p j W (cap + 1) σ3 hw1 (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [hσ3]) (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega)) hA)
    (fun i hi => by simpa [hσ3] using g2aL i hi) (glL_lt Mm b n)
    (by rw [r3 _ (by decide) (by decide) (by decide), g2fr _ (by decide), s1F]) hFw
    (by rw [r3 _ (by decide) (by decide) (by decide), g2fr _ (by decide), s1M]) hMw
    (by rw [r3 _ (by decide) (by decide) (by decide), g2fr _ (by decide), s1N]) hnW hA
    (fun i hi => by simp only [hσ3, St.set_arr]; rw [a2 _ (by decide) (by decide), hB i hi])
    (fun i hi => by simp only [hσ3, St.set_arr]; rw [a2 _ (by decide) (by decide), hC i hi])
    (by simp [hσ3]) hkw (by simp [hσ3]) hjw
    (by rw [r3 _ (by decide) (by decide) (by decide), g2fr _ (by decide), s1O])
    (by rw [r3 _ (by decide) (by decide) (by decide), r2 _ (by decide) (by decide), hP]) hp hpw hWa hWw
    (by rw [r3 _ (by decide) (by decide) (by decide), g2fr _ (by decide), s1C1]) (by omega) hAc (by omega)
  rw [← hLL] at l4cnt l4st
  have lLL : LL.length ≤ 2 ^ (glL Mm b n).length := by rw [hLL]; exact len_subsL_filter _ _
  have e4 := al_movr (E := E) σ4 zqCL eCnt (by rw [l4cnt]; omega)
  rw [l4cnt] at e4
  set σ5 := σ4.set zqCL LL.length with hσ5
  have dL : den E encL σ2 = (.ok σ5, 2 + (2 + (2 + (c4 + 2)))) := by
    rw [encL, den_seq_ok e31, den_seq_ok e32, den_seq_ok e33, den_seq_ok d4, e4]
  have r5 : ∀ y, y ≠ zqCL → y ∉ enW → y ≠ amL → y ≠ eLev → y ≠ eRho → y ∉ glW → σ5.reg y = σ1.reg y := by
    intro y h1 h2 h3 h4 h5 h6
    simp only [hσ5, St.set_reg]; rw [if_neg h1, l4fr y h2, r3 y h3 h4 h5, g2fr y h6]
  -- the right enumeration
  have v51 : σ5.reg gNR = (grL Mm b n).length := by
    simp only [hσ5, St.set_reg]; rw [if_neg (by decide), l4fr _ (by decide), r3 _ (by decide) (by decide) (by decide),
      g2R]
  have e51 := al_movr (E := E) σ5 amL gNR (by rw [v51]; omega)
  rw [v51] at e51
  set σ6a := σ5.set amL (grL Mm b n).length with hσ6a
  have hHk : ev E σ6a (.bin .sub (.r zqH) (.r atk)) % 2 ^ E.w = h - k := by
    have e1 : σ6a.reg zqH = h := by
      simp only [hσ6a, St.set_reg]; rw [if_neg (by decide), r5 _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), r1 _ (by decide), hH]
    have e2 : σ6a.reg atk = k := by
      simp only [hσ6a, St.set_reg]; rw [if_neg (by decide), r5 _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), r1 _ (by decide), hk]
    simp only [ev]; rw [e1, e2, Nat.mod_eq_of_lt hhw, Nat.mod_eq_of_lt hkw, opv_sub' _ _ _ hkh hhw,
      Nat.mod_eq_of_lt (by omega)]
  have e52 := al_asg (E := E) (x := eLev) (σ := σ6a) rfl hHk
  set σ6b := σ6a.set eLev (h - k) with hσ6b
  have r6b : ∀ y, y ≠ eLev → y ≠ amL → y ≠ zqCL → y ∉ enW → y ≠ eRho → y ∉ glW → σ6b.reg y = σ1.reg y := by
    intro y h1 h2 h3 h4 h5 h6; simp only [hσ6b, hσ6a, St.set_reg]; rw [if_neg h1, if_neg h2, r5 y h3 h4 h2 h1 h5 h6]
  have hρw : ρR < 2 ^ E.w := by rw [hρR]; exact lt_trans (Nat.mod_lt _ hp) hpw
  have hrho : ev E σ6b rhoE % 2 ^ E.w = ρR := by
    rw [ev_rhoE σ6b (T + wR gb Fm Fm n) j p W
      (by rw [r6b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s1TB])
      (by rw [r6b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r1 _ (by decide), hj])
      hjw (by rw [r6b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s1O]) hpW
      (by rw [r6b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r1 _ (by decide), hP])
      hpw, ← hρR]
    exact Nat.mod_eq_of_lt hρw
  have e53 := al_asg (E := E) (x := eRho) (σ := σ6b) rfl hrho
  set σ6 := σ6b.set eRho ρR with hσ6
  have r6 : ∀ y, y ≠ eRho → y ≠ eLev → y ≠ amL → y ≠ zqCL → y ∉ enW → y ∉ glW → σ6.reg y = σ1.reg y := by
    intro y h1 h2 h3 h4 h5 h6; simp only [hσ6, St.set_reg]; rw [if_neg h1, r6b y h2 h3 h4 h5 h1 h6]
  have a6 : ∀ a', a' ≠ zaLX → a' ≠ zaLB → a' ≠ zaLC → σ6.arr a' = σ3.arr a' := by
    intro a' h1 h2 h3; simp only [hσ6, hσ6b, hσ6a, hσ5, St.set_arr]; exact l4a a' h1 h2 h3
  obtain ⟨σ7, c7, d7, hc7, l7cnt, l7st, l7fr, l7a, l7p⟩ := enC_den (E := E) zaGR zaRX zaRB zaRC zaWb zaWc
    (grL Mm b n) gb gc Fm Mm n (h - k) p ρR W (cap + 1) σ6 hw1 (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [hσ6, hσ6b, hσ6a]) (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega)) hA)
    (fun i hi => by rw [a6 _ (by decide) (by decide) (by decide)]; simpa [hσ3] using g2aR i hi) (grL_lt Mm b n)
    (by rw [r6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s1F]) hFw
    (by rw [r6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s1M]) hMw
    (by rw [r6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s1N]) hnW hA
    (fun i hi => by rw [a6 _ (by decide) (by decide) (by decide)]; simp only [hσ3, St.set_arr];
                    rw [a2 _ (by decide) (by decide), hB i hi])
    (fun i hi => by rw [a6 _ (by decide) (by decide) (by decide)]; simp only [hσ3, St.set_arr];
                    rw [a2 _ (by decide) (by decide), hC i hi])
    (by simp [hσ6, hσ6b]) (by omega) (by simp [hσ6]) hρw
    (by rw [r6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s1O])
    (by rw [r6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r1 _ (by decide), hP])
    hp hpw hWa hWw
    (by rw [r6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s1C1]) (by omega) hAc
    (by omega)
  rw [← hRL] at l7cnt l7st
  have lRL : RL.length ≤ 2 ^ (grL Mm b n).length := by rw [hRL]; exact len_subsL_filter _ _
  have e7 := al_movr (E := E) σ7 zqCR eCnt (by rw [l7cnt]; omega)
  rw [l7cnt] at e7
  set σ8 := σ7.set zqCR RL.length with hσ8
  have dR : den E encR σ5 = (.ok σ8, 2 + ((ecost (.bin .sub (.r zqH) (.r atk)) + 1) + ((ecost rhoE + 1) +
      (c7 + 2)))) := by
    rw [encR, den_seq_ok e51, den_seq_ok e52, den_seq_ok e53, den_seq_ok d7, e7]
  have r8 : ∀ y, y ≠ zqCR → y ∉ enW → y ≠ eRho → y ≠ eLev → y ≠ amL → y ≠ zqCL → y ∉ glW →
      σ8.reg y = σ1.reg y := by
    intro y h1 h2 h3 h4 h5 h6 h7; simp only [hσ8, St.set_reg]; rw [if_neg h1, l7fr y h2, r6 y h3 h4 h5 h6 h2 h7]
  have q8CL : σ8.reg zqCL = LL.length := by
    simp only [hσ8, St.set_reg]; rw [if_neg (by decide), l7fr _ (by decide)]; simp [hσ6, hσ6b, hσ6a, hσ5]
  have q8CR : σ8.reg zqCR = RL.length := by simp [hσ8]
  have q8C1 : σ8.reg eCap1 = cap + 1 := by
    rw [r8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s1C1]
  have q8F : σ8.reg asF = f0 := by
    rw [r8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r1 _ (by decide), hf0]
  have a84 : ∀ a', a' ≠ zaRX → a' ≠ zaRB → a' ≠ zaRC → σ8.arr a' = σ4.arr a' := by
    intro a' h1 h2 h3; simp only [hσ8, St.set_arr]; rw [l7a a' h1 h2 h3]; simp [hσ6, hσ6b, hσ6a, hσ5]
  have a87 : σ8.arr = σ7.arr := by simp [hσ8]
  have a8 : ∀ a', a' ≠ zaRX → a' ≠ zaRB → a' ≠ zaRC → a' ≠ zaLX → a' ≠ zaLB → a' ≠ zaLC → a' ≠ zaGL → a' ≠ zaGR →
      σ8.arr a' = σ.arr a' := by
    intro a' h1 h2 h3 h4 h5 h6 h7 h8
    rw [a84 a' h1 h2 h3, l4a a' h4 h5 h6]; simp only [hσ3, St.set_arr]; exact a2 a' h7 h8
  have p8 : σ8.pos = σ.pos := by
    simp only [hσ8, St.set_pos]; rw [l7p]; simp only [hσ6, hσ6b, hσ6a, hσ5, St.set_pos]; rw [l4p]
    simp only [hσ3, St.set_pos]; rw [g2p, s1p]
  have mC : cap < 2 ^ E.w := by omega
  have hFin : ∃ τ cF, den E finC σ8 = (.ok τ, cF) ∧ cF ≤ cap * (83 * cap + 11) + 20 ∧
      (LL.length ≤ cap → RL.length ≤ cap →
        pcntL (fun x => wR gb Fm x n) (fun x => wR gc Fm x n) (T + wR gb Fm Fm n) (t + wR gc Fm Fm n) LL RL ≤ cap →
        τ.reg asF = f0 + (pfndL (fun x => wR gb Fm x n) (fun x => wR gc Fm x n) (T + wR gb Fm Fm n)
          (t + wR gc Fm Fm n) Fm LL RL).length ∧
        ∀ i (hi : i < (pfndL (fun x => wR gb Fm x n) (fun x => wR gc Fm x n) (T + wR gb Fm Fm n)
          (t + wR gc Fm Fm n) Fm LL RL).length), τ.arr zaFnd (f0 + i) = (pfndL (fun x => wR gb Fm x n)
            (fun x => wR gc Fm x n) (T + wR gb Fm Fm n) (t + wR gc Fm Fm n) Fm LL RL)[i]) ∧
      (¬ (LL.length ≤ cap ∧ RL.length ≤ cap ∧
        pcntL (fun x => wR gb Fm x n) (fun x => wR gc Fm x n) (T + wR gb Fm Fm n) (t + wR gc Fm Fm n) LL RL ≤ cap) →
        τ.reg asF = f0) ∧
      (∀ i, i < f0 → τ.arr zaFnd i = σ8.arr zaFnd i) ∧ (∀ a', a' ≠ zaFnd → τ.arr a' = σ8.arr a') ∧
      τ.pos = σ8.pos := by
    have hL8 : σ8.reg zqCL < 2 ^ E.w := by rw [q8CL]; omega
    have hC8 : σ8.reg eCap1 < 2 ^ E.w := by rw [q8C1]; omega
    have hR8 : σ8.reg zqCR < 2 ^ E.w := by rw [q8CR]; omega
    by_cases hLc : LL.length ≤ cap
    swap
    · refine ⟨σ8, 4 + 0, ?_, by omega, fun h _ _ => absurd h hLc, fun _ => q8F, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
      rw [finC, al_ite_rr_f hL8 hC8 (by rw [q8CL, q8C1]; omega), den_skip']
    by_cases hRc : RL.length ≤ cap
    swap
    · refine ⟨σ8, 3 + (4 + 0), ?_, by omega, fun _ h _ => absurd h hRc, fun _ => q8F, fun _ _ => rfl, fun _ _ => rfl,
        rfl⟩
      rw [finC, al_ite_rr_t hL8 hC8 (by rw [q8CL, q8C1]; omega), al_ite_rr_f hR8 hC8 (by rw [q8CR, q8C1]; omega),
        den_skip']
    have e91 := al_movr (E := E) σ8 lpNL zqCL hL8
    rw [q8CL] at e91
    have e92 := al_movr (E := E) (σ8.set lpNL LL.length) lpNR zqCR (by simp only [St.set_reg]; rw [if_neg (by decide)]; exact hR8)
    rw [show (σ8.set lpNL LL.length).reg zqCR = RL.length by simp only [St.set_reg]; rw [if_neg (by decide), q8CR]] at e92
    set σ9 := (σ8.set lpNL LL.length).set lpNR RL.length with hσ9
    have r9 : ∀ y, y ≠ lpNR → y ≠ lpNL → σ9.reg y = σ8.reg y := by intro y h1 h2; simp [hσ9, h1, h2]
    have a98 : σ9.arr = σ8.arr := by simp [hσ9]
    have hmul : LL.length * RL.length ≤ cap * cap := Nat.mul_le_mul hLc hRc
    have vLL : ∀ v ∈ LL, v < 2 ^ E.w := fun v hv =>
      lt_trans (lt_of_mem_subsL_filter (n := n) _ (glL_lt Mm b n) _ v (by rw [hLL] at hv; exact hv)) h2nw
    have vRL : ∀ v ∈ RL, v < 2 ^ E.w := fun v hv =>
      lt_trans (lt_of_mem_subsL_filter (n := n) _ (grL_lt Mm b n) _ v (by rw [hRL] at hv; exact hv)) h2nw
    have rr : ∀ y, y ≠ lpNR → y ≠ lpNL → y ≠ zqCR → y ∉ enW → y ≠ eRho → y ≠ eLev → y ≠ amL → y ≠ zqCL → y ∉ glW →
        σ9.reg y = σ1.reg y := fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 => (r9 y h1 h2).trans (r8 y h3 h4 h5 h6 h7 h8 h9)
    obtain ⟨τP, hcPc, hdP, hcP, hq1, hq2, hq3, hq4, hq5, hq6, hq7⟩ := pairC_den (E := E) zaLX zaLB zaLC zaRX zaRB zaRC zaFnd
      (fun x => wR gb Fm x n) (fun x => wR gc Fm x n) (T + wR gb Fm Fm n) (t + wR gc Fm Fm n) Fm LL RL f0 0 σ9 hw1
      (by decide)
      (by rw [rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), r1 _ (by decide), hF]) hFw
      (fun a ha => by rw [a98, a84 _ (by decide) (by decide) (by decide)]; exact (l4st a ha (by omega)).1) vLL
      (fun a ha => by rw [a98, a84 _ (by decide) (by decide) (by decide)]; exact (l4st a ha (by omega)).2.1)
      (fun a ha => by rw [a98, a84 _ (by decide) (by decide) (by decide)]; exact (l4st a ha (by omega)).2.2)
      (fun a ha => by rw [a98, a87]; exact (l7st a ha (by omega)).1) vRL
      (fun a ha => by rw [a98, a87]; exact (l7st a ha (by omega)).2.1)
      (fun a ha => by rw [a98, a87]; exact (l7st a ha (by omega)).2.2)
      (by simp [hσ9]) (by simp [hσ9]) (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAc)
      (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAc)
      (by rw [rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), s1TB])
      (by rw [rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), s1TC]) hbd hw hTB hTC
      (by rw [rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), s1Cnt])
      (by rw [r9 _ (by decide) (by decide), q8F]) (by omega) (by omega)
      (le_trans (Nat.mul_le_mul_left _ (by omega)) hAf)
    have pcl := pcntL_le (fun x => wR gb Fm x n) (fun x => wR gc Fm x n) (T + wR gb Fm Fm n) (t + wR gc Fm Fm n) RL LL
    have qCap : τP.reg zqCap = cap := by
      rw [hq5 _ (by decide), rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), r1 _ (by decide), hcap]
    have qF0 : τP.reg zqF0 = f0 := by
      rw [hq5 _ (by decide), rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), s1F0]
    have hcm : LL.length * (83 * RL.length + 11) ≤ cap * (83 * cap + 11) := Nat.mul_le_mul hLc (by omega)
    have hCw : τP.reg zqCap < 2 ^ E.w := by rw [qCap]; exact mC
    have hPw : τP.reg lpCnt < 2 ^ E.w := by rw [hq1]; omega
    have hqp : τP.pos = σ8.pos := by rw [hq7]; simp [hσ9]
    have hqa : ∀ a', a' ≠ zaFnd → τP.arr a' = σ8.arr a' := fun a' h => by rw [hq6 a' h, a98]
    have hqf : ∀ i, i < f0 → τP.arr zaFnd i = σ8.arr zaFnd i := fun i h => by rw [hq4 i h, a98]
    by_cases hPc : pcntL (fun x => wR gb Fm x n) (fun x => wR gc Fm x n) (T + wR gb Fm Fm n) (t + wR gc Fm Fm n)
      LL RL ≤ cap
    · refine ⟨τP, 3 + (3 + (2 + (2 + (hcPc + (4 + 0))))), ?_, by linarith, fun _ _ _ => ⟨hq2, hq3⟩,
        fun h => absurd ⟨hLc, hRc, hPc⟩ h, hqf, hqa, hqp⟩
      rw [finC, al_ite_rr_t hL8 hC8 (by rw [q8CL, q8C1]; omega), al_ite_rr_t hR8 hC8 (by rw [q8CR, q8C1]; omega),
        den_seq_ok e91, den_seq_ok e92, den_seq_ok hdP, al_ite_rr_f hCw hPw (by rw [qCap, hq1]; omega), den_skip']
    · have e10 := al_movr (E := E) τP asF zqF0 (by rw [qF0]; omega)
      rw [qF0] at e10
      refine ⟨τP.set asF f0, 3 + (3 + (2 + (2 + (hcPc + (3 + 2))))), ?_, by linarith, fun _ _ h => absurd h hPc,
        fun _ => by simp, fun i h => by simpa using hqf i h, fun a' h => by simpa using hqa a' h, by simpa using hqp⟩
      rw [finC, al_ite_rr_t hL8 hC8 (by rw [q8CL, q8C1]; omega), al_ite_rr_t hR8 hC8 (by rw [q8CR, q8C1]; omega),
        den_seq_ok e91, den_seq_ok e92, den_seq_ok hdP, al_ite_rr_t hCw hPw (by rw [qCap, hq1]; omega), e10]
  obtain ⟨τF, cF, hdFn, hcF, f1, f2, f3, f4, f5⟩ := hFin
  have ec1 : ecost (.bin .sub (.r zqH) (.r atk)) = 3 := rfl
  have ec2 : ecost rhoE = 7 := rfl
  refine ⟨τF, c1 + (c2 + ((2 + (2 + (2 + (c4 + 2)))) + ((2 + ((ecost (.bin .sub (.r zqH) (.r atk)) + 1) +
      ((ecost rhoE + 1) + (c7 + 2)))) + cF))), ?_, ?_, f1, f2, ?_, ?_, ?_⟩
  · rw [outC, den_seq_ok d1, den_seq_ok d2, den_seq_ok dL, den_seq_ok dR, hdFn]
  · rw [ec1, ec2]
    have b4 : 2 ^ (glL Mm b n).length * (30 * (glL Mm b n).length + 63 * n + 73) ≤
        2 ^ (glL Mm b n).length * (93 * n + 73) := Nat.mul_le_mul_left _ (by omega)
    have b7 : 2 ^ (grL Mm b n).length * (30 * (grL Mm b n).length + 63 * n + 73) ≤
        2 ^ (grL Mm b n).length * (93 * n + 73) := Nat.mul_le_mul_left _ (by omega)
    linarith
  · intro i hi; rw [f3 i hi, a8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
  · intro a' ha'
    rw [f4 a' (by omega), a8 a' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  · rw [f5, p8]



theorem outC_nwr (y : ℕ) (hy : y ∈ wr outC) :
    (1300 ≤ y ∧ y ≤ 1314) ∨ y = 1372 ∨ (1380 ≤ y ∧ y ≤ 1408) ∨ (1415 ≤ y ∧ y ≤ 1417) := by
  simp [outC, oSetC, encL, encR, finC, asR, wr, glC, glBody, putC, enC, enBody, enTest, enStore, mzC, mzBody, wtC,
    wtBody, wtFlip, wtCnt, pairC, pOut, pIn, pHit] at hy
  omega

end

theorem length_inn_le_filter (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm x : ℕ) (R : List ℕ) :
    (inn fb fc TB TC Fm x R).length ≤ (R.filter (qP fb fc TB TC x)).length := by
  unfold inn; rw [List.length_map]; exact List.length_filter_le _ _

theorem pfndL_le_pcntL (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm : ℕ) (RL : List ℕ) : ∀ LL : List ℕ,
    (pfndL fb fc TB TC Fm LL RL).length ≤ pcntL fb fc TB TC LL RL
  | [] => by simp [pfndL, pcntL]
  | x :: l => by
    have := pfndL_le_pcntL fb fc TB TC Fm RL l
    have h2 := length_inn_le_filter fb fc TB TC Fm x RL
    simp only [pfndL, pcntL, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at this ⊢; omega

theorem qP_eq {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (F : Finset (Fin n)) :
    qP (fun x => wR (extF (bred c P)) (finsetToMask F) x n) (fun x => wR (extF c) (finsetToMask F) x n)
      (T + wR (extF (bred c P)) (finsetToMask F) (finsetToMask F) n)
      (t + wR (extF c) (finsetToMask F) (finsetToMask F) n) =
      fun x y => cB c P T F x y && !cC c t F x y := by
  funext x y
  simp only [qP, cB, cC, ← wM_eq_wR, wM_self, sub_eq_add_neg]

theorem pcnt_eq {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (F : Finset (Fin n)) (LL RL : List ℕ) :
    pcntL (fun x => wR (extF (bred c P)) (finsetToMask F) x n) (fun x => wR (extF c) (finsetToMask F) x n)
      (T + wR (extF (bred c P)) (finsetToMask F) (finsetToMask F) n)
      (t + wR (extF c) (finsetToMask F) (finsetToMask F) n) LL RL = pairCnt c P t T F LL RL := by
  unfold pcntL pairCnt; rw [qP_eq]

theorem pfnd_eq {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (F : Finset (Fin n)) (LL RL : List ℕ) :
    pfndL (fun x => wR (extF (bred c P)) (finsetToMask F) x n) (fun x => wR (extF c) (finsetToMask F) x n)
      (T + wR (extF (bred c P)) (finsetToMask F) (finsetToMask F) n)
      (t + wR (extF c) (finsetToMask F) (finsetToMask F) n) (finsetToMask F) LL RL = foundL c P t T F LL RL := by
  unfold pfndL foundL inn; rw [qP_eq]

theorem fset_list (n : ℕ) (g : ℕ → ℕ) (lo : ℕ) (l : List ℕ) (hg : ∀ i (hi : i < l.length), g (lo + i) = l[i]) :
    fset n g lo (lo + l.length) = (l.map (maskToFinset n)).toFinset := by
  ext S
  simp only [fset, mem_image, mem_Ico, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    refine ⟨l[i - lo], List.getElem_mem _, ?_⟩
    rw [← hg (i - lo) (by omega)]; congr 2; omega
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨lo + i, ⟨by omega, by omega⟩, by rw [hg i hi]⟩

theorem card_eq_len {s : Finset ℕ} {l : List ℕ} (hnd : l.Nodup) (hs : ∀ x, x ∈ l ↔ x ∈ s) : s.card = l.length := by
  rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext x; rw [List.mem_toFinset, hs]

/-- What the output routine keeps between trials: its inputs. -/
def oKeep {n : ℕ} (E : Env) (m h cap W : ℕ) (c : Fin n → ℤ) (P t T : ℤ) (σ : St) : Prop :=
  σ.reg zqW = W ∧ σ.reg zqCap = cap ∧ σ.reg zqH = h ∧ σ.reg zqT = zenc E.w T ∧ σ.reg zqt = zenc E.w t ∧
    σ.reg afN = n ∧ (∀ i < n, σ.arr zaWb i = zenc E.w (extF (bred c P) i)) ∧
    (∀ i < n, σ.arr zaWc i = zenc E.w (extF c i)) ∧ (∀ k ≤ h, σ.arr zaBal k = bal n m h k)

section
variable {E : Env}

/-- The output routine meets `OSpec` for `outBal`. -/
theorem outC_spec {n : ℕ} (m h cap W L' k' Gm Fmax : ℕ) (c : Fin n → ℤ) (P t T : ℤ)
    (hw : 3 ≤ E.w) (hnw : n < E.w) (h2n : 2 ^ n + 1 < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hhw : h < 2 ^ E.w) (hAh : E.A * (h + 1) ≤ 2 ^ (E.w - 1)) (hPw : 2 ^ (L' + k') < 2 ^ E.w)
    (hWT : |T| + ∑ i, |bred c P i| + 2 ^ (L' + k') ≤ W) (hWw : (2 ^ (L' + k') + 1) * W < 2 ^ E.w)
    (hW3 : W ≤ 2 ^ (E.w - 3)) (hc3 : ∑ i, |c i| ≤ 2 ^ (E.w - 3))
    (hTw : |T| + W < 2 ^ (E.w - 1)) (htw : |t| + ∑ i, |c i| < 2 ^ (E.w - 1))
    (hAc : E.A * (cap + 1) ≤ 2 ^ (E.w - 1))
    (hFm : Fmax + cap * cap + 1 < 2 ^ E.w) (hAF : E.A * (Fmax + cap * cap + 1) ≤ 2 ^ (E.w - 1))
    (hGm : ∀ k ≤ h, 2 ^ (bal n m h k + m) ≤ Gm ∧ 2 ^ (n - m - bal n m h k + m) ≤ Gm) :
    OSpec E n m h L' k' outC zaFnd (outBal m h cap c P t T)
      (2 * (Gm * (93 * n + 73)) + cap * (83 * cap + 11) + 106 * n + 200) cap Fmax
      (oKeep E m h cap W c P t T) := by
  rintro ⟨M, F, k, p', j'⟩ σ hd hK hT hFx
  simp only [DOk] at hd
  obtain ⟨hMc, hkh, hp1, hp2, hjp⟩ := hd
  simp only [TrOut] at hT
  obtain ⟨-, tM, tF, tk, tp, tj⟩ := hT
  obtain ⟨kW, kCap, kH, kT, kt, kN, kB, kC, kBal⟩ := hK
  have h2nw : 2 ^ n < 2 ^ E.w := by omega
  have hpw : p' < 2 ^ E.w := by omega
  have hp : 0 < p' := by omega
  have hBs : ∑ i, |bred c P i| ≤ W := by have := abs_nonneg T; linarith
  have hWa : ∀ x, |wR (extF (bred c P)) (finsetToMask F) x n| ≤ (W : ℤ) := fun x => by
    rw [← wM_eq_wR]; exact (abs_wM_le F _ x).trans hBs
  have hWw' : (p' + 1) * W < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hWw
  have hbd : ∀ x, |wR (extF (bred c P)) (finsetToMask F) x n| ≤ 2 ^ (E.w - 3) ∧
      |wR (extF c) (finsetToMask F) x n| ≤ 2 ^ (E.w - 3) := fun x => by
    refine ⟨(hWa x).trans (by exact_mod_cast hW3), ?_⟩
    rw [← wM_eq_wR]; exact (abs_wM_le F _ x).trans hc3
  have eB : wR (extF (bred c P)) (finsetToMask F) (finsetToMask F) n = -∑ i ∈ F, bred c P i := by
    rw [← wM_eq_wR, wM_self]
  have eC : wR (extF c) (finsetToMask F) (finsetToMask F) n = -∑ i ∈ F, c i := by rw [← wM_eq_wR, wM_self]
  have sB := abs_sumF_le F (bred c P)
  have sC := abs_sumF_le F c
  have hTB : |T + wR (extF (bred c P)) (finsetToMask F) (finsetToMask F) n| < 2 ^ (E.w - 1) := by
    rw [eB]; calc _ ≤ |T| + |-∑ i ∈ F, bred c P i| := abs_add_le _ _
      _ < _ := by rw [abs_neg]; linarith
  have hTC : |t + wR (extF c) (finsetToMask F) (finsetToMask F) n| < 2 ^ (E.w - 1) := by
    rw [eC]; calc _ ≤ |t| + |-∑ i ∈ F, c i| := abs_add_le _ _
      _ < _ := by rw [abs_neg]; linarith
  have hbw : bal n m h k < 2 ^ E.w := by have := bal_le n m h k; have := @Nat.lt_two_pow_self n; omega
  have hfw : σ.reg asF + cap * cap + cap + 1 < 2 ^ E.w := by linarith
  have hAf : E.A * (σ.reg asF + cap * cap + cap + 1) ≤ 2 ^ (E.w - 1) :=
    le_trans (Nat.mul_le_mul_left _ (by linarith)) hAF
  set Fm := finsetToMask F with hFm'
  set Mm := finsetToMask M with hMm'
  set b := bal n m h k with hb
  set LL := (subsL (glL Mm b n)).filter (enP (extF (bred c P)) Fm Mm n k p' (j' : ℤ)) with hLL
  set ρR := zenc E.w (T + wR (extF (bred c P)) Fm Fm n - j' + (p' * W : ℕ)) % p' with hρR
  set RL := (subsL (grL Mm b n)).filter (enP (extF (bred c P)) Fm Mm n (h - k) p' (ρR : ℤ)) with hRL
  obtain ⟨τ, cc, hden, hcost, hgood, hbad, hpre, harr, hpos⟩ := outC_den (E := E) (extF (bred c P)) (extF c) Fm Mm n k
    p' j' W cap h b (σ.reg asF) T t LL RL ρR σ hw hnw h2n tF (lt_trans (finsetToMask_lt F) h2nw) tM
    (lt_trans (finsetToMask_lt M) h2nw) kN hA tk hkh hhw hAh kH tp hp hpw tj hjp kB kC (kBal k hkh) hbw kT kt kW hWa
    hWw' hbd hTB hTC kCap hAc rfl hfw hAf hLL hρR hRL
  -- the math side
  have hLd : Disjoint (balSel n m h M k) M := disjoint_of_subset_left (balSel_sub n m h M k) disjoint_compl_left
  have hRd : Disjoint (Rset (balSel n m h) M k) M := disjoint_of_subset_left sdiff_subset disjoint_compl_left
  have hLs : ∀ x, x ∈ LL ↔ x ∈ maskL c P F (balSel n m h M k) M k p' j' :=
    mem_enum c P F M _ hLd _ (glL_lt _ _ _) (gset_glL m h M k) k p' j'
  have hρ : ((ρR : ℕ) : ℤ) = (T - ∑ i ∈ F, bred c P i - j') % (p' : ℤ) := by
    have hab : |T + wR (extF (bred c P)) Fm Fm n - j'| ≤ (W : ℤ) := by
      rw [eB]
      have hj' : ((j' : ℕ) : ℤ) ≤ 2 ^ (L' + k') := by exact_mod_cast (by omega : j' ≤ 2 ^ (L' + k'))
      have hj0 : (0 : ℤ) ≤ j' := by positivity
      calc |T + -∑ i ∈ F, bred c P i - j'| ≤ |T + -∑ i ∈ F, bred c P i| + |(j' : ℤ)| := abs_sub _ _
        _ ≤ |T| + |-∑ i ∈ F, bred c P i| + |(j' : ℤ)| := by linarith [abs_add_le T (-∑ i ∈ F, bred c P i)]
        _ ≤ W := by rw [abs_neg, abs_of_nonneg hj0]; push_cast at hWT; linarith
    have rv := (res_val E.w _ W p' hp hab hWw').1
    rw [hρR, Int.natCast_mod, rv, Int.add_mul_emod_self_left, eB, sub_eq_add_neg T]
  have hRs : ∀ y, y ∈ RL ↔ y ∈ maskL c P F (Rset (balSel n m h) M k) M (h - k) p'
      ((T - ∑ i ∈ F, bred c P i - j') % (p' : ℤ)) := by
    intro y; rw [← hρ]; exact mem_enum c P F M _ hRd _ (grL_lt _ _ _) (gset_grL m h M k) (h - k) p' ρR y
  have hLnd : LL.Nodup := enum_nodup (n := n) _ (glL_lt _ _ _) (glL_nodup _ _ _) _
  have hRnd : RL.Nodup := enum_nodup (n := n) _ (grL_lt _ _ _) (grL_nodup _ _ _) _
  have cL := card_eq_len hLnd hLs
  have cR := card_eq_len hRnd hRs
  have cP : (pairsM c P t T F (balSel n m h M k) (Rset (balSel n m h) M k) M k (h - k) p' j').card =
      pcntL (fun x => wR (extF (bred c P)) Fm x n) (fun x => wR (extF c) Fm x n) (T + wR (extF (bred c P)) Fm Fm n)
        (t + wR (extF c) Fm Fm n) LL RL := by
    rw [pcnt_eq, pairCnt_eq c P t T F _ _ M k (h - k) p' j' LL RL hLnd hRnd hLs hRs]
  have cF : foundM c P t T F (balSel n m h M k) (Rset (balSel n m h) M k) M k (h - k) p' j' =
      ((pfndL (fun x => wR (extF (bred c P)) Fm x n) (fun x => wR (extF c) Fm x n) (T + wR (extF (bred c P)) Fm Fm n)
        (t + wR (extF c) Fm Fm n) Fm LL RL).map (maskToFinset n)).toFinset := by
    rw [pfnd_eq, foundL_eq c P t T F _ _ M k (h - k) p' j' LL RL hLs hRs]
  have ho : outBal m h cap c P t T (M, F, k, p', j') = if (cap < LL.length ∨ cap < RL.length ∨
      cap < pcntL (fun x => wR (extF (bred c P)) Fm x n) (fun x => wR (extF c) Fm x n)
        (T + wR (extF (bred c P)) Fm Fm n) (t + wR (extF c) Fm Fm n) LL RL) then .fail else
      .found ((pfndL (fun x => wR (extF (bred c P)) Fm x n) (fun x => wR (extF c) Fm x n)
        (T + wR (extF (bred c P)) Fm Fm n) (t + wR (extF c) Fm Fm n) Fm LL RL).map (maskToFinset n)).toFinset := by
    rw [outBal, outG_eq_outM c P t T (balSel n m h) h cap (fun M k => balSel_sub n m h M k)]
    unfold outM; simp only; rw [cL, cR, cP, cF]
  have pl := pfndL_le_pcntL (fun x => wR (extF (bred c P)) Fm x n) (fun x => wR (extF c) Fm x n)
    (T + wR (extF (bred c P)) Fm Fm n) (t + wR (extF c) Fm Fm n) Fm RL LL
  have fr : ∀ y, ¬ ((1300 ≤ y ∧ y ≤ 1314) ∨ y = 1372 ∨ (1380 ≤ y ∧ y ≤ 1408) ∨ (1415 ≤ y ∧ y ≤ 1417)) →
      τ.reg y = σ.reg y := fun y hy => den_frame (E := E) outC σ τ (by rw [hden]) y (fun h' => hy (outC_nwr y h'))
  have gL := length_glL m h M hMc k
  have gR := length_grL m h M hMc k
  refine ⟨τ, cc, hden, ?_, hpos, ?_, outG_ne_yes c P t T (balSel n m h) h cap _, ?_, ?_, hpre, ?_, ?_, ?_⟩
  · have g1 := (hGm k hkh).1
    have g2 := (hGm k hkh).2
    rw [gL] at hcost; rw [gR] at hcost
    have m1 : 2 ^ (b + m) * (93 * n + 73) ≤ Gm * (93 * n + 73) := Nat.mul_le_mul_right _ g1
    have m2 : 2 ^ (n - m - b + m) * (93 * n + 73) ≤ Gm * (93 * n + 73) := Nat.mul_le_mul_right _ g2
    linarith
  · refine ⟨by rw [fr _ (by omega), kW], by rw [fr _ (by omega), kCap], by rw [fr _ (by omega), kH],
      by rw [fr _ (by omega), kT], by rw [fr _ (by omega), kt], by rw [fr _ (by omega), kN],
      fun i hi => by rw [harr _ (by omega), kB i hi], fun i hi => by rw [harr _ (by omega), kC i hi],
      fun k' hk' => by rw [harr _ (by omega), kBal k' hk']⟩
  · by_cases hg : LL.length ≤ cap ∧ RL.length ≤ cap ∧ pcntL (fun x => wR (extF (bred c P)) Fm x n)
        (fun x => wR (extF c) Fm x n) (T + wR (extF (bred c P)) Fm Fm n) (t + wR (extF c) Fm Fm n) LL RL ≤ cap
    · rw [(hgood hg.1 hg.2.1 hg.2.2).1]; omega
    · rw [hbad hg]
  · by_cases hg : LL.length ≤ cap ∧ RL.length ≤ cap ∧ pcntL (fun x => wR (extF (bred c P)) Fm x n)
        (fun x => wR (extF c) Fm x n) (T + wR (extF (bred c P)) Fm Fm n) (t + wR (extF c) Fm Fm n) LL RL ≤ cap
    · rw [(hgood hg.1 hg.2.1 hg.2.2).1]; omega
    · rw [hbad hg]; omega
  · intro S hS
    rw [ho] at hS
    split_ifs at hS with hc
    simp only [TOut.found.injEq] at hS
    have hg : LL.length ≤ cap ∧ RL.length ≤ cap ∧ pcntL (fun x => wR (extF (bred c P)) Fm x n)
        (fun x => wR (extF c) Fm x n) (T + wR (extF (bred c P)) Fm Fm n) (t + wR (extF c) Fm Fm n) LL RL ≤ cap := by
      omega
    obtain ⟨g1, g2⟩ := hgood hg.1 hg.2.1 hg.2.2
    rw [← hS, g1, fset_list n (τ.arr zaFnd) (σ.reg asF) _ g2]
  · intro hf
    rw [ho] at hf
    split_ifs at hf with hc
    · exact hbad (by omega)
  · intro y hy
    simp only [trIn, List.mem_cons, List.not_mem_nil, or_false] at hy
    exact fr y (by omega)

end

theorem zq_nwr (aE y : ℕ) (h1 : 1410 ≤ y) (h2 : y ≤ 1414) : y ∉ wr (trialC aE) := by
  intro h; have := trialC_wr aE y h; simp only [pickW, uW, List.mem_cons, List.not_mem_nil, or_false] at this
  omega

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
/-- The whole alias stage with the concrete output `outBal` on the machine: `N` trials, each followed by the
output routine `outC`; the tape position and the stage's result are those of `stage … (outBal …)`, the found
sets being the masks `aFnd[0 … asF)`. -/
theorem stage_outC {n : ℕ} (aE : ℕ) (haE : aE < 1450) (m h cap W L' k' Gm Fmax : ℕ) (c : Fin n → ℤ) (P t T : ℤ)
    (K Lc R N : ℕ) (σ : St)
    (hw : 3 ≤ E.w) (hnw : n < E.w) (hmn : m ≤ n) (h2n : 2 ^ n + 1 < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hAh : E.A * (h + 1) ≤ 2 ^ (E.w - 1)) (hPw : 2 ^ (L' + k') < 2 ^ E.w)
    (hWT : |T| + ∑ i, |bred c P i| + 2 ^ (L' + k') ≤ W) (hWw : (2 ^ (L' + k') + 1) * W < 2 ^ E.w)
    (hW3 : W ≤ 2 ^ (E.w - 3)) (hc3 : ∑ i, |c i| ≤ 2 ^ (E.w - 3))
    (hTw : |T| + W < 2 ^ (E.w - 1)) (htw : |t| + ∑ i, |c i| < 2 ^ (E.w - 1))
    (hAc : E.A * (cap + 1) ≤ 2 ^ (E.w - 1))
    (hFm : Fmax + cap * cap + 1 < 2 ^ E.w) (hAF : E.A * (Fmax + cap * cap + 1) ≤ 2 ^ (E.w - 1))
    (hGm : ∀ k ≤ h, 2 ^ (bal n m h k + m) ≤ Gm ∧ 2 ^ (n - m - bal n m h k + m) ≤ Gm)
    (hKw : K < 2 ^ E.w) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (hN : σ.reg apN = n) (hK : σ.reg apK = K) (hm : σ.reg apm = m) (hH : σ.reg atH1 = h + 1)
    (hLc : σ.reg atLc = Lc) (hqA : σ.reg aqA = 2 ^ L') (hqB : σ.reg aqB = 2 ^ (L' + k')) (hqR : σ.reg aqR = R)
    (hhw : h + 1 < 2 ^ E.w) (hLcw : Lc < 2 ^ E.w) (hbh : bitsFor (h + 1) ≤ Lc + 1) (hbhw : bitsFor (h + 1) < E.w)
    (hL1 : 1 ≤ L') (hLk : L' + k' ≤ Lc + 1) (hLkw : L' + k' < E.w) (hBw : 2 ^ (L' + k') + 2 < 2 ^ E.w)
    (hRw : (R + 2) * (R + 2) < 2 ^ E.w) (hRB : 2 ^ (L' + k') < (R + 2) * (R + 2))
    (hNr : σ.reg asN = N) (hNw : N < 2 ^ E.w) (hcapF : N * cap ≤ Fmax) (hK0 : oKeep E m h cap W c P t T σ) :
    ∃ τ c', den E (stageC aE outC) σ = (.ok τ, c') ∧
      c' ≤ N * ((m * (50 * n + 23 * K + 203) + 40 * n + 2 * (15 * Lc + 23 * K + 40) + K * (40 * R + 63) + 200) +
        (2 * (Gm * (93 * n + 73)) + cap * (83 * cap + 11) + 106 * n + 200) + 7) + 10 ∧
      τ.pos = (runP (stage (w := E.w) n m h L' k' K N (outBal m h cap c P t T)) ρw σ.pos).2 ∧
      (runP (stage (w := E.w) n m h L' k' K N (outBal m h cap c P t T)) ρw σ.pos).1 =
        .found (fset n (τ.arr zaFnd) 0 (τ.reg asF)) ∧
      τ.reg asT = 2 ∧ oKeep E m h cap W c P t T τ ∧ (∀ y ∈ trIn, τ.reg y = σ.reg y) := by
  have hO := outC_spec (E := E) m h cap W L' k' Gm Fmax c P t T hw hnw h2n hA (by omega) hAh hPw hWT hWw hW3 hc3
    hTw htw hAc hFm hAF hGm
  refine stageC_den ρw hρ aE zaFnd outC (outBal m h cap c P t T) _ cap Fmax (oKeep E m h cap W c P t T) m h L' k'
    hO (by omega) ?_ ?_ K Lc R N σ (by omega) hnw hmn hKw hA hρw hN hK hm hK0.2.2.2.2.2.1 hH hLc hqA hqB hqR hhw hLcw
    hbh hbhw hL1 hLk hLkw hBw hRw hRB hNr hNw hcapF hK0
  · intro σ' τ' hK' hr ha
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hK'
    refine ⟨by rw [hr _ (zq_nwr aE _ (by omega) (by omega)), k1], by rw [hr _ (zq_nwr aE _ (by omega) (by omega)), k2],
      by rw [hr _ (zq_nwr aE _ (by omega) (by omega)), k3], by rw [hr _ (zq_nwr aE _ (by omega) (by omega)), k4],
      by rw [hr _ (zq_nwr aE _ (by omega) (by omega)), k5],
      by rw [hr _ (trIn_nwr aE _ (by simp [trIn])), k6],
      fun i hi => by rw [ha _ (by omega), k7 i hi], fun i hi => by rw [ha _ (by omega), k8 i hi],
      fun k hk => by rw [ha _ (by omega), k9 k hk]⟩
  · intro σ' v hK'
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hK'
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [St.set_reg, St.set_arr] <;> first | (rw [if_neg (by decide)]; assumption) | assumption

end

end SS.Fast.Impl.HL
