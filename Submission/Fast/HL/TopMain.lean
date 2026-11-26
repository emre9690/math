import Submission.Fast.HL.TopBlk
import Submission.Fast.Impl.PrelimCode
import Submission.Fast.Impl.Vec

/-!
# The whole algorithm on the structured machine

`mainS`: the preliminary search (`prelimCode`, which halts with its answer when it has one); else load the
vector constants (`tvSet`), draw the tie vector into array `au` (`vecCode`), halt `false` if that fails, and
otherwise run the compiled block `blkC` (prime, setup, all targets, verdict).  `main_code`: `mainS` halts with
the result of `mainRun`, within an explicit number of steps.  Registers 1803–1806.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "tpVM" => (1803 : ℕ)
scoped notation "tpVL" => (1804 : ℕ)
scoped notation "tpVK" => (1805 : ℕ)
scoped notation "tpn" => (1806 : ℕ)

def tvSet : Stmt := .seq (mov uM tpVM) (.seq (mov uL tpVL) (.seq (mov uK tpVK) (mov vN tpn)))

def mainS (aIn ag a0S a0T a1S a1T au : ℕ) (blk : Cm) : Stmt :=
  .seq (prelimCode aIn ag a0S a0T a1S a1T) (.seq tvSet (.seq (vecCode au) (.ite uOK 1 (.halt false) (comp blk))))

/-- Registers the machine-level part may change before the block. -/
def tmW : List ℕ := prelimR ++ vecR ++ [uM, uL, uK, vN]

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

theorem runP_mainRun (n Kp Nv Lv Kv L0 k0 K0 : ℕ) (pOut : Finset (Fin n) → Option Bool)
    (body : (Fin n → Fin (Nv + 1)) → ℕ → Prog (BitVec E.w) Bool) (r : ℕ) :
    runP (mainRun n Kp Nv Lv Kv L0 k0 K0 pOut body) ρw r =
      runP ((runP (prelimRun (w := E.w) n Kp pOut) ρw r).1.elim
        (Prog.bind (drawVec Nv Lv Kv n) fun ou => ou.elim (ret false) fun u =>
          Prog.bind (primeDraw L0 k0 K0) fun oP => oP.elim (ret false) fun P => body u P) ret) ρw
        (runP (prelimRun (w := E.w) n Kp pOut) ρw r).2 := by
  unfold mainRun; rw [runP_bind]

include hρ in
/-- **The whole algorithm on the machine.** -/
theorem main_code {n Nv : ℕ} (hT0 : TLay E) (aIn ag a0S a0T a1S a1T au : ℕ) (cap M t Kp Lv Kv : ℕ) (a : ℕ → ℕ)
    (su : Cm) (qJ qV Ct Cs : ℕ) (tg : Cm)
    (Pre : (Fin n → Fin (Nv + 1)) → ℕ → St → Prop)
    (trun : (Fin n → Fin (Nv + 1)) → ℕ → ℕ → Prog (BitVec E.w) Bool)
    (body : (Fin n → Fin (Nv + 1)) → ℕ → Prog (BitVec E.w) Bool)
    (hbody : ∀ u P, P ≠ 0 → body u P = allRun Nv n (trun u P))
    (L0 k0 R K0 : ℕ) (σ : St)
    (hWF : WFc E (blkC su qJ qV tg))
    -- the setup
    (hSu : ∀ u P τ, P ∈ primeSet L0 k0 → (∀ i : Fin n, τ.arr au i = (u i).val) → τ.reg tpP = P →
      (∀ y, y ∉ tpW → y ∉ tmW → τ.reg y = σ.reg y) → (∀ b, b ∉ [ag, a0S, a0T, a1S, a1T, au] → τ.arr b = σ.arr b) →
      ∃ τ' c, den E su τ = (.ok τ', c) ∧ c ≤ Cs ∧ τ'.pos = τ.pos ∧ Pre u P τ')
    (hsuN : tpN ∉ wr su)
    -- the per-target routine
    (hT : ∀ u P, P ∈ primeSet L0 k0 → ∀ j σ, Pre u P σ → σ.reg qJ = j → j ≤ n * Nv → ∃ τ c, den E tg σ = (.ok τ, c) ∧
      c ≤ Ct ∧ τ.pos = (runP (trun u P j) ρw σ.pos).2 ∧
      τ.reg qV = (if (runP (trun u P j) ρw σ.pos).1 then 1 else 0) ∧ Pre u P τ ∧ τ.reg qJ = j)
    (hPs : ∀ u P σ y v, (y = tpJ ∨ y = tpV ∨ y = qJ) → Pre u P σ → Pre u P (σ.set y v))
    (hJ : tpJ ∉ wr tg) (hNn : tpN ∉ wr tg) (hV : tpV ∉ wr tg)
    (hjJ : qJ ≠ tpJ) (hjN : qJ ≠ tpN) (hjV : qJ ≠ tpV)
    -- the preliminary search
    (d01 : a0S ≠ a0T) (d02 : a0S ≠ a1S) (d03 : a0S ≠ a1T) (d12 : a0T ≠ a1S) (d13 : a0T ≠ a1T) (d23 : a1S ≠ a1T)
    (dg0 : ag ≠ a0S) (dg1 : ag ≠ a0T) (dg2 : ag ≠ a1S) (dg3 : ag ≠ a1T)
    (di0 : aIn ≠ a0S) (di1 : aIn ≠ a0T) (di2 : aIn ≠ a1S) (di3 : aIn ≠ a1T) (dig : aIn ≠ ag)
    (hTM : ∑ j ∈ Finset.range n, a j < M) (hMw : 2 * M < 2 ^ E.w) (hcw : 2 * cap + 2 < 2 ^ E.w)
    (hcA : E.A * (2 * cap + 2) ≤ 2 ^ (E.w - 1)) (hnA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hKp : Kp < 2 ^ E.w) (hn4 : 4 * n + 4 < 2 ^ E.w)
    (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hN : σ.reg eN = n) (hkN : σ.reg kN = n) (hK' : σ.reg uK = Kp)
    (hCap : σ.reg eCap = cap) (hM : σ.reg eM = M) (hxT : σ.reg xT = t) (hin : ∀ j < n, σ.arr aIn j = a j)
    -- the tie vector
    (hKv : Kv < 2 ^ E.w) (hNv : Nv + 1 < 2 ^ E.w) (hLv : 2 ^ Lv < 2 ^ E.w)
    (hVM : σ.reg tpVM = Nv + 1) (hVL : σ.reg tpVL = Lv) (hVK : σ.reg tpVK = Kv) (hVn : σ.reg tpn = n)
    -- the prime and the target count
    (hw : 1 ≤ E.w) (hNw : n * Nv + 1 < 2 ^ E.w) (hKw : K0 < 2 ^ E.w) (hBw : 2 ^ (L0 + k0) + 2 < 2 ^ E.w)
    (hRw : (R + 2) * (R + 2) < 2 ^ E.w) (hRB : 2 ^ (L0 + k0) < (R + 2) * (R + 2)) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (hA : σ.reg tpA = 2 ^ L0) (hB : σ.reg tpB = 2 ^ (L0 + k0)) (hR : σ.reg tpR = R) (hK : σ.reg tpK0 = K0)
    (htN : σ.reg tpN = n * Nv + 1) :
    Hl E (mainS aIn ag a0S a0T a1S a1T au (blkC su qJ qV tg)) σ
      (runP (mainRun n Kp Nv Lv Kv L0 k0 K0 (prelimOut n a t cap) body) ρw σ.pos).1
      ((17 * n + 10 * Kp + 40) * (n / 2) + 6 * n + 10 + ((58 * cap + 27) * n * 2 + 36 * cap + 42) + 4 +
        ((10 * Kv + 13) * n + 5) + 2 + (K0 * (40 * R + 63) + Cs + (n * Nv + 1) * (Ct + 9) + 40)) := by
  have hpc := prelim_code E ρw hρ aIn ag a0S a0T a1S a1T n cap M t Kp a d01 d02 d03 d12 d13 d23 dg0 dg1 dg2 dg3 di0
    di1 di2 di3 dig hTM hMw hcw hcA hnA hKp hn4 σ h0 h1 hN hkN hK' hCap hM hxT hin
  rw [runP_mainRun]
  revert hpc
  generalize runP (prelimRun (w := E.w) n Kp (prelimOut n a t cap)) ρw σ.pos = pr
  obtain ⟨o, r⟩ := pr
  cases o with
  | some b =>
    intro hpc
    exact Hl.mono (Hl.seq_halt (E := E) hpc) (by omega)
  | none =>
    rintro ⟨σ1, hok1, hp1, hf1⟩
    simp only [Option.elim]
    have g1 : ∀ y, y ∉ prelimR → σ1.reg y = σ.reg y := hf1.2
    have n0 : (0 : ℕ) ∉ prelimR := by decide
    have n1 : (1 : ℕ) ∉ prelimR := by decide
    -- the vector constants
    set σ2 := (((σ1.set uM (Nv + 1)).set uL Lv).set uK Kv).set vN n with hσ2
    have hw1 : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
    have hLvw : Lv < 2 ^ E.w := lt_of_lt_of_le (Nat.lt_two_pow_self) hLv.le
    have hok2 : Ok E tvSet σ1 σ2 4 := by
      have e0 : σ1.reg 0 = 0 := by rw [g1 0 n0, h0]
      refine Ok.seq (Ok.op' E (σ' := σ1.set uM (Nv + 1)) ?_) (Ok.seq (Ok.op' E (σ' := (σ1.set uM (Nv + 1)).set uL Lv) ?_)
        (Ok.seq (Ok.op' E (σ' := ((σ1.set uM (Nv + 1)).set uL Lv).set uK Kv) ?_) (Ok.op' E ?_)))
      · rw [g1 tpVM (by decide), hVM, e0, opv_add (show Nv + 1 + 0 < 2 ^ E.w by omega)]
      · simp only [St.set_reg, show tpVL ≠ uM by decide, show (0 : ℕ) ≠ uM by decide, ite_false]
        rw [g1 tpVL (by decide), hVL, e0, opv_add (show Lv + 0 < 2 ^ E.w by omega)]; simp
      · simp only [St.set_reg, show tpVK ≠ uM by decide, show (0 : ℕ) ≠ uM by decide,
          show tpVK ≠ uL by decide, show (0 : ℕ) ≠ uL by decide, ite_false]
        rw [g1 tpVK (by decide), hVK, e0, opv_add (show Kv + 0 < 2 ^ E.w by omega)]; simp
      · simp only [St.set_reg, show tpn ≠ uM by decide, show (0 : ℕ) ≠ uM by decide,
          show tpn ≠ uL by decide, show (0 : ℕ) ≠ uL by decide, show tpn ≠ uK by decide,
          show (0 : ℕ) ≠ uK by decide, ite_false]
        rw [g1 tpn (by decide), hVn, e0, opv_add (show n + 0 < 2 ^ E.w by omega), hσ2]; simp
    have e20 : σ2.reg 0 = 0 := by simp [hσ2]; rw [g1 0 n0, h0]
    have e21 : σ2.reg 1 = 1 := by simp [hσ2]; rw [g1 1 n1, h1]
    obtain ⟨σ3, hok3, hp3, hov3, hf3⟩ := vec_code E ρw hρ au Nv Lv Kv n hKv hNv hLv (by omega) hnA σ2 e20 e21
      (by simp [hσ2]) (by simp [hσ2]) (by simp [hσ2]) (by simp [hσ2])
    have hp2 : σ2.pos = r := by simp [hσ2, hp1]
    rw [hp2] at hp3 hov3
    rw [runP_bind]
    -- frames of the state after the vector, relative to `σ`
    have gR : ∀ y, y ∉ tmW → σ3.reg y = σ.reg y := fun y hy => by
      have a1 : y ∉ prelimR := fun h => hy (by simp [tmW, h])
      have a2 : y ∉ vecR := fun h => hy (by simp [tmW, h])
      have a3 : y ≠ uM := fun h => hy (by simp [tmW, h])
      have a4 : y ≠ uL := fun h => hy (by simp [tmW, h])
      have a5 : y ≠ uK := fun h => hy (by simp [tmW, h])
      have a6 : y ≠ vN := fun h => hy (by simp [tmW, h])
      rw [hf3.2 y a2]; simp [hσ2, a3, a4, a5, a6]; exact g1 y a1
    have gA : ∀ b, b ∉ [ag, a0S, a0T, a1S, a1T, au] → σ3.arr b = σ.arr b := fun b hb => by
      rw [hf3.1 b (fun h => hb (by simp at h; simp [h]))]
      simp only [hσ2, St.set_arr]
      exact hf1.1 b (fun h => hb (by simp at h; rcases h with h | h | h | h | h <;> simp [h]))
    have e30 : σ3.reg 0 = 0 := by rw [gR 0 (by decide), h0]
    have e31 : σ3.reg 1 = 1 := by rw [gR 1 (by decide), h1]
    revert hov3
    rcases hou : (runP (drawVec (w := E.w) Nv Lv Kv n) ρw r).1 with _ | u
    · intro hov3
      have hu : σ3.reg uOK = 0 := hov3
      simp only [Option.elim, runP_ret]
      refine Hl.mono (Hl.seq_ok hok1 (Hl.seq_ok hok2 (Hl.seq_ok hok3 (Hl.iteT (by rw [hu, e31]; omega) (Hl.halt _ _))))) ?_
      omega
    · intro hov3
      obtain ⟨hu, hau⟩ := hov3
      simp only [Option.elim]
      obtain ⟨c, hd, hc⟩ := blk_den ρw hρ su qJ qV Ct Cs tg u Pre trun body (hbody u) L0 k0 R K0 σ3
        (fun P τ hPm hτP hτr hτa => hSu u P τ hPm (fun i => by rw [hτa, ← hau i]; simp) hτP
          (fun y hy1 hy2 => by rw [hτr y hy1, gR y hy2]) (fun b hb => by rw [hτa, gA b hb]))
        hsuN (hT u) (hPs u) hJ hNn hV hjJ hjN hjV hw hNw hKw hBw hRw hRB hρw
        (by rw [gR _ (by decide), hA]) (by rw [gR _ (by decide), hB]) (by rw [gR _ (by decide), hR])
        (by rw [gR _ (by decide), hK]) (by rw [gR _ (by decide), htN])
      have hHl := den_Hl hT0 hWF e30 e31 hd
      rw [hp3] at hHl
      refine Hl.mono (Hl.seq_ok hok1 (Hl.seq_ok hok2 (Hl.seq_ok hok3 (Hl.iteF (by rw [hu, e31]; omega) hHl)))) ?_
      omega

end

end SS.Fast.Impl.HL
