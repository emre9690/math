import Submission.Fast.HL.MainBrN
import Submission.Fast.HL.SuAll
import Submission.Fast.HL.WfMain
import Submission.Fast.HL.BrTop
import Submission.Fast.HL.AlFastSpec
import Submission.Fast.Numbers.TimeNk

/-!
# The main branch on the machine

`mbS := comp iniC ; mainS 2200 … 2206 (blkC (suCode 2200 2206) suJ tgO (suTg outFA))`.
`mb_main`: from any machine state that the input reader leaves (`BrPost`, the `hs` shape of `br_main`), for
`2^100 ≤ n` and every input, `mbS` halts with the verdict of `fullRun (par n) (mb_e n) …` within
`iniCost n + tmMainG tmTgNk nkR0 n` steps.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det SS.Fast.Numbers BigOSpeedrun.SubsetSum

namespace SS.Fast.Impl.HL

open SS.Fast.Impl

/-- `SuIn` only reads registers below the temporaries and the arrays. -/
theorem mb_suIn {E : Env} {n q d s : ℕ} {e : Fin n ≃ Co q d s} {k : SuK} {Nv cs : ℕ} {m τ : St}
    (h : SuIn E e k Nv cs τ) (hA : Agree m τ) : SuIn E e k Nv cs m := by
  obtain ⟨ha, -, hr⟩ := hA
  have R : ∀ y, y < 3000 → m.reg y = τ.reg y := fun y hy => hr y (by unfold isT tB; omega)
  exact {
    tF := fun i hi => by rw [ha]; exact h.tF i hi
    tG := fun i hi => by rw [ha]; exact h.tG i hi
    tD := fun i hi => by rw [ha]; exact h.tD i hi
    tA := fun i hi => by rw [ha]; exact h.tA i hi
    tE := fun i hi => by rw [ha]; exact h.tE i hi
    tab := fun i hi => by rw [ha]; exact h.tab i hi
    fix := h.fix.of (R _ (by decide)) (R _ (by decide)) (R _ (by decide)) (R _ (by decide))
    xq := (R _ (by decide)).trans h.xq
    xd := (R _ (by decide)).trans h.xd
    xnn := (R _ (by decide)).trans h.xnn
    xcl := (R _ (by decide)).trans h.xcl
    xvn := (R _ (by decide)).trans h.xvn
    xmr := (R _ (by decide)).trans h.xmr
    xmk := (R _ (by decide)).trans h.xmk
    xn := (R _ (by decide)).trans h.xn
    xk := (R _ (by decide)).trans h.xk
    xlc := (R _ (by decide)).trans h.xlc
    xmm := (R _ (by decide)).trans h.xmm
    xcd := (R _ (by decide)).trans h.xcd
    nc := (R _ (by decide)).trans h.nc
    nl := (R _ (by decide)).trans h.nl
    np := (R _ (by decide)).trans h.np
    br := (R _ (by decide)).trans h.br
    kr := (R _ (by decide)).trans h.kr
    o_cap := (R _ (by decide)).trans h.o_cap
    o_H := (R _ (by decide)).trans h.o_H
    o_T := lt_of_eq_of_lt (R _ (by decide)) h.o_T
    o_t := lt_of_eq_of_lt (R _ (by decide)) h.o_t
    o_N := (R _ (by decide)).trans h.o_N
    o_bal := fun i hi => by rw [ha]; exact h.o_bal i hi
    p_N := (R _ (by decide)).trans h.p_N
    p_K := (R _ (by decide)).trans h.p_K
    p_m := (R _ (by decide)).trans h.p_m
    p_H := (R _ (by decide)).trans h.p_H
    p_Lc := (R _ (by decide)).trans h.p_Lc
    sA := (R _ (by decide)).trans h.sA
    sB := (R _ (by decide)).trans h.sB
    sR := (R _ (by decide)).trans h.sR
    sW1 := (R _ (by decide)).trans h.sW1
    sW2 := (R _ (by decide)).trans h.sW2
    sCw := (R _ (by decide)).trans h.sCw
    sCs := (R _ (by decide)).trans h.sCs
    v_F := (R _ (by decide)).trans h.v_F
    v_Q := (R _ (by decide)).trans h.v_Q
    v_L := (R _ (by decide)).trans h.v_L
    v_B := (R _ (by decide)).trans h.v_B
    v_N := (R _ (by decide)).trans h.v_N
    v_n := (R _ (by decide)).trans h.v_n
    v_Mk := (R _ (by decide)).trans h.v_Mk
    v_Nn := (R _ (by decide)).trans h.v_Nn }

section
variable {n : ℕ}

/-- The setup record that `iniC` leaves is the main algorithm's record with the window `iniW2`. -/
theorem mb_kEq (n t S : ℕ) : iniK n t S (nkHB n) (nkFmax n) = nkKW n (iniW2 n t S) := by
  simp only [iniK, nkKW, nkF, nkL, nkLc, nkR, iniRa, iniLk, par_Lp, par_kp]

theorem mb_dq (n : ℕ) : iniD n = (par n).d ∧ n / iniD n = (par n).q :=
  ⟨((par_d n).trans (iniD_dN n)).symm, by rw [par_q, iniD_dN]⟩

/-- The word-size facts of the init routine. -/
theorem mb_fit (hn : 2 ^ 100 ≤ n) (E : Env) (hw : 4 * n + 7 ≤ E.w) (hA : E.A ≤ 2 ^ 12) (t S : ℕ)
    (hW : iniW2 n t S < 2 ^ E.w) : IniFit E n t S := by
  have hlog := nk_logn n hn
  have hnn := nk_self n
  have hd := nk_d n hn
  have hqd := qd_le n
  obtain ⟨e1, e2⟩ := mb_dq n
  refine ⟨by omega, Nat.pow_lt_pow_right (by norm_num) (by omega), ?_, ?_, ?_, ?_, ?_, ?_, hW⟩
  · exact nk_pw (nk_pow_le 6 (nk_log n)) (by omega)
  · exact nk_pwA hA (show n + 512 ≤ 2 ^ (n + 1) by rw [pow_succ]; omega) (by omega)
  · rw [e1]; exact nk_pw (nk_M3 n hn) (by omega)
  · rw [e2, e1]; exact nk_pw (nk_nPat n hn) (by omega)
  · rw [e2, e1]; exact nk_pw (nk_nLI n hn) (by omega)
  · rw [e2, e1]; unfold Rmax; rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)


theorem mb_hCL (hn : 2 ^ 100 ≤ n) {w : ℕ} (hw : 4 * n + 7 ≤ w) : (par n).capL < 2 ^ w :=
  nk_pw (nk_capL n hn) (by omega)

end

section
variable {n : ℕ}

/-- The output routine's spec at the record `nkKW n W2`. -/
theorem mb_hO (hn : 2 ^ 100 ≤ n) (b : ℕ) (E : Env) (hw : 4 * n + 4 * b + 4 ≤ E.w) (hA1 : 1 ≤ E.A)
    (hA : E.A ≤ 2 ^ 12) (W2 : ℕ) (a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i ∧ a i < 2 ^ b) (tS : ℤ)
    (htS : 0 ≤ tS ∧ tS < 2 ^ b) (hW2a : 2 ^ ((par n).L' + (par n).k') ≤ W2)
    (hW2c : ∀ u : Fin n → Fin ((par n).Nv + 1), ∑ i, |cOf (par n).Nv a u i| ≤ W2)
    (hW2 : W2 ≤ 2 ^ (5004 * n / 10000 + n / 1000 + b + n / 1000 + 5)) :
    ∀ u P (_ : NeZero P), P ∈ primeSet (par n).L0 (par n).k0 → ∀ j ≤ n * (par n).Nv, ∀ r < n,
      OSpec E n (nkKW n W2).m (nkKW n W2).h (nkKW n W2).L' (nkKW n W2).k' outFA zaFnd
        (outBal (nkKW n W2).m (nkKW n W2).h (nkKW n W2).cap (cOf (par n).Nv a u) P (tOf n (par n).Nv tS j)
          (tOf n (par n).Nv tS j % P + r * P))
        (tmCoutZ nkZ n) (nkKW n W2).cap (nkKW n W2).Fmax
        (oKeep E (nkKW n W2).m (nkKW n W2).h (nkKW n W2).cap (P * (nkKW n W2).W1 + (nkKW n W2).W2)
          (cOf (par n).Nv a u) P (tOf n (par n).Nv tS j) (tOf n (par n).Nv tS j % P + r * P)) := by
  intro u P hP0 hP j hj r hr
  have hw' : 4 * n + 4 ≤ E.w := by omega
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := nk_outFA_plain hn hw' hA
  have hPb := nk_P n hn hP
  have hPpos : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hC := nk_Cw n hn b
  have hc := nk_cOf (b := b) a u ha
  have hsc : ∑ i, |cOf (par n).Nv a u i| ≤ (n : ℤ) * (((n * (par n).Nv + 1) * 2 ^ b : ℕ) : ℤ) := by
    calc ∑ i, |cOf (par n).Nv a u i| ≤ ∑ _i : Fin n, (((n * (par n).Nv + 1) * 2 ^ b : ℕ) : ℤ) :=
          sum_le_sum fun i _ => hc i
      _ = _ := by simp
  have hsc' : ∑ i, |cOf (par n).Nv a u i| ≤ ((n * ((n * (par n).Nv + 1) * 2 ^ b) : ℕ) : ℤ) := by
    push_cast at hsc ⊢; exact hsc
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := mb_outFA_W hn b hw hPb hC (cOf (par n).Nv a u)
    (tOf n (par n).Nv tS j) (tOf n (par n).Nv tS j % P + r * P) hsc' (fun i => nk_bred _ hPpos i)
    (nk_T _ hPpos hr) (nk_tOf tS j htS hj) hW2a (hW2c u) hW2
  have hZ := nk_hZ n (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hn)
  exact outFA_spec (par n).m (par n).h (par n).cap (P * (2 * n) + W2) (par n).L' (par n).k' (nkZ n) (nkFmax n)
    (cOf (par n).Nv a u) P (tOf n (par n).Nv tS j) (tOf n (par n).Nv tS j % P + r * P)
    hA1 p1 p2 p3 p4 p5 p6 p7 (by exact_mod_cast w1) w2 w3 (by exact_mod_cast w4) (by exact_mod_cast w5) w6 p8 w7
    p9 p10 hZ p11 p12 p13

end

section
variable {n : ℕ}

/-- The window `iniW2` bounds the checksum weights. -/
theorem mb_W2c (t : ℕ) (a : Fin n → ℤ) (aN : ℕ → ℕ) (hinN : ∀ i : Fin n, a i = (aN i : ℤ))
    (u : Fin n → Fin ((par n).Nv + 1)) :
    ∑ i, |cOf (par n).Nv a u i| ≤ ((iniW2 n t (∑ j ∈ range n, aN j) : ℕ) : ℤ) := by
  have hNv : (par n).Nv = 30 * n := par_Nv n
  have e1 : ∀ i, |cOf (par n).Nv a u i| = cOf (par n).Nv a u i := fun i =>
    abs_of_nonneg (by unfold cOf Cw; rw [hinN]; positivity)
  simp only [e1]
  have hu : ∀ i, ((u i : ℕ) : ℤ) ≤ (par n).Nv := fun i => by exact_mod_cast Nat.lt_succ_iff.mp (u i).isLt
  have hsa : ∑ i, a i = ((∑ j ∈ range n, aN j : ℕ) : ℤ) := by
    rw [Finset.sum_congr rfl (fun i _ => hinN i)]; push_cast
    exact Fin.sum_univ_eq_sum_range (fun j => (aN j : ℤ)) n
  have hsu : ∑ i, ((u i : ℕ) : ℤ) ≤ n * (par n).Nv := by
    calc ∑ i, ((u i : ℕ) : ℤ) ≤ ∑ _i : Fin n, ((par n).Nv : ℤ) := sum_le_sum fun i _ => hu i
      _ = _ := by simp
  have e2 : ∑ i, cOf (par n).Nv a u i = Cw n (par n).Nv * ∑ i, a i + ∑ i, ((u i : ℕ) : ℤ) := by
    unfold cOf; rw [sum_add_distrib, mul_sum]
  rw [e2, hsa]
  unfold iniW2 Cw
  generalize ∑ i, ((u i : ℕ) : ℤ) = U at hsu ⊢
  rw [hNv] at hsu ⊢
  push_cast
  have h0 : (0 : ℤ) ≤ 2 ^ iniLk n := by positivity
  have h1 : (0 : ℤ) ≤ ∑ j ∈ range n, (aN j : ℤ) := sum_nonneg fun _ _ => by positivity
  have h2 : (0 : ℤ) ≤ t := by positivity
  have h3 : (0 : ℤ) ≤ n * (30 * n) := by positivity
  push_cast at hsu
  nlinarith [mul_nonneg (add_nonneg h3 zero_le_one) (add_nonneg h2 zero_le_two)]

theorem mb_W2le (hn : 2 ^ 100 ≤ n) (b t S : ℕ) (hS : S < n * 2 ^ b) (ht : t < 2 ^ b) :
    iniW2 n t S ≤ 2 ^ (n / 500 + b + 2) := by
  have hlog := nk_logn n hn
  exact nk_mono (mb_iniW2 hn b t S hS ht) (by omega)

/-- `SuNP` at the record that `iniC` leaves. -/
theorem mb_hNP (hn : 2 ^ 100 ≤ n) (b t S : ℕ) (hS : S < n * 2 ^ b) (ht : t < 2 ^ b) (E : Env)
    (hw : 4 * n + 4 * b + 4 ≤ E.w) (hb5 : 5 * n ≤ 12 * b) (hA1 : 1 ≤ E.A) (hA : E.A ≤ 2 ^ 12)
    (hρ : ∀ p, E.ρ p < 2 ^ E.w) (a : Fin n → ℤ) :
    ∀ u P (hP : NeZero P), P ∈ primeSet (par n).L0 (par n).k0 →
      @SuNP E P hP n _ _ _ (mb_e n) (nkKW n (iniW2 n t S)) (cOf (par n).Nv a u) := fun u P _ hPm =>
  nk_SuNPW n hn b _ (mb_W2le hn b t S hS ht) E hw hA1 hA hPm (mb_e n) (mb_lay n) _ hρ
    (mb_vZ hn _ E hw hb5 hPm _ _)

end

/-- The main program: the init routine, then the main search. -/
def mbS : Stmt :=
  .seq (comp iniC) (mainS 2200 2201 2202 2203 2204 2205 2206 (blkC (suCode 2200 2206) suJ tgO (suTg outFA)))

section
variable {n : ℕ}

/-- The record the machine runs with, for the inputs `aN` and the target `t`. -/
def mbK (n t : ℕ) (aN : ℕ → ℕ) : SuK := nkKW n (iniW2 n t (∑ j ∈ range n, aN j))

/-- The output of the carry stages. -/
noncomputable def mbOutA (n t : ℕ) (aN : ℕ → ℕ) (a : Fin n → ℤ) :
    (Fin n → Fin ((par n).Nv + 1)) → ℕ → ℕ → ℕ → Draw n → TOut n :=
  fun u P j r => outBal (mbK n t aN).m (mbK n t aN).h (mbK n t aN).cap (cOf (par n).Nv a u) P
    (tOf n (par n).Nv t j) (tOf n (par n).Nv t j % P + r * P)

/-- **The main branch on the machine**, for any environment of the bridge's shape. -/
theorem mb_mainE (hn : 2 ^ 100 ≤ n) (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)
    (hT : TLay E) (hEA : E.A = 2300) (hES : bB ≤ E.S) (b : ℕ) (hw : 4 * n + 4 * b + 7 ≤ E.w) (hb5 : 5 * n ≤ 12 * b)
    (aN : ℕ → ℕ) (a : Fin n → ℤ) (hinN : ∀ i : Fin n, a i = (aN i : ℤ)) (t : ℕ)
    (haN : ∀ i < n, aN i < 2 ^ b) (ht : t < 2 ^ b) (m : St)
    (m0 : m.reg 0 = 0) (m1 : m.reg 1 = 1) (mrn : m.reg 2000 = n) (mrt : m.reg 2005 = t)
    (mha : ∀ j < n, m.arr 2200 j = aN j) (mpos : m.pos = 0) :
    Hl E mbS m
      (runP (fullRun (w := E.w) (par n) (mb_e n) a (prelimOut n aN t (par n).cap0)
        (spOutC (par n) (mb_e n) (nkF n) (nkL n) a t) (mbOutA n t aN a) (fun P => decR P)) ρw 0).1
      (iniCost n + tmMainG tmTgNk nkR0 n) := by
  have hlog := nk_logn n hn
  have hA4 : E.A ≤ 2 ^ 12 := by rw [hEA]; norm_num
  have hA1 : 1 ≤ E.A := by rw [hEA]; norm_num
  have hA23 : 2300 ≤ E.A := by rw [hEA]
  set S := ∑ j ∈ range n, aN j with hSdef
  set W2 := iniW2 n t S with hW2def
  have hcs0 : (n * (par n).Nv + 1) * t ≤ (n * (par n).Nv + 1) * (2 ^ b - 1) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨c1, c2, c3, -, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20⟩ :=
    nk_sp_plain n hn b (w := E.w) (by omega) hA4 _ hcs0 aN haN
  have hWb := mb_iniW2 hn b t S c5 ht
  have hWw : W2 < 2 ^ E.w := nk_pw hWb (by omega)
  have F := mb_fit hn E (by omega) hA4 t S hWw
  obtain ⟨τ', c, hden, hc, post⟩ := ini_den (E := E) m n t aN (nkHB n) (nkFmax n) mrn mrt mha F
    (mb_hCL hn (by omega)) hA23 (by omega)
    (nk_pwA hA4 (le_trans (show 8 * n / 5 + 2 ≤ 2 * n by omega) (nk_self _)) (by omega))
  have hwfI : WFc E iniC := iniC_wf hA23 hES
  obtain ⟨m', hok, hag⟩ := den_Ok hT hwfI m0 m1 hden
  have R : ∀ y, y < 3000 → m'.reg y = τ'.reg y := fun y hy => hag.2.2 y (by unfold isT tB; omega)
  have hpos : m'.pos = 0 := by rw [hag.2.1, post.i_pos, mpos]
  have hIn0 := post.su (mb_e n)
  rw [← par_Nv, mb_kEq] at hIn0
  have hIn : SuIn E (mb_e n) (mbK n t aN) (par n).Nv ((n * (par n).Nv + 1) * t) m' := mb_suIn hIn0 hag
  have hS' : bB ≤ E.S := hES
  have hW2a : 2 ^ ((par n).L' + (par n).k') ≤ W2 := by
    rw [hW2def]; unfold iniW2 iniLk; rw [par_Lp, par_kp]; exact Nat.le_add_left _ _
  have hW2b : W2 ≤ 2 ^ (5004 * n / 10000 + n / 1000 + b + n / 1000 + 5) := nk_mono hWb (by omega)
  have ha : ∀ i, 0 ≤ a i ∧ a i < 2 ^ b := fun i => by
    rw [hinN]; exact ⟨by positivity, by exact_mod_cast haN i i.isLt⟩
  have htS : (0 : ℤ) ≤ t ∧ (t : ℤ) < 2 ^ b := ⟨by positivity, by exact_mod_cast ht⟩
  have hρw : ∀ p, E.ρ p < 2 ^ E.w := fun p => by rw [← hρ]; exact (ρw p).isLt
  have hO := mb_hO hn b E (by omega) hA1 hA4 W2 a ha t htS hW2a (fun u => mb_W2c t a aN hinN u) hW2b
  have hNP := mb_hNP hn b t S c5 ht E (by omega) hb5 hA1 hA4 hρw a
  have Hm := sp_main (E := E) ρw hρ hT (mb_e n) (mbK n t aN) (par n).Nv a aN (t : ℤ)
    ((n * (par n).Nv + 1) * t) (by unfold Cw; push_cast; ring) c1 2200 2201 2202 2203 2204 2205 2206
    (par n).cap0 (S + 1) t (par n).Kp (par n).Lv (par n).Kv outFA (mbOutA n t aN a) (tmCoutZ nkZ n)
    (spBody E.w (par n) (mb_e n) (mbK n t aN) a t (mbOutA n t aN a))
    (fun u P hP => spBody_ne (par n) (mb_e n) (mbK n t aN) a t (mbOutA n t aN a) u P hP)
    (par n).L0 (par n).k0 (nkR0 n) (par n).K0 m' (wf_blk hA23 hS') hO wf_outFA_wr wf_outFA_sa hIn hinN hNP
    wf_arrs.1 wf_arrs.2.1 c2 c3 hWw
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.lt_succ_self _) (by omega) c7 c8 c9 c10 c11
    (by rw [R 0 (by norm_num), post.i_r0, m0]) (by rw [R 1 (by norm_num), post.i_r1, m1])
    ((R _ (by norm_num)).trans post.i_eN) ((R _ (by norm_num)).trans post.i_kN)
    ((R _ (by norm_num)).trans (post.i_uK.trans (par_Kp n).symm))
    ((R _ (by norm_num)).trans (post.i_eCap.trans (par_cap0 n).symm))
    ((R _ (by norm_num)).trans post.i_eM) ((R _ (by norm_num)).trans post.i_xT)
    (fun j hj => by rw [hag.1]; exact post.i_hin j hj)
    c12 c13 c14
    ((R _ (by norm_num)).trans (post.i_VM.trans (by rw [par_Nv])))
    ((R _ (by norm_num)).trans (post.i_VL.trans (par_Lv n).symm))
    ((R _ (by norm_num)).trans (post.i_VK.trans (par_Kv n).symm))
    ((R _ (by norm_num)).trans post.i_Vn)
    c15 c16 c17 c18 c19 c20 hρw
    ((R _ (by norm_num)).trans (post.i_tA.trans (by rw [par_L0])))
    ((R _ (by norm_num)).trans (post.i_tB.trans (by rw [par_L0, par_k0])))
    ((R _ (by norm_num)).trans (post.i_tR.trans (by unfold iniR0 nkR0; rw [par_L0, par_k0])))
    ((R _ (by norm_num)).trans (post.i_tK.trans (par_K0 n).symm))
    ((R _ (by norm_num)).trans (post.i_tN.trans (by rw [par_Nv])))
  rw [hpos] at Hm
  rw [sp_fullRun (par n) (mb_e n) (nkF n) (nkL n) n (nkLc n) (nkHB n) (2 * n) W2 n (nkR n) (nkFmax n)]
  have hok' : Ok E (comp iniC) m m' (iniCost n) := by
    obtain ⟨c', hc', hb⟩ := hok; exact ⟨c', by omega, hb⟩
  exact Hl.seq_ok hok' (Hm : Hl E _ m' _ (tmMainG tmTgNk nkR0 n))

end

section
variable {n : ℕ}

/-- The inputs as a function on `ℕ`. -/
def mbaN (x : Instance n) : ℕ → ℕ := fun j => if h : j < n then x.a ⟨j, h⟩ else 0

/-- The inputs as integers. -/
def mba (x : Instance n) : Fin n → ℤ := fun i => (x.a i : ℤ)

/-- **The main branch on the machine, from the state the input reader leaves** (the `hs` of `br_main` with
`aIn = 2200`, `s = mbS`): for `2^100 ≤ n` and every input, `mbS` halts with the verdict of `fullRun` within
`iniCost n + tmMainG tmTgNk nkR0 n` steps. -/
theorem mb_main (x : Instance n) (hn : 2 ^ 100 ≤ n) (hbig : 5 * n ≤ 12 * x.bits) (ρ : ℕ → BitVec (wordLength n x.bits)) :
    ∀ τ m, BrPost x 2200 (brσ (brMi x)) τ → Agree m τ → m.reg 0 = 0 → m.reg 1 = 1 →
      Hl (brE (wordLength n x.bits) (brMi x) ρ) mbS m
        (runP (fullRun (w := wordLength n x.bits) (par n) (mb_e n) (mba x)
          (prelimOut n (mbaN x) x.t (par n).cap0)
          (spOutC (par n) (mb_e n) (nkF n) (nkL n) (mba x) x.t) (mbOutA n x.t (mbaN x) (mba x))
          (fun P => decR P)) ρ 0).1
        (iniCost n + tmMainG tmTgNk nkR0 n) := by
  intro τ m hp hag m0 m1
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hwl := nk_wl n x.bits (by omega)
  have hb : x.maxValue < 2 ^ x.bits := Nat.lt_log2_self
  have haB : ∀ i, x.a i < 2 ^ x.bits := fun i =>
    lt_of_le_of_lt ((br_foldl_max _ _).2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) hb
  have htB : x.t < 2 ^ x.bits := lt_of_le_of_lt (br_foldl_max _ _).1 hb
  have R : ∀ y, y < 3000 → m.reg y = τ.reg y := fun y hy => hag.2.2 y (by unfold isT tB; omega)
  have mrn : m.reg 2000 = n := by
    rw [R 2000 (by norm_num), hp.reg 2000 (by decide) (by decide) (by decide)]
    exact (br_out (br_sz x hn2)).rn
  have mrt : m.reg 2005 = x.t := by rw [R 2005 (by norm_num)]; exact hp.t
  have mha : ∀ j < n, m.arr 2200 j = mbaN x j := fun j hj => by
    rw [hag.1, hp.arr j hj]; simp [mbaN, hj]
  have mpos : m.pos = 0 := by rw [hag.2.1, hp.pos]
  have hinN : ∀ i : Fin n, mba x i = (mbaN x i : ℤ) := fun i => by simp [mba, mbaN, i.isLt]
  have haN : ∀ i < n, mbaN x i < 2 ^ x.bits := fun i hi => by simp only [mbaN, hi, ↓reduceDIte]; exact haB _
  have hES : bB ≤ (brE (wordLength n x.bits) (brMi x) ρ).S := by
    show bB ≤ brS; rw [brS_eq, bB_eq]; omega
  exact mb_mainE hn (brE (wordLength n x.bits) (brMi x) ρ) ρ (fun _ => rfl) br_tlay brA_eq hES x.bits hwl hbig
    (mbaN x) (mba x) hinN x.t haN htB m m0 m1 mrn mrt mha mpos

/-- The main program is well formed. -/
theorem mb_wf {E : Env} (hA : 2300 ≤ E.A) (hS : bB ≤ E.S) (hT : TLay E) : WF E mbS :=
  ⟨comp_wf hT _ (iniC_wf hA hS), wf_mainS hA hS hT⟩

end

end SS.Fast.Impl.HL
