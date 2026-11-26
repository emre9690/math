import Submission.Fast.HL.IniTg
import Submission.Fast.HL.SuAll
import Submission.Fast.HL.WfB

/-!
# The init routine `iniC`

Starting from the state the input reader leaves (`reg 2000 = n`, `reg 2005 = t`, `arr 2200 j = a j`),
`iniC` sets up the tables and registers that `sp_main` (`SuIn` and the register hypotheses of
`main_code`) expects, for the parameters `par n`. Scratch registers and arrays are in `2200 ‥ 2299`.
-/

open Finset SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The `SuK` for `par n`; `HB` and `Fmax` are left free. -/
def iniK (n t S HB Fmax : ℕ) : SuK :=
  spK (SS.Fast.Numbers.par n) (8 * n / 5) (8 * n / 5) n (2 * n + 1) HB (2 * n) (iniW2 n t S) n (iniRa n) Fmax

/-- The init routine. -/
def iniC : Cm := .seq iniPreC (.seq (tabsC 6 7 8 4 5) (.seq (iniAsgL iniL) (tabC 9 10)))

/-- Its cost bound. -/
def iniCost (n : ℕ) : ℕ :=
  iniPreCost n + tabsCost + iniCostL iniL + (8 * n / 5 * (33 * (8 * n / 5) + 110) + 60)

/-- What `iniC` establishes. -/
structure IniPost (E : Env) (n t : ℕ) (aN : ℕ → ℕ) (HB Fmax : ℕ) (σ τ : St) : Prop where
  su : ∀ e : Fin n ≃ Co (SS.Fast.Numbers.par n).q (SS.Fast.Numbers.par n).d (SS.Fast.Numbers.par n).s,
    SuIn E e (iniK n t (∑ j ∈ Finset.range n, aN j) HB Fmax) (30 * n) ((n * (30 * n) + 1) * t) τ
  i_r0 : τ.reg 0 = σ.reg 0
  i_r1 : τ.reg 1 = σ.reg 1
  i_rn : τ.reg 2000 = n
  i_rt : τ.reg 2005 = t
  i_eN : τ.reg 132 = n
  i_kN : τ.reg 100 = n
  i_uK : τ.reg 72 = n
  i_eCap : τ.reg 134 = 2 ^ (n - n / 2 - n / 111)
  i_eM : τ.reg 135 = (∑ j ∈ Finset.range n, aN j) + 1
  i_xT : τ.reg 126 = t
  i_VM : τ.reg 1803 = 30 * n + 1
  i_VL : τ.reg 1804 = Nat.log2 (30 * n) + 1
  i_VK : τ.reg 1805 = n
  i_Vn : τ.reg 1806 = n
  i_tA : τ.reg 1807 = 2 ^ (5003 * n / 10000 + 1)
  i_tB : τ.reg 1808 = 2 ^ (5003 * n / 10000 + 1 + (Nat.log2 n + 3))
  i_tR : τ.reg 1809 = iniR0 n
  i_tK : τ.reg 1810 = n ^ 2
  i_tN : τ.reg 1801 = n * (30 * n) + 1
  i_hin : ∀ j < n, τ.arr 2200 j = aN j
  i_arr : ∀ b, b ∉ [4, 5, 6, 7, 8, 9, 10, 1452, 2250] → τ.arr b = σ.arr b
  i_reg : ∀ y, y ∉ wr iniC → τ.reg y = σ.reg y
  i_pos : τ.pos = σ.pos

theorem iniD_dN (n : ℕ) : SS.Fast.Numbers.dN n = iniD n := rfl

section
variable (n t S HB Fmax : ℕ)
theorem iniK_F : (iniK n t S HB Fmax).F = 8 * n / 5 := by simp only [iniK, spK]
theorem iniK_L : (iniK n t S HB Fmax).L = 8 * n / 5 := by simp only [iniK, spK]
theorem iniK_N : (iniK n t S HB Fmax).N = 2 ^ (4873 * n / 10000 + 1) := by
  simp only [iniK, spK, SS.Fast.Numbers.par_Nc]
theorem iniK_MM : (iniK n t S HB Fmax).MM = 2 ^ (2 * n) := by simp only [iniK, spK, SS.Fast.Numbers.par_MM]
theorem iniK_K : (iniK n t S HB Fmax).K = n := by simp only [iniK, spK, SS.Fast.Numbers.par_Kc]
theorem iniK_Kb : (iniK n t S HB Fmax).Kb = n := by simp only [iniK, spK]
theorem iniK_Lc : (iniK n t S HB Fmax).Lc = 2 * n + 1 := by simp only [iniK, spK]
theorem iniK_CL : (iniK n t S HB Fmax).CL = (SS.Fast.Numbers.par n).capL := by simp only [iniK, spK]
theorem iniK_CD : (iniK n t S HB Fmax).CD = (SS.Fast.Numbers.par n).capD := by simp only [iniK, spK]
theorem iniK_m : (iniK n t S HB Fmax).m = 2 * (n / 2000) := by simp only [iniK, spK, SS.Fast.Numbers.par_m]
theorem iniK_h : (iniK n t S HB Fmax).h = n / 2000 := by simp only [iniK, spK, SS.Fast.Numbers.par_h]
theorem iniK_cap : (iniK n t S HB Fmax).cap = 2 ^ (4999 * n / 10000 + 1) := by
  simp only [iniK, spK, SS.Fast.Numbers.par_cap]
theorem iniK_W1 : (iniK n t S HB Fmax).W1 = 2 * n := by simp only [iniK, spK]
theorem iniK_W2 : (iniK n t S HB Fmax).W2 = iniW2 n t S := by simp only [iniK, spK]
theorem iniK_Lp : (iniK n t S HB Fmax).L' = 47 * (2 * (n / 2000)) / 100 := by
  simp only [iniK, spK, SS.Fast.Numbers.par_Lp]
theorem iniK_kp : (iniK n t S HB Fmax).k' = Nat.log2 n + 3 := by simp only [iniK, spK, SS.Fast.Numbers.par_kp]
theorem iniK_Ka : (iniK n t S HB Fmax).Ka = n ^ 2 := by simp only [iniK, spK, SS.Fast.Numbers.par_Ka]
theorem iniK_Lc2 : (iniK n t S HB Fmax).Lc2 = n := by simp only [iniK, spK]
theorem iniK_R : (iniK n t S HB Fmax).R = iniRa n := by simp only [iniK, spK]
theorem iniK_Ntr : (iniK n t S HB Fmax).Ntr = n ^ 6 := by simp only [iniK, spK, SS.Fast.Numbers.par_Ntr]
theorem iniK_HB : (iniK n t S HB Fmax).HB = HB := by simp only [iniK, spK]
theorem iniK_Fmax : (iniK n t S HB Fmax).Fmax = Fmax := by simp only [iniK, spK]
end

theorem ini_lg2 {n : ℕ} (h : 64 ≤ n) : 2 * Nat.log2 n + 27 ≤ n := by
  have h6 : 6 ≤ Nat.log2 n := (ini_lg h).1
  have hp := Nat.log2_self_le (n := n) (by omega)
  have key : ∀ k, 6 ≤ k → 2 * k + 27 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  have := key _ h6
  omega

theorem ini_wr_pre : ∀ x ∈ iniPreW, x ∈ wr iniC := by decide +kernel
theorem ini_wr_L : ∀ x ∈ iniL.map Prod.fst, x ∈ wr iniC := by decide +kernel
theorem ini_wr_T : ∀ x ∈ wr (tabC 9 10), x ∈ wr iniC := by decide +kernel
theorem ini_L_T : ∀ x ∈ iniL.map Prod.fst, x ∉ wr (tabC 9 10) := by decide +kernel
theorem ini_pre_T : ∀ x ∈ ([2000, 2005, 0, 1] : List ℕ), x ∉ wr (tabC 9 10) ∧ x ∉ iniL.map Prod.fst ∧
    x ∉ iniPreW := by decide +kernel

theorem iniC_wfB : wfcB 2300 iniC = true := by decide +kernel

theorem iniC_wf {E : Env} (hA : 2300 ≤ E.A) (hS : bB ≤ E.S) : WFc E iniC := wfcB_ok hA hS _ iniC_wfB

section
variable {E : Env}

theorem ini_den (σ : St) (n t : ℕ) (aN : ℕ → ℕ) (HB Fmax : ℕ) (hn : σ.reg 2000 = n) (ht : σ.reg 2005 = t)
    (ha : ∀ j < n, σ.arr 2200 j = aN j) (F : IniFit E n t (∑ j ∈ Finset.range n, aN j))
    (hCL : (SS.Fast.Numbers.par n).capL < 2 ^ E.w) (hA : 2300 ≤ E.A)
    (hwF : 2 * (8 * n / 5) + 6 ≤ E.w) (hAL : E.A * (8 * n / 5 + 2) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E iniC σ = (.ok τ, c) ∧ c ≤ iniCost n ∧ IniPost E n t aN HB Fmax σ τ := by
  set S := ∑ j ∈ Finset.range n, aN j with hS
  have hn64 := F.n64
  have hw2 : 2 * n < E.w := (Nat.pow_lt_pow_iff_right (by norm_num)).1 F.MM
  have hlg := ini_lg2 hn64
  have hA0 : 0 < E.A := by omega
  -- the first part
  obtain ⟨τ1, c1, d1, k1, X⟩ := iniPreC_den σ n t aN hn ht ha F
  -- the pattern tables
  obtain ⟨τ2, d2, T2, a2, r2, p2⟩ := tabsC_den E 6 7 8 4 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) τ1
    (le_trans (Nat.mul_le_mul_left _ (by omega)) F.A) (by omega)
  -- the register block
  obtain ⟨d3, G⟩ := iniTg_den τ2 n t S F hCL (by rw [r2]; exact X.rn) (by rw [r2]; exact X.rt)
    (by rw [r2]; exact X.lg) (by rw [r2]; exact X.n30) (by rw [r2]; exact X.lv) (by rw [r2]; exact X.sa)
    (by rw [r2]; exact X.d) (by rw [r2]; exact X.q) (by rw [r2]; exact X.np) (by rw [r2]; exact X.m)
    (by rw [r2]; exact X.h) (by rw [r2]; exact X.h1)
  set τ3 := iniSetL E τ2 τ2 iniL with hτ3
  -- the sine table
  obtain ⟨τ4, c4, d4, k4, TP, a4, r4, p4⟩ := tabC_den E τ3 9 10 (8 * n / 5) (8 * n / 5) (by decide)
    hA0 hAL (by omega) (by omega) G.t_fF G.t_fQ G.t_fL
  refine ⟨τ4, c1 + (tabsCost + (iniCostL iniL + c4)), ?_, ?_, ?_⟩
  · simp only [iniC]; rw [den_seq d1 (den_seq d2 (den_seq d3 d4))]
  · unfold iniCost; omega
  -- frames
  have K4 : ∀ x ∈ iniL.map Prod.fst, τ4.reg x = τ3.reg x := fun x hx => r4 x (ini_L_T x hx)
  have A3 : τ3.arr = τ2.arr := iniSetL_arr τ2 iniL τ2
  have A34 : ∀ b, b ≠ 9 → b ≠ 10 → τ4.arr b = τ2.arr b := fun b h9 h10 => by rw [a4 b h9 h10, A3]
  have A24 : ∀ b, b ∉ [6, 7, 8, 4, 5] → b ≠ 9 → b ≠ 10 → τ4.arr b = τ1.arr b := fun b hb h9 h10 => by
    rw [A34 b h9 h10]; funext k; exact a2 b k hb
  have R1 : ∀ y, y ∉ wr (tabC 9 10) → y ∉ iniL.map Prod.fst → τ4.reg y = τ1.reg y := fun y h1 h2 => by
    rw [r4 y h1, hτ3, iniSetL_out τ2 y iniL τ2 h2, r2]
  have Rb : ∀ y ∈ ([2000, 2005, 0, 1] : List ℕ), τ4.reg y = σ.reg y := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := ini_pre_T y hy; rw [R1 y h1 h2, X.reg y h3]
  have L : ∀ x (hx : x ∈ iniL.map Prod.fst), τ4.reg x = τ3.reg x := K4
  have Ar : ∀ b k, b ∉ [6, 7, 8, 4, 5] → b ≠ 9 → b ≠ 10 → τ4.arr b k = τ1.arr b k :=
    fun b k hb h9 h10 => by rw [A24 b hb h9 h10]
  have tl : ∀ {a l}, ArrL a l τ2 → a ≠ 9 → a ≠ 10 → ArrL a l τ4 := fun h h9 h10 i hi => by
    rw [A34 _ h9 h10]; exact h i hi
  have hfix : FixH E τ4 (8 * n / 5) (8 * n / 5) := by
    refine ⟨by omega, ?_, by omega, by omega, by rw [L 510 (by decide)]; exact G.t_fF,
      by rw [L 511 (by decide)]; exact G.t_fQ, by rw [L 512 (by decide)]; exact G.t_fH,
      by rw [L 513 (by decide)]; exact G.t_fL⟩
    have hk : ∀ k, 10 ≤ k → 30 * k ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    exact hk _ (by omega)
  constructor
  · intro e
    exact {
      tF := tl T2.f (by decide) (by decide)
      tG := tl T2.g (by decide) (by decide)
      tD := tl T2.d (by decide) (by decide)
      tA := tl T2.a (by decide) (by decide)
      tE := tl T2.e (by decide) (by decide)
      tab := by rw [iniK_F, iniK_L]; exact TP
      fix := by rw [iniK_F, iniK_L]; exact hfix
      xq := by rw [L 700 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_q
      xd := by rw [L 701 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_d
      xnn := by rw [L 702 (by decide), G.t_nn]; exact (SS.Fast.Numbers.nn_par n).symm
      xcl := by rw [L 1009 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_CL
      xvn := by rw [L 1122 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_vn
      xmr := by rw [L 1102 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_Rq
      xmk := by rw [L 1106 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_Kb
      xn := by rw [L 1202 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_N
      xk := by rw [L 1204 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_K
      xlc := by rw [L 904 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_Lc
      xmm := by rw [L 1218 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_MM
      xcd := by rw [L 1219 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_CD
      nc := by rw [L 1205 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_nc
      nl := by rw [L 1206 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_nl
      np := by rw [L 1208 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_np
      br := by rw [L 903 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_br
      kr := by rw [L 908 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_kr
      o_cap := by rw [L 1411 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_cap
      o_H := by rw [L 1412 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_H
      o_T := by rw [L 1413 (by decide), G.t_T]; exact Nat.two_pow_pos _
      o_t := by rw [L 1414 (by decide), G.t_tt]; exact Nat.two_pow_pos _
      o_N := by rw [L 1315 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_oN
      o_bal := fun i hi => by
        rw [iniK_h] at hi; rw [iniK_m, iniK_h]
        rw [Ar 1452 i (by decide) (by decide) (by decide)]; exact X.bal i hi
      p_N := by rw [L 1320 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_pN
      p_K := by rw [L 1321 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_pK
      p_m := by rw [L 1330 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_pm
      p_H := by rw [L 1361 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_pH
      p_Lc := by rw [L 1362 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_pLc
      sA := by rw [L 1901 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_sA
      sB := by rw [L 1902 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_sB
      sR := by rw [L 1903 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_sR
      sW1 := by rw [L 1904 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_sW1
      sW2 := by rw [L 1905 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_sW2
      sCw := by rw [L 1910 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_sCw
      sCs := by rw [L 1900 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_sCs
      v_F := by rw [L 1712 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_vF
      v_Q := by rw [L 1713 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_vQ
      v_L := by rw [L 1714 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_vL
      v_B := by rw [L 1715 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_vB
      v_N := by rw [L 1716 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_vN
      v_n := by rw [L 1718 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_vn2
      v_Mk := by rw [L 1720 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_vMk
      v_Nn := by rw [L 1701 (by decide)]; (try simp only [iniK_F, iniK_L, iniK_N, iniK_MM, iniK_K, iniK_Kb, iniK_Lc, iniK_CL, iniK_CD, iniK_m, iniK_h, iniK_cap, iniK_W1, iniK_W2, iniK_Lp, iniK_kp, iniK_Ka, iniK_Lc2, iniK_R, iniK_Ntr, SS.Fast.Numbers.par_q, SS.Fast.Numbers.par_d, SS.Fast.Numbers.par_s, iniD_dN]); exact G.t_vNn }
  · exact Rb 0 (by decide)
  · exact Rb 1 (by decide)
  · rw [Rb 2000 (by decide)]; exact hn
  · rw [Rb 2005 (by decide)]; exact ht
  · rw [L 132 (by decide)]; exact G.t_eN
  · rw [L 100 (by decide)]; exact G.t_kN
  · rw [L 72 (by decide)]; exact G.t_uK
  · rw [L 134 (by decide)]; exact G.t_eCap
  · rw [L 135 (by decide)]; exact G.t_eM
  · rw [L 126 (by decide)]; exact G.t_xT
  · rw [L 1803 (by decide)]; exact G.t_VM
  · rw [L 1804 (by decide)]; exact G.t_VL
  · rw [L 1805 (by decide)]; exact G.t_VK
  · rw [L 1806 (by decide)]; exact G.t_Vn
  · rw [L 1807 (by decide)]; exact G.t_tA
  · rw [L 1808 (by decide)]; exact G.t_tB
  · rw [L 1809 (by decide)]; exact G.t_tR
  · rw [L 1810 (by decide)]; exact G.t_tK
  · rw [L 1801 (by decide)]; exact G.t_tN
  · intro j hj
    rw [Ar 2200 j (by decide) (by decide) (by decide), X.arr 2200 (by decide) (by decide)]; exact ha j hj
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    obtain ⟨h4, h5, h6, h7, h8, h9, h10, h1452, h2250⟩ := hb
    rw [A24 b (by simp [h4, h5, h6, h7, h8]) h9 h10, X.arr b h1452 h2250]
  · intro y hy
    have h1 : y ∉ wr (tabC 9 10) := fun h => hy (ini_wr_T y h)
    have h2 : y ∉ iniL.map Prod.fst := fun h => hy (ini_wr_L y h)
    have h3 : y ∉ iniPreW := fun h => hy (ini_wr_pre y h)
    rw [R1 y h1 h2, X.reg y h3]
  · rw [p4, hτ3, iniSetL_pos, p2, X.pos]

end

end SS.Fast.Impl.HL
