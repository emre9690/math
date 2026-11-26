import Submission.Fast.Numbers.NkPat

/-!
# The checksum-stage side conditions `GH`, `GH2` at `par n`

Parameter choices: `L = F = 8n/5` (earlier `L = log₂ n + 6`, `F = 2L`), `Lc = 2n + 1`, `Kb = n`, `HB = 2^(⌊0.4999n⌋+3)`.
Everything holds for `2^100 ≤ n`, `4n + 4 ≤ w`, `1 ≤ A ≤ 2^12`, except `GH.lay`, which is a layout
choice of the equivalence `e`.
-/

open Finset SS.Fast.Checksum SS.Fast.Impl.HL

namespace SS.Fast.Numbers

def nkL (n : ℕ) : ℕ := 8 * n / 5
def nkF (n : ℕ) : ℕ := 8 * n / 5
def nkLc (n : ℕ) : ℕ := 2 * n + 1

section
variable (n : ℕ)

theorem nk_hD (hn : 2 ^ 100 ≤ n) :
    ((n : ℝ) + 1) * (30 * (nkL n : ℝ) / 2 ^ nkF n + 7 / 2 ^ nkL n + 4 / 2 ^ nkF n) ≤ 1 := by
  have hFL : nkF n = nkL n := rfl
  rw [hFL]
  set L := nkL n with hLdef
  have hL : 100 ≤ L := by unfold L nkL; omega
  have hnL : n + 1 ≤ L := by unfold L nkL; omega
  have h1 : (n + 1) * (30 * L + 11) ≤ 2 ^ L := by
    have h7 : L * (30 * L + 11) ≤ 2 ^ L := by
      have hk : ∀ k, 100 ≤ k → k * (30 * k + 11) ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          rw [pow_succ]
          nlinarith
      exact hk L hL
    calc (n + 1) * (30 * L + 11) ≤ L * (30 * L + 11) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ L := h7
  have h1' : ((n : ℝ) + 1) * (30 * L + 11) ≤ 2 ^ L := by exact_mod_cast h1
  have hX : (0 : ℝ) < 2 ^ L := by positivity
  have e : ((n : ℝ) + 1) * (30 * (L : ℝ) / 2 ^ L + 7 / 2 ^ L + 4 / 2 ^ L) =
      ((n : ℝ) + 1) * (30 * L + 11) / 2 ^ L := by
    field_simp; ring
  rw [e, div_le_one hX]; exact h1'

theorem nk_bQ (s : ℕ) (pt : Pat (par n).q (par n).d) : Det.bQ s pt ≤ 2 ^ (n + 41) := by
  have h := bQ_le_max s pt
  have hW := Wz_abs_le pt
  have hqd := qd_le n
  have hWn : (Wz pt).natAbs ≤ 2 ^ 27 * n := by
    have : |Wz pt| ≤ 2 ^ 27 * n := by
      calc |Wz pt| ≤ 4 * (par n).q * (2 ^ 25 * (par n).d) := hW
        _ = 2 ^ 27 * ((par n).q * (par n).d) := by ring
        _ ≤ 2 ^ 27 * n := by exact_mod_cast Nat.mul_le_mul_left _ hqd
    rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  have hn2 := nk_self n
  refine le_trans h (max_le Nat.one_le_two_pow ?_)
  rw [pow_add, mul_comm]
  have : 10000 * (Wz pt).natAbs ≤ 10000 * (2 ^ 27 * n) := Nat.mul_le_mul_left _ hWn
  have h41 : 10000 * 2 ^ 27 ≤ 2 ^ 41 := by norm_num
  nlinarith

theorem nk_aQ (pt : Pat (par n).q (par n).d) : Det.aQ (par n).s pt ≤ 2 ^ (n + 33) := by
  unfold Det.aQ; split_ifs
  · exact Nat.one_le_two_pow
  · rw [nn_par, pow_add, mul_comm (2 ^ n)]
    have := nk_self n
    have h : 4988 * 2 ^ 20 ≤ 2 ^ 33 := by norm_num
    calc 4988 * 2 ^ 20 * n ≤ 2 ^ 33 * 2 ^ n := Nat.mul_le_mul h this

variable {n}

theorem nk_GH2 (hn : 2 ^ 100 ≤ n) (E : Impl.Env) (hw : 4 * n + 4 ≤ E.w) {P : ℕ}
    (hP : P ∈ primeSet (par n).L0 (par n).k0) :
    GH2 E P (par n).q (par n).d (par n).s n (nkLc n) := by
  have hPb := nk_P n hn hP
  have hPb' : P ≤ 2 ^ (2 * n) := nk_mono hPb (by omega)
  have hBQ : ∀ pt : Pat (par n).q (par n).d, Det.bQ (par n).s pt * P ≤ 2 ^ (n + 41 + 2 * n) :=
    fun pt => nk_mono (nk_mul (nk_bQ n _ pt) hPb) (by omega)
  have hbit : ∀ pt : Pat (par n).q (par n).d, bitsFor (Det.bQ (par n).s pt * P) ≤ n + 41 + 2 * n :=
    fun pt => bitsFor_le (by omega) (hBQ pt)
  unfold nkLc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := bitsFor_le (show 1 ≤ 2 * n by omega) hPb'; omega
  · have := bitsFor_le (show 1 ≤ 2 * n by omega) hPb'; omega
  · exact nk_pw hPb' (by omega)
  · exact nk_pw (nk_self n) (by omega)
  · exact nk_pw (nk_mul (nk_Rmax n hn) (le_trans (qd_le n) (nk_self n))) (by omega)
  · intro pt; exact nk_pw (hBQ pt) (by omega)
  · intro pt; exact nk_pw (nk_mul (nk_aQ n pt) hPb') (by omega)
  · intro pt
    have h5 : n + 41 + 5004 * n / 10000 ≤ 2 * n + 2 := by omega
    have := bitsFor_le (show 1 ≤ 2 * n + 2 by omega) (nk_mono (nk_mul (nk_bQ n (par n).s pt) hPb) h5)
    omega
  · intro pt; have := hbit pt; omega

theorem nk_GH (hn : 2 ^ 100 ≤ n) (E : Impl.Env) (hw : 4 * n + 4 ≤ E.w) (hA1 : 1 ≤ E.A) (hA : E.A ≤ 2 ^ 12)
    {P : ℕ} (hP : P ∈ primeSet (par n).L0 (par n).k0) (e : Fin n ≃ Co (par n).q (par n).d (par n).s)
    (hlay : ∀ (j : Fin (par n).q) (i : Fin (par n).d), (e.symm (.inl (j, i))).val = j.val * (par n).d + i.val) :
    GH E P (par n).q (par n).d (par n).s n e (nkF n) (nkL n) (par n).Nc (par n).MM (par n).Kc n (nkLc n)
      (par n).capL (par n).capD (nkHB n) := by
  have hPb := nk_P n hn hP
  have hd := nk_d n hn
  have hq := nk_q n hn
  have hlog := nk_logn n hn
  have hqd := qd_le n
  have hR := nk_Rmax n hn
  have hCL := nk_capL n hn
  have hnP := nk_nPat n hn
  have hM3 := nk_M3 n hn
  have hCc := nk_Cc n hn
  have hdn : (par n).d ≤ 2 ^ n := le_trans (by omega) (nk_self n)
  have hqn : (par n).q ≤ 2 ^ n := le_trans (by omega) (nk_self n)
  have hnn := nk_self n
  have hd22 : (par n).d / 2 ^ 22 ≤ n := le_trans (Nat.div_le_self _ _) (by omega)
  have hd20 : (par n).d / 2 ^ 20 ≤ n := le_trans (Nat.div_le_self _ _) (by omega)
  have hCcn : Cc (par n).d ≤ 2 ^ n := nk_mono hCc hd22
  have hLn : nkL n ≤ 2 * n := by unfold nkL; omega
  refine ⟨hlay, ?liw, ?lia, ?a512, ?aqd, ?aq, ?pP, ?bB, ?d2, by omega, ?w1, hA1, ?A1, ?Cw, ?CA, ?M3w, ?nPw, ?Sw,
    ?hdw, fun pt hV _ => nk_zB n hn hw hP pt hV, fun pt hV _ => nk_zK n hn hw hP pt hV,
    fun pt _ _ => nk_zR n hw pt, fun pt hV _ => nk_zH n hn hP pt hV, ?AL, ?AN, ?PLw, nk_hD n hn, ?CCw, ?Kbw,
    ?CLK, ?MM1, ?bML, ?bMw, ?Kw, ?Lcw, ?Nw, ?NA, ?MMw, ?Bd, ?CDw, ?CDL, ?N0⟩
  case liw => exact nk_pw (nk_nLI n hn) (by omega)
  case lia => exact nk_pwA hA (nk_succ (nk_nLI n hn)) (by omega)
  case a512 => exact nk_pwA hA (show 512 ≤ 2 ^ 9 by norm_num) (by omega)
  case aqd => exact nk_pwA hA (le_trans hqd hnn) (by omega)
  case aq => exact nk_pwA hA hqn (by omega)
  case pP =>
    have : 2 ^ 10 * (P * P + P) ≤ 2 ^ (10 + (5004 * n / 10000 + 5004 * n / 10000 + 1)) :=
      nk_mul (le_refl _) (nk_add (nk_mul hPb hPb) (nk_mono hPb (by omega)))
    exact nk_pw this (by omega)
  case bB =>
    rw [nn_par]
    have : 2 ^ 60 * ((n + 1) * ((par n).q * Cc (par n).d + 1)) ≤ 2 ^ (60 + ((n + 1) + (n + n + 1))) :=
      nk_mul (le_refl _) (nk_mul (nk_succ hnn) (nk_succ (nk_mul hqn hCcn)))
    exact nk_pw this (by omega)
  case d2 => omega
  case w1 => exact nk_pw (nk_mul (nk_succ hqn) (nk_succ hR)) (by omega)
  case A1 => exact nk_pwA hA (nk_succ (nk_mul hqn (nk_succ hR))) (by omega)
  case Cw => exact nk_pw (nk_mul (nk_succ hCL) (nk_succ hR)) (by omega)
  case CA =>
    have : 4 * (par n).capL + 4 ≤ 2 ^ (2 + (n / 2 + 8 + 1)) := by
      rw [show 4 * (par n).capL + 4 = 2 ^ 2 * ((par n).capL + 1) by ring]; exact nk_mul (le_refl _) (nk_succ hCL)
    exact nk_pwA hA this (by omega)
  case M3w => exact nk_pw hM3 (by omega)
  case nPw => exact nk_pw hnP (by omega)
  case Sw =>
    have h1 : (par n).q * Cc (par n).d ≤ 2 ^ (n + n) := nk_mul hqn hCcn
    have h2 : 2 ^ 25 * (par n).d ≤ 2 ^ (n + n) := nk_mono (nk_mul (le_refl (2 ^ 25)) hdn) (by omega)
    have h3 : 2 ^ 20 * (par n).d ≤ 2 ^ (n + n) := nk_mono (nk_mul (le_refl (2 ^ 20)) hdn) (by omega)
    have h4 : 567045 * (par n).d ≤ 2 ^ (n + n) :=
      nk_mono (nk_mul (show 567045 ≤ 2 ^ 20 by norm_num) hdn) (by omega)
    have h5 : Cc (par n).d ≤ 2 ^ (n + n) := nk_mono hCcn (by omega)
    have h8 : 8 * 2 ^ (n + n) ≤ 2 ^ (n + n + 3) := le_of_eq (by rw [pow_add 2 (n + n) 3]; ring)
    exact nk_pw (show _ ≤ 2 ^ (n + n + 3) by omega) (by omega)
  case hdw => exact nk_pw (nk_mul (le_refl (2 ^ 25)) hdn) (by omega)
  case AL => exact nk_pwA hA (le_trans (show nkL n + 2 ≤ 2 * n by unfold nkL; omega) (nk_self _)) (by omega)
  case AN => exact nk_pwA hA (nk_succ hnn) (by omega)
  case PLw => exact nk_pw (nk_mul hPb (le_refl (2 ^ nkL n))) (by unfold nkL; omega)
  case CCw => exact nk_pw (nk_mul hCL hCL) (by omega)
  case Kbw => exact nk_pw hnn (by omega)
  case CLK => exact nk_pw (nk_succ hCL) (by omega)
  case MM1 => rw [par_MM]; exact Nat.one_le_two_pow
  case bML => rw [par_MM]; unfold nkLc; have := bitsFor_le (show 1 ≤ 2 * n by omega) (le_refl (2 ^ (2 * n))); omega
  case bMw => rw [par_MM]; have := bitsFor_le (show 1 ≤ 2 * n by omega) (le_refl (2 ^ (2 * n))); omega
  case Kw => rw [par_Kc]; exact nk_pw hnn (by omega)
  case Lcw => unfold nkLc; exact nk_pw (show 2 * n + 1 ≤ 2 ^ (2 * n + 1) from nk_self _) (by omega)
  case Nw => rw [par_Nc]; exact nk_pw2 (le_refl _) (by omega)
  case NA => rw [par_Nc]; exact nk_pwA hA (nk_succ (le_refl _)) (by omega)
  case MMw => rw [par_MM]; exact nk_pw (le_refl _) (by omega)
  case Bd =>
    rw [par_Nc]
    have : 2 ^ (4873 * n / 10000 + 1) * ((par n).capL * (par n).capL * 2 ^ (nkF n + 1)) ≤
        2 ^ (4873 * n / 10000 + 1 + ((n / 2 + 8 + (n / 2 + 8)) + (nkF n + 1))) :=
      nk_mul (le_refl _) (nk_mul (nk_mul hCL hCL) (le_refl _))
    exact nk_pw2 this (by unfold nkF; omega)
  case CDw => exact nk_pw (nk_capD n hn) (by omega)
  case CDL => rw [par_capD, par_capL]
  case N0 => rw [par_Nc]; positivity

end

end SS.Fast.Numbers
