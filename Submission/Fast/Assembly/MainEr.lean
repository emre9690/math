import Submission.Fast.HL.MainBr
import Submission.Fast.Assembly.Err
import Submission.Fast.Numbers.TimeNk

/-!
# The main branch at the error-analysis precision

The machine's fixed-point precision is now `F = L = 8n/5` (`nkF = nkL = erL`), so `mb_main`'s `fullRun` term is
exactly `er_main`'s: `mb_outA_eq` identifies the carry-stage output routines, and `mb_mainEr` restates `mb_main`
with `erL` and `erOutA`. `tm_iniCost` and `tm_bigO_main` give the time bound for the init cost `iniCost`.
-/

open Finset BigOSpeedrun.SubsetSum SS.Fast SS.Fast.Numbers SS.Prob SS.Prob.Prog

namespace SS.Fast.Impl.HL

theorem mb_nkF_er (n : ℕ) : nkF n = erL n := rfl
theorem mb_nkL_er (n : ℕ) : nkL n = erL n := rfl

/-- The machine's carry-stage output routine is `er_main`'s. -/
theorem mb_outA_eq (n t : ℕ) (aN : ℕ → ℕ) (a : Fin n → ℤ) : mbOutA n t aN a = erOutA n a (t : ℤ) := rfl

/-- **`mb_main` at the error-analysis precision**, with `er_main`'s exact `fullRun` term. -/
theorem mb_mainEr {n : ℕ} (x : Instance n) (hn : 2 ^ 100 ≤ n) (hbig : 5 * n ≤ 12 * x.bits)
    (ρ : ℕ → BitVec (wordLength n x.bits)) :
    ∀ τ m, BrPost x 2200 (brσ (brMi x)) τ → Agree m τ → m.reg 0 = 0 → m.reg 1 = 1 →
      Hl (brE (wordLength n x.bits) (brMi x) ρ) mbS m
        (runP (fullRun (w := wordLength n x.bits) (par n) (mb_e n) (fun i : Fin n => ((mbaN x i : ℕ) : ℤ))
          (prelimOut n (mbaN x) x.t (par n).cap0)
          (spOutC (par n) (mb_e n) (erL n) (erL n) (fun i : Fin n => ((mbaN x i : ℕ) : ℤ)) (x.t : ℤ))
          (erOutA n (fun i : Fin n => ((mbaN x i : ℕ) : ℤ)) (x.t : ℤ))
          (fun P => decR P)) ρ 0).1
        (iniCost n + tmMainG tmTgNk nkR0 n) := by
  intro τ m hp hag m0 m1
  have hA : (fun i : Fin n => ((mbaN x i : ℕ) : ℤ)) = mba x := by
    funext i; simp [mba, mbaN, i.isLt]
  rw [hA]
  exact mb_main x hn hbig ρ τ m hp hag m0 m1

/-- The init cost is polynomial in `n`. -/
theorem mb_iniCost_le (n : ℕ) :
    iniCost n ≤ (cc 30 + iniCostL iniB1 + iniCostL iniB2 + tabsCost + iniCostL iniL + 1000) * (n + 1) ^ 2 *
      2 ^ (n / 4) + (cc 30 + iniCostL iniB1 + iniCostL iniB2 + tabsCost + iniCostL iniL + 1000) := by
  unfold iniCost iniPreCost
  generalize cc 30 = A1
  generalize iniCostL iniB1 = A2
  generalize iniCostL iniB2 = A3
  generalize tabsCost = A4
  generalize iniCostL iniL = A5
  have h1 : n / iniD n ≤ n := Nat.div_le_self _ _
  have h2 : n / 2000 ≤ n := Nat.div_le_self _ _
  have h3 : n - 2 * (n / 2000) ≤ n := Nat.sub_le _ _
  have h4 : 8 * n / 5 ≤ 2 * n := by omega
  generalize n / iniD n = x1 at h1
  generalize n / 2000 = x2 at h2 h3 ⊢
  generalize n - 2 * x2 = x3 at h3 ⊢
  generalize 8 * n / 5 = x4 at h4
  have hp : 1 ≤ 2 ^ (n / 4) := Nat.one_le_two_pow
  set K := A1 + A2 + A3 + A4 + A5 + 1000 with hK
  have e1 : (x2 + 1) * (20 * x3 + 29) ≤ 29 * (n + 1) ^ 2 := by nlinarith
  have e2 : x4 * (33 * x4 + 110) ≤ 132 * (n + 1) ^ 2 + 220 * (n + 1) := by nlinarith
  have e3 : K * (n + 1) ^ 2 ≤ K * (n + 1) ^ 2 * 2 ^ (n / 4) := Nat.le_mul_of_pos_right _ hp
  have e4 : 1000 * (n + 1) ^ 2 ≤ K * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have e5 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  nlinarith

/-- **The init cost meets `tm_bigO_gen`'s rate.** -/
theorem tm_iniCost : tmN iniCost (4999 / 10000) := tm_init_ok iniCost _ 2 mb_iniCost_le

/-- **The time bound** for the init cost `iniCost`, at the machine's `tg` and `R0`. -/
theorem tm_bigO_main {α : ℚ} (B N0 : ℕ) (hα : tmAC + e45 < (α : ℝ)) :
    BigOSpeedrun.SubsetSum.BigO (tmTG B N0 iniCost tmTgNk nkR0) α :=
  tm_bigO_nk B N0 iniCost tm_iniCost hα

end SS.Fast.Impl.HL
