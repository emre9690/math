import Submission.Fast.HL.DkC
import Submission.Fast.Assembly.Final2

/-!
# The exact routine for small numbers, at the statement's word length

`dkS2 := comp dpkC`. When `12 · x.bits < 5 n`, `t + 1 ≤ 2^x.bits ≤ dkP n := 2^((5n - 1)/12)`, so the table runs in
`dkCd n = n (29 dkP n + 11) + 8 dkP n + 40` steps, a bound in `n` alone of rate `5/12 < 0.4999`. These are exactly
the three hypotheses of `solved_split`.
-/

open BigOSpeedrun.SubsetSum Finset

namespace SS.Fast.Impl.HL

open SS.Fast.Impl SS.Fast.Numbers

/-- The command for small numbers. -/
def dkS2 : Stmt := comp dpkC

/-- `2^((5n - 1)/12)`: above `t + 1` whenever `12 · x.bits < 5 n`. -/
def dkP (n : ℕ) : ℕ := 2 ^ ((5 * n - 1) / 12)

/-- The step bound of the table. -/
def dkCd (n : ℕ) : ℕ := n * (dkP n * 29 + 11) + dkP n * 8 + 40

theorem dk_hwf2 (n : ℕ) (x : Instance n) (ρ : ℕ → BitVec (wordLength n x.bits)) :
    WF (brE (wordLength n x.bits) (brMi x) ρ) dkS2 :=
  comp_wf br_tlay _ (wfcB_ok (by show 2300 ≤ brA; rw [brA_eq]) (by show bB ≤ brS; rw [brS_eq, bB_eq]; omega) _
    dpkC_wfB)

theorem dk_hs2 (n : ℕ) (x : Instance n) (hn : 2 ^ 100 ≤ n) (hsmall : 12 * x.bits < 5 * n)
    (ρ : ℕ → BitVec (wordLength n x.bits)) (m : St) (m0 : m.reg 0 = 0) (m1 : m.reg 1 = 1) (mn : m.reg 2000 = n)
    (mt : m.reg 2005 = x.t) (ma : ∀ k < n, m.arr 2200 k = dpaN x k) (_mp : m.pos = 0) :
    ∃ v : Bool, (v = true ↔ x.yes) ∧ Hl (brE (wordLength n x.bits) (brMi x) ρ) dkS2 m v (dkCd n) := by
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  obtain ⟨-, wn, wA, -, wa, -⟩ := dp_words x hn2
  have hwl := nk_wl n x.bits (by omega)
  have hb : x.maxValue < 2 ^ x.bits := Nat.lt_log2_self
  have htB : x.t < 2 ^ x.bits := lt_of_le_of_lt (br_foldl_max _ _).1 hb
  have hP : x.t + 1 ≤ dkP n :=
    le_trans htB (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h12 : 2300 * 2 ^ x.bits ≤ 2 ^ (wordLength n x.bits - 1) := by
    calc 2300 * 2 ^ x.bits ≤ 2 ^ 12 * 2 ^ x.bits := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (x.bits + 12) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw1 : 2 ^ (wordLength n x.bits - 1) < 2 ^ wordLength n x.bits :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hEA : (brE (wordLength n x.bits) (brMi x) ρ).A = 2300 := by show brA = 2300; rw [brA_eq]
  have htw : x.t + 1 < 2 ^ wordLength n x.bits := by omega
  have hAt : (brE (wordLength n x.bits) (brMi x) ρ).A * (x.t + 1) ≤ 2 ^ (wordLength n x.bits - 1) := by
    rw [hEA]; omega
  have hnw : n < 2 ^ wordLength n x.bits := lt_trans wn Nat.lt_two_pow_self
  obtain ⟨c, hd, hc⟩ := dpkC_den (E := brE (wordLength n x.bits) (brMi x) ρ) m (dpaN x) n x.t htw hAt wA hnw
    (fun i hi => by simp only [dpaN, hi, ↓reduceDIte]; exact x.pos _) wa mn mt ma
  refine ⟨dkF (dpaN x) n x.t, by rw [dk_yes, dp_yes], ?_⟩
  have hl := den_Hl br_tlay (wfcB_ok (by rw [hEA]) (by show bB ≤ brS; rw [brS_eq, bB_eq]; omega) _ dpkC_wfB)
    m0 m1 hd
  refine hl.mono ?_
  have hm : n * ((x.t + 1) * 29 + 8 + 3) ≤ n * (dkP n * 29 + 11) := Nat.mul_le_mul_left _ (by omega)
  unfold dkCd; omega

theorem dk_hCd : tmN dkCd (4999 / 10000) := by
  have hP : tmN dkP ((5 : ℕ) / (12 : ℕ)) := tmN_two_pow_lin (fun n => (5 * n - 1) / 12) 12 5 0 0 (by norm_num)
    (fun n => by omega)
  have h := tmN_add (tmN_add (tmN_mul tmN_id (tmN_add (tmN_mul hP (tmN_c 29)) (tmN_c 11))) (tmN_mul hP (tmN_c 8)))
    (tmN_c 40)
  exact tmN_le (by norm_num) h

end SS.Fast.Impl.HL
