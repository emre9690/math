import Submission.Fast.Assembly.ErrOut
import Submission.Fast.Numbers.Total
import Submission.Fast.Numbers.NkTop
import Submission.Fast.Impl.PrelimMath
import Submission.Fast.HL.AlMath
import Submission.Fast.HL.DecMath

/-!
# The error of the concrete algorithm is at most `1/3`

`er_main`: for all large `n`, every `b ≤ 2^(n/2^20)` and every input with `a i, t < 2^b`, the algorithm
`fullRun` at `par n` and word length `wordLength n b`, with the concrete deterministic parts
* `pOut = prelimOut n aN t cap0` (`prelimOut_spec`),
* `outC = spOutC (par n) e (erL n) (erL n) a s` (the checksum output at precision `F = L = erL n = 8n/5`),
* `outA = erOutA` (`outBal`, `outBal_spec`),
* `dec = decR` (`decR_spec`),
and any equivalence `e`, errs with probability at most `1/3`.
-/

open Filter Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det SS.Fast.Impl SS.Fast.Impl.HL

namespace SS.Fast.Numbers

/-- The carry-stage output routine. -/
noncomputable def erOutA (n : ℕ) (a : Fin n → ℤ) (s : ℤ) (u : Fin n → Fin ((par n).Nv + 1)) (P j r : ℕ) :
    Draw n → TOut n :=
  outBal (par n).m (par n).h (par n).cap (cOf (par n).Nv a u) (P : ℤ) (tOf n (par n).Nv s j)
    (tOf n (par n).Nv s j % P + r * P)

/-- The stage bit budget. -/
def erB (n b : ℕ) : ℕ := n / 1000 + b + Nat.log2 n + 5

theorem er_hB {n b : ℕ} (hn : 2 ^ 100 ≤ n) (a : Fin n → ℤ) (s : ℤ) (ha : ∀ i, 0 ≤ a i ∧ a i < 2 ^ b)
    (hs : 0 ≤ s ∧ s < 2 ^ b) :
    ∀ u, ∀ j ≤ n * (par n).Nv, 6 * ∑ i, |cOf (par n).Nv a u i| + |tOf n (par n).Nv s j| < 2 ^ erB n b := by
  intro u j hj
  set C : ℕ := (n * (par n).Nv + 1) * 2 ^ b
  have hc : ∀ i, |cOf (par n).Nv a u i| ≤ (C : ℤ) := fun i => nk_cOf a u ha i
  have ht : |tOf n (par n).Nv s j| ≤ (C : ℤ) := nk_tOf s j hs hj
  have hsum : ∑ i, |cOf (par n).Nv a u i| ≤ n * (C : ℤ) := by
    calc ∑ i, |cOf (par n).Nv a u i| ≤ ∑ _i : Fin n, (C : ℤ) := sum_le_sum fun i _ => hc i
      _ = n * (C : ℤ) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hCw := nk_Cw n hn b
  have hlg := nk_log n
  have h1 : (6 * n + 1) * C ≤ 2 ^ (Nat.log2 n + 4) * 2 ^ (n / 1000 + b) := by
    apply Nat.mul_le_mul _ hCw
    rw [pow_add]; omega
  have h2 : 2 ^ (Nat.log2 n + 4) * 2 ^ (n / 1000 + b) < 2 ^ erB n b := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by unfold erB; omega)
  have h3 : ((6 * n + 1) * C : ℕ) < (2 ^ erB n b : ℕ) := lt_of_le_of_lt h1 h2
  have h4 : ((6 * n + 1 : ℕ) : ℤ) * (C : ℤ) < (2 : ℤ) ^ erB n b := by exact_mod_cast h3
  push_cast at h4
  nlinarith

theorem er_Bmax {n b : ℕ} (hn : 2 ^ 100 ≤ n) (hb : b ≤ 2 ^ (n / 2 ^ 20)) : (erB n b : ℝ) ≤ Bmax n := by
  unfold Bmax erB
  have hlg := nk_logn n hn
  have h1 : n / 1000 + b + Nat.log2 n + 5 ≤ 2 * n * 2 ^ (n / 2 ^ 20) := by
    have hY : 1 ≤ 2 ^ (n / 2 ^ 20) := Nat.one_le_two_pow
    have h5 : n ≤ n * 2 ^ (n / 2 ^ 20) := Nat.le_mul_of_pos_right _ hY
    have h6 : 2 ^ (n / 2 ^ 20) ≤ n * 2 ^ (n / 2 ^ 20) := Nat.le_mul_of_pos_left _ (by omega)
    have h7 : 2 * n * 2 ^ (n / 2 ^ 20) = n * 2 ^ (n / 2 ^ 20) + n * 2 ^ (n / 2 ^ 20) := by ring
    norm_num at hlg
    omega
  have h1' : ((n / 1000 + b + Nat.log2 n + 5 : ℕ) : ℝ) ≤ 2 * n * ((2 ^ (n / 2 ^ 20) : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2 : ((2 ^ (n / 2 ^ 20) : ℕ) : ℝ) ≤ X (1 / 65536) n := by
    push_cast
    rw [← Real.rpow_natCast]
    apply two_rpow_le_X
    have : ((n / 2 ^ 20 : ℕ) : ℝ) ≤ (n : ℝ) / ((2 ^ 20 : ℕ) : ℝ) := Nat.cast_div_le
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast at *
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ((n / 1000 + b + Nat.log2 n + 5 : ℕ) : ℝ) ≤ 2 * n * ((2 ^ (n / 2 ^ 20) : ℕ) : ℝ) := h1'
    _ ≤ 2 * n * X (1 / 65536) n := by gcongr
    _ ≤ 32 * n * X (1 / 65536) n := by
        have := X_pos (1 / 65536) n
        nlinarith

theorem er_xN {n : ℕ} (hn : 2 ^ 20 ≤ n) : 0 < xN n := by
  unfold xN; rw [par_m]
  have : 0 < 2 * (n / 2000) := by omega
  have : (0 : ℝ) < ((2 * (n / 2000) : ℕ) : ℝ) := by exact_mod_cast this
  positivity

/-- The low mean-deficiency case. -/
theorem er_low {n b : ℕ} (hn : 2 ^ 100 ≤ n) (hb : b ≤ 2 ^ (n / 2 ^ 20)) (aN : ℕ → ℕ) (t : ℕ)
    (ha : ∀ i : Fin n, aN i < 2 ^ b) (ht : t < 2 ^ b) (e : Fin n ≃ Co (par n).q (par n).d (par n).s)
    (hEC0 : 0 ≤ UEC n)
    (hlow : avg ((univ : Finset (Fin n)).powersetCard (n / 2)) (defi (fun i : Fin n => (aN i : ℤ))) < n / 100) :
    E (fullRun (w := BigOSpeedrun.SubsetSum.wordLength n b) (par n) e (fun i : Fin n => (aN i : ℤ))
        (prelimOut n aN t (par n).cap0) (spOutC (par n) e (erL n) (erL n) (fun i : Fin n => (aN i : ℤ)) (t : ℤ))
        (erOutA n (fun i : Fin n => (aN i : ℤ)) (t : ℤ)) (fun P => decR P))
      (wrongInd (fun i : Fin n => (aN i : ℤ)) (t : ℤ)) ≤
      (1 - (1 - (1 / 2 : ℝ) ^ (par n).Kv) ^ n) + n / (((par n).Nv : ℝ) + 1) +
        ((2 ^ ((par n).L0 + (par n).k0) - (primeSet (par n).L0 (par n).k0).card : ℝ) /
          2 ^ ((par n).L0 + (par n).k0)) ^ (par n).K0 +
        ((n * (par n).Nv + 1 : ℕ) : ℝ) * (UEC n + n * UES n) := by
  set a : Fin n → ℤ := fun i => (aN i : ℤ)
  set s : ℤ := (t : ℤ)
  set w := BigOSpeedrun.SubsetSum.wordLength n b
  have hn20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn
  have hn1 : 1 ≤ n := by omega
  have hw : 4 * n ≤ w := le_trans (by omega) (nk_wl n b hn1)
  have ha' : ∀ i, 0 ≤ a i ∧ a i < (2 : ℤ) ^ b := fun i => ⟨by positivity, by
    have := ha i; simp only [a]; exact_mod_cast this⟩
  have hs' : 0 ≤ s ∧ s < (2 : ℤ) ^ b := ⟨by positivity, by simp only [s]; exact_mod_cast ht⟩
  have hout := er_hout (par n) e (erL n) (erL n) a s (nk_hNc n) (2 ^ (21 * n / 20)) Nat.one_le_two_pow
    (fun u P _ hP φ ω hG pt hv htb => er_Mc n hn20 P (hPup_par n hn20 P hP) _ φ ω hG pt hv htb)
    (er_F8 hn) (er_L30 hn) (er_hD hn) (1 / 8) (fun P hP => er_acc hn P hP)
  exact full_err_low (w := w) (par n) (by omega) e a s _ (prelimOut_spec n aN t (par n).cap0) _ _ _
    (fun P _ => decR_spec P)
    (hNL_par n) (hL2_par n (by omega)) (hLw_par n hn20 w hw) (hw0_par n hn20 w hw) (L0_two n hn20)
    (hk0_par n hn20) (nk_hNc n) (1 / 8) (by norm_num) (nk_hMM1 n)
    (fun u P _ hP φ ω hG pt hv htb => hMM_par n hn20 P (hPup_par n hn20 P hP) _ φ ω hG pt hv htb)
    (hwM_par n hn1 w hw) hout (hwP_par n hn20 w hw) (hwL2_par n hn20 w hw) (hCL_par n) (hCD_par n hn20)
    (hP40_par n hn20) (hPlo_par n hn20) (hPup_par n hn20) (hd0_par n) (hd_par n)
    (UEC n) (ecBound_le_UEC n (by omega)) hEC0
    (fun u P _ j _ r _ => outBal_spec _ _ _ _ _ _ _)
    (by rw [par_h, par_m]; omega) (by rw [par_m]; omega) (xN n) (er_xN hn20)
    (by omega) (hwn_par n hn1 w hw) (hwh_par n hn20 w hw) (hw'_par n hn20 w hw) (Lp_two n hn20) (hk'_par n hn20)
    (erB n b) (er_hB hn a s ha' hs') (BdN n) (hBd_ok n) (cover_par_pos n hn20) (cover_par_le n hn20)
    (SN n) (XN n) (hS_par n) (XN_nonneg n) (hX_par n) (by rw [par_cap]; positivity)
    (UES n) (esBound_le n hn20 _ (er_Bmax hn hb)) (UES_nonneg n)
    1000 (hKb_par n) (by norm_num) ((n : ℝ) / 100) (hAx_par n hn20) hlow

/-- **The concrete algorithm errs with probability at most `1/3`**, for all large `n`, every bit length
`b ≤ 2^(n/2^20)`, every input `a i, t < 2^b` and every equivalence `e`. -/
theorem er_main : ∃ N1 : ℕ, ∀ n ≥ N1, ∀ b : ℕ, b ≤ 2 ^ (n / 2 ^ 20) → ∀ (aN : ℕ → ℕ) (t : ℕ),
    (∀ i : Fin n, aN i < 2 ^ b) → t < 2 ^ b → ∀ e : Fin n ≃ Co (par n).q (par n).d (par n).s,
    E (fullRun (w := BigOSpeedrun.SubsetSum.wordLength n b) (par n) e (fun i : Fin n => (aN i : ℤ))
        (prelimOut n aN t (par n).cap0) (spOutC (par n) e (erL n) (erL n) (fun i : Fin n => (aN i : ℤ)) (t : ℤ))
        (erOutA n (fun i : Fin n => (aN i : ℤ)) (t : ℤ)) (fun P => decR P))
      (wrongInd (fun i : Fin n => (aN i : ℤ)) (t : ℤ)) ≤ 1 / 3 := by
  obtain ⟨N1, hN1⟩ := eventually_atTop.1
    ((low_total.and (high_total.and UEC_nonneg)).and (eventually_ge_atTop (2 ^ 100)))
  refine ⟨N1, fun n hn b hb aN t ha ht e => ?_⟩
  obtain ⟨⟨hlo, hhi, hEC0⟩, hn100⟩ := hN1 n hn
  have hn20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn100
  have hw : 4 * n ≤ BigOSpeedrun.SubsetSum.wordLength n b := le_trans (by omega) (nk_wl n b (by omega))
  by_cases hlow : avg ((univ : Finset (Fin n)).powersetCard (n / 2)) (defi (fun i : Fin n => (aN i : ℤ))) <
      (n : ℝ) / 100
  · exact (er_low hn100 hb aN t ha ht e hEC0 hlow).trans hlo
  · rw [not_lt] at hlow
    have hAB : (n : ℝ) / 111 < n / 100 := by
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      linarith [div_lt_div_of_pos_left this (by norm_num : (0 : ℝ) < 100) (by norm_num : (100 : ℝ) < 111)]
    exact (full_err_high (w := BigOSpeedrun.SubsetSum.wordLength n b) (par n) e _ _ _
      (prelimOut_spec n aN t (par n).cap0) _ _ _ (hwn_par n (by omega) _ hw) ((n : ℝ) / 100) ((n : ℝ) / 111)
      hAB hlow (hcap_par n)).trans hhi

end SS.Fast.Numbers
