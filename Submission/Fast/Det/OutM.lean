import Submission.Fast.Det.Out

/-!
# `out_err` with any bound `M` on the match counts

The per-term rounding error is scaled by the match count `Mc` (in `vS`), not by the draw range `MM`; so the
output error is `|Pat| (2^n/P) M ((n+1) Dz' + 4/2^F)` for any `M ≥ Mc1` on valid patterns.
-/

open Finset Complex SS.Fast.Checksum

namespace SS.Fast.Det

variable {P : ℕ} [NeZero P] {q d s : ℕ}

section
variable {n : ℕ} (e : Fin n ≃ Co q d s) (F L N MM : ℕ)
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (M : ℕ)

open Classical in
theorem outPt_errM (pt : Pat q d) (u : Fin N → Fin MM) (hN : 0 < N) (hM1 : 0 < M)
    (hMM : Valid pt → TabOK pt → Mc1 b φ ω pt ≤ M) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * Dz' F L ≤ 1) :
    ‖scl n P * toC F (outPt e F L N MM b φ ω ρ pt u) - estPt N MM b φ ω ρ (enM b φ ω) pt u‖ ≤
      (2 : ℝ) ^ n / P * (M * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F)) := by
  have hD0 := Dz'_nonneg F L
  have hMMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hK : (0 : ℝ) < 2 ^ F := by positivity
  have hc0 : (0 : ℝ) ≤ (2 : ℝ) ^ n / P := by positivity
  unfold outPt estPt
  by_cases hs : Valid pt ∧ TabOK pt ∧ Samp s pt ∧ 0 < Mc b φ ω pt
  · rw [if_pos hs, if_pos hs]
    have hMc : Mc b φ ω pt ≤ M := le_trans (le_max_left _ _) (hMM hs.1 hs.2.1)
    set S := ∑ t, if h : (u t).val < Mc b φ ω pt then
      vS e F L b φ ω ρ pt ((enM b φ ω pt).symm ⟨(u t).val, h⟩) else 0
    set T := ∑ t, if h : (u t).val < Mc b φ ω pt then
      contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) ((enM b φ ω pt).symm ⟨(u t).val, h⟩) else 0
    have hT : ‖toC F S - T / scl n P‖ ≤ N * (2 / 2 ^ F + M * (((n : ℝ) + 1) * Dz' F L)) := by
      have hsc : scl n P ≠ 0 := by
        unfold scl; have : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P); simp [this]
      rw [Finset.sum_div]
      have := sum_err F univ (fun t => if h : (u t).val < Mc b φ ω pt then
          vS e F L b φ ω ρ pt ((enM b φ ω pt).symm ⟨(u t).val, h⟩) else 0)
        (fun t => (if h : (u t).val < Mc b φ ω pt then
          contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) ((enM b φ ω pt).symm ⟨(u t).val, h⟩) else 0) /
            scl n P) (2 / 2 ^ F + M * (((n : ℝ) + 1) * Dz' F L)) (fun t _ => ?_)
      · simpa using this
      · split_ifs with h
        · have h1 := vS_err e F L M b φ ω ρ pt ((enM b φ ω pt).symm ⟨(u t).val, h⟩) hF hL hD hMc
          have hn : 0 < ‖scl n P‖ := norm_pos_iff.2 hsc
          rw [norm_scl] at hn
          have e1 : toC F (vS e F L b φ ω ρ pt ((enM b φ ω pt).symm ⟨(u t).val, h⟩)) -
              contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) ((enM b φ ω pt).symm ⟨(u t).val, h⟩) /
                scl n P =
              (scl n P * toC F (vS e F L b φ ω ρ pt ((enM b φ ω pt).symm ⟨(u t).val, h⟩)) -
              contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) ((enM b φ ω pt).symm ⟨(u t).val, h⟩)) /
                scl n P := by field_simp
          rw [e1, norm_div, norm_scl, div_le_iff₀ hn]
          linarith
        · simp only [toC_zero, zero_div, sub_zero, norm_zero]; positivity
    have hdv := dv_approx' F S N hN (T / scl n P) _ hT
    have hsc : scl n P ≠ 0 := by
      unfold scl; have : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P); simp [this]
    unfold sampVal
    have e2 : scl n P * toC F (dvZ S N) - T / N = scl n P * (toC F (dvZ S N) - T / scl n P / N) := by
      field_simp
    rw [e2, norm_mul, norm_scl]
    refine mul_le_mul_of_nonneg_left (hdv.trans ?_) hc0
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNr0 : (0 : ℝ) < N := by linarith
    rw [mul_div_cancel_left₀ _ hNr0.ne']
    have h4 : (0 : ℝ) ≤ (M - 1) * (4 / 2 ^ F) := mul_nonneg (by linarith) (by positivity)
    have e3 : (M : ℝ) * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F) - (2 / 2 ^ F + (2 / 2 ^ F + M * (((n : ℝ) + 1) * Dz' F L))) =
        (M - 1) * (4 / 2 ^ F) := by ring
    linarith
  · rw [if_neg hs, if_neg hs]
    by_cases hv : Valid pt ∧ TabOK pt
    · rw [if_pos hv, Vt_eq_sum]
      have hMc : Mc b φ ω pt ≤ M := le_trans (le_max_left _ _) (hMM hv.1 hv.2)
      have hMcr : (Fintype.card (Mt b φ ω pt) : ℝ) ≤ M := by exact_mod_cast hMc
      rw [toC_sum, Finset.mul_sum, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m, ‖scl n P * toC F (vD e F L b φ ω ρ pt m) - _‖
          ≤ ∑ _m : Mt b φ ω pt, (2 : ℝ) ^ n / P * (2 / 2 ^ F + ((n : ℝ) + 1) * Dz' F L) :=
            sum_le_sum fun m _ => vD_err e F L b φ ω ρ pt m hF hL hD
        _ = Fintype.card (Mt b φ ω pt) * ((2 : ℝ) ^ n / P * (2 / 2 ^ F + ((n : ℝ) + 1) * Dz' F L)) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ M * ((2 : ℝ) ^ n / P * (2 / 2 ^ F + ((n : ℝ) + 1) * Dz' F L)) :=
            mul_le_mul_of_nonneg_right hMcr (by positivity)
        _ ≤ (2 : ℝ) ^ n / P * (M * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F)) := by
            rw [← sub_nonneg]
            have : (2 : ℝ) ^ n / P * (M * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F)) -
                M * ((2 : ℝ) ^ n / P * (2 / 2 ^ F + ((n : ℝ) + 1) * Dz' F L)) =
                (2 : ℝ) ^ n / P * M * (2 / 2 ^ F) := by ring
            rw [this]; positivity
    · rw [if_neg hv, Vt_zero_of_not b φ ω ρ pt hv, toC_zero, mul_zero, sub_zero, norm_zero]
      positivity

/-- **The output is close to the estimate.** -/
theorem out_errM (idx : Pat q d × Fin N → Fin MM) (hN : 0 < N) (hM1 : 0 < M)
    (hMM : ∀ pt, Valid pt → TabOK pt → Mc1 b φ ω pt ≤ M) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * Dz' F L ≤ 1) :
    ‖scl n P * toC F (outSum e F L N MM b φ ω ρ idx) - est b φ ω ρ N MM (enM b φ ω) idx‖ ≤
      Fintype.card (Pat q d) * ((2 : ℝ) ^ n / P * (M * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F))) := by
  rw [est_eq, outSum, toC_sum, Finset.mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ pt, ‖_‖ ≤ ∑ _pt : Pat q d, (2 : ℝ) ^ n / P * (M * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F)) :=
        sum_le_sum fun pt _ => outPt_errM e F L N MM b φ ω ρ M pt _ hN hM1 (hMM pt) hF hL hD
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end

end SS.Fast.Det
