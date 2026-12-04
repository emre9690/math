import Submission.Fast.Numbers.TimeMain

/-!
# The time bound for any parameter choice with the right growth rates

The free parameters of `spK` (`L`, `Kb`, `Lc`, `HB`, `Lc2`, `R`, `Fmax`), the output-routine bound `Cout` and the
prime-draw bound `R0` may be any functions of `n` with these rates: `L, Kb, Lc, Lc2` polynomial (rate 0) and
`HB, R, Fmax, Cout, R0` of rate `tmAC = 0.4999 + 6/2^20`. The whole-run bound has rate `tmAC + e45`.
(`F`, `W1`, `W2` do not enter the cost.)
-/

open Filter Topology SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Numbers

/-- The per-target bound `tgTB` at `par n` with free parameter functions. -/
def tmTgG (L Kb Lc HB Lc2 R Fmax Cout : ℕ → ℕ) (n : ℕ) : ℕ :=
  tmTgTB (par n).q (par n).d n (L n) (par n).Nc (par n).Kc (Kb n) (Lc n) (par n).capL (HB n) (par n).m
    (par n).h (par n).Ka (Lc2 n) (R n) (par n).Ntr (Cout n) (Fmax n)

/-- `sp_main`'s cost at `par n` for a per-target bound `tg` and prime-draw bound `R0`. -/
def tmMainG (tg R0 : ℕ → ℕ) (n : ℕ) : ℕ :=
  (17 * n + 10 * (par n).Kp + 40) * (n / 2) + 6 * n + 10 + ((58 * (par n).cap0 + 27) * n * 2 + 36 * (par n).cap0 + 42) +
    4 + ((10 * (par n).Kv + 13) * n + 5) + 2 + ((par n).K0 * (40 * R0 n + 63) + (38 * n + 21) +
      (n * (par n).Nv + 1) * ((8 + tg n) + 9) + 40)

/-- The whole-run bound for a per-target bound `tg` and prime-draw bound `R0`. -/
def tmTG (B N0 : ℕ) (Ci tg R0 : ℕ → ℕ) (n : ℕ) : ℕ :=
  B + 23 * n + Ci n + (if n < N0 then tmFB n else tmMainG tg R0 n)

/-- The output-routine bound `Cout` of `outFA_spec` for a side bound `Z`. -/
def tmCoutZ (Z : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * (Z n * (700 * n + 800)) + (par n).cap * (600 * n + 1000) + 200 * n + 3000

theorem tm_CoutZ {Z : ℕ → ℕ} (hZ : tmN Z tmAC) : tmN (tmCoutZ Z) tmAC := by
  have hc := tm_cap
  unfold tmCoutZ
  apply tmN_up
  · tm_go
  · tm_ineq

section
variable {L Kb Lc HB Lc2 R Fmax Cout : ℕ → ℕ}

theorem tm_tgG (hL : tmN L 0) (hKb : tmN Kb 0) (hLc : tmN Lc 0) (hHB : tmN HB tmAC) (hLc2 : tmN Lc2 0)
    (hR : tmN R tmAC) (hF : tmN Fmax tmAC) (hC : tmN Cout tmAC) :
    tmN (tmTgG L Kb Lc HB Lc2 R Fmax Cout) (tmAC + e45) := by
  have hq := tm_q; have hd := tm_d; have hRm := tm_Rmax; have hN := tm_Nc; have hK := tm_Kc
  have hCL := tm_CL; have hlCL := tm_logCL; have hP := tm_nPat
  have hm := tm_m; have hKa := tm_Ka; have hNt := tm_Ntr
  have hLM : tmN (fun n => n * Fmax n) tmAC := by
    have := tmN_mul tmN_id hF; simpa using this
  have hlLM := tmN_log tmAC_nonneg hLM
  have hdc : tmN (fun n => tmDcF (n * Fmax n)) 0 := by
    have h2 : tmN (fun n => n * Fmax n + 2) tmAC := tmN_le (by simp [tmAC_nonneg]) (tmN_add hLM (tmN_c 2))
    have := tmN_add (tmN_mul (tmN_c 2) (tmN_add (tmN_log tmAC_nonneg h2) (tmN_c 1))) (tmN_c 12)
    simpa [tmDcF] using this
  have hcv : tmN (fun n => tmCvB (par n).q (par n).d n (L n)) 0 := by
    unfold tmCvB
    apply tmN_up
    · tm_go
    · tm_ineq
  have hv : tmN (fun n => tmVtB (par n).q (par n).d n (L n) (par n).Nc (par n).Kc (Kb n) (Lc n)
      (par n).capL (HB n)) tmAC := by
    unfold tmVtB
    apply tmN_up
    · tm_go
    · tm_ineq
  have hc : tmN (fun n => tmChkB (par n).q (par n).d n (L n) (par n).Nc (par n).Kc (Kb n) (Lc n)
      (par n).capL (HB n)) (tmAC + e45) := by
    unfold tmChkB tmPatB nLI
    apply tmN_up
    · tm_go
    · tm_ineq
  have hs : tmN (fun n => tmTgSB n (par n).m (par n).h (par n).Ka (Lc2 n) (R n) (par n).Ntr (Cout n)) tmAC := by
    unfold tmTgSB
    apply tmN_up
    · tm_go
    · tm_ineq
  have hvb : tmN (fun n => tmTgVB n (n * Fmax n)) tmAC := by
    unfold tmTgVB
    apply tmN_up
    · tm_go
    · tm_ineq
  unfold tmTgG tmTgTB
  apply tmN_up
  · tm_go
  · tm_ineq

end

theorem tm_mainG {tg R0 : ℕ → ℕ} (ht : tmN tg (tmAC + e45)) (hR0 : tmN R0 tmAC) :
    tmN (tmMainG tg R0) (tmAC + e45) := by
  have hKp := tm_Kp; have hh := tm_half; have hc0 := tm_cap0; have hKv := tm_Kv; have hK0 := tm_K0
  have hNv := tm_Nv
  unfold tmMainG
  apply tmN_up
  · tm_go
  · tm_ineq

/-- **The time bound, generic form.** -/
theorem tm_bigO_gen {α : ℚ} (B N0 : ℕ) (Ci tg R0 : ℕ → ℕ) (hCi : tmN Ci (4999 / 10000))
    (ht : tmN tg (tmAC + e45)) (hR0 : tmN R0 tmAC) (hα : tmAC + e45 < (α : ℝ)) :
    BigOSpeedrun.SubsetSum.BigO (tmTG B N0 Ci tg R0) α := by
  have hm := tm_mainG ht hR0
  have hCi' : tmN Ci tmAC := tmN_le (by unfold tmAC; norm_num) hCi
  have h : tmN (fun n => B + 23 * n + Ci n + tmMainG tg R0 n) (tmAC + e45) := by
    apply tmN_up
    · tm_go
    · tm_ineq
  have hT : tmN (tmTG B N0 Ci tg R0) (tmAC + e45) := by
    refine tmN_mono_ev ?_ h
    filter_upwards [eventually_ge_atTop N0] with n hn
    unfold tmTG; rw [if_neg (by omega : ¬ n < N0)]
  have hα0 : 0 ≤ α := by
    exact_mod_cast (add_nonneg tmAC_nonneg e45_pos.le).trans hα.le
  have hnum : (α.num.toNat : ℝ) = (α.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hα0)
  have hrate : tmAC + e45 < (α.num.toNat : ℝ) / α.den := by
    rw [hnum, ← Rat.cast_def]
    exact hα
  obtain ⟨K, hK⟩ := tm_bigO_of α.num.toNat α.den α.den_pos hT hrate
  exact ⟨K, fun n _ => hK n⟩

/-- `Z = 2^(m + (n+2m)/4 + c)`-type side bounds have rate `tmAC`. -/
theorem tm_Z_lin (Z : ℕ → ℕ) (c : ℕ) (h : ∀ n, Z n ≤ 2 ^ ((par n).m + (n + 2 * (par n).m) / 4 + c)) :
    tmN Z tmAC := by
  have := tmN_two_pow_lin (fun n => (par n).m + (n + 2 * (par n).m) / 4 + c) 4000 1006 0 (4000 * c)
    (by norm_num) (fun n => by rw [par_m]; omega)
  exact tmN_le (by unfold tmAC; norm_num) (tmN_mono h this)

end SS.Fast.Numbers
