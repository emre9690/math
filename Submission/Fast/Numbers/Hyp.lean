import Submission.Fast.Numbers.Total

/-!
# The parameter hypotheses of `full_err_low` at `par n`, for large `n`
-/

open Filter Finset SS.Fast.Checksum

namespace SS.Fast.Numbers

theorem bitsFor_le {c k : ℕ} (hk : 1 ≤ k) (h : c ≤ 2 ^ k) : bitsFor c ≤ k := by
  unfold bitsFor
  rcases Nat.eq_zero_or_pos (c - 1) with h0 | h0
  · rw [h0]; simp [Nat.log2]; omega
  · have : (c - 1).log2 < k := (Nat.log2_lt (by omega)).mpr (by omega)
    omega

theorem hNL_par (n : ℕ) : (par n).Nv + 1 ≤ 2 ^ (par n).Lv := by
  rw [par_Nv, par_Lv]; have := @Nat.lt_log2_self (30 * n); omega

theorem hL2_par (n : ℕ) (hn : n ≠ 0) : 2 ^ (par n).Lv ≤ 2 * ((par n).Nv + 1) := by
  rw [par_Nv, par_Lv, pow_succ]; have := Nat.log2_self_le (show 30 * n ≠ 0 by omega); omega

theorem L0_ge_real (n : ℕ) : 5003 / 10000 * (n : ℝ) ≤ (par n).L0 := by
  rw [par_L0]
  have : 5003 * n < 10000 * (5003 * n / 10000 + 1) := by omega
  have : (5003 : ℝ) * n < 10000 * ((5003 * n / 10000 + 1 : ℕ) : ℝ) := by exact_mod_cast this
  linarith

theorem L0k0_le_real (n : ℕ) (hn : 2 ^ 20 ≤ n) : (((par n).L0 + (par n).k0 : ℕ) : ℝ) ≤ 501 / 1000 * n + 1 := by
  have h1 := log2_small n hn
  have h2 : 10000 * ((par n).L0 + (par n).k0) ≤ 5010 * n + 10000 := by rw [par_L0, par_k0]; omega
  have h3 : ((10000 * ((par n).L0 + (par n).k0) : ℕ) : ℝ) ≤ ((5010 * n + 10000 : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3 ⊢; linarith

theorem hP40_par (n : ℕ) (hn : 2 ^ 20 ≤ n) : ∀ P ∈ primeSet (par n).L0 (par n).k0, 2 ^ 40 ≤ P := by
  intro P hP
  have h := (mem_primeSet hP).2.1
  have : 2 ^ 40 ≤ 2 ^ (par n).L0 := Nat.pow_le_pow_right (by norm_num) (by rw [par_L0]; omega)
  omega

theorem hPlo_par (n : ℕ) (hn : 2 ^ 20 ≤ n) : ∀ P ∈ primeSet (par n).L0 (par n).k0,
    (2 : ℝ) ^ ((τq : ℝ) * nn (q := (par n).q) (d := (par n).d) (par n).s + 1) ≤ P := by
  intro P hP
  rw [nn_par]
  have h := (mem_primeSet hP).2.1
  have h' : ((2 ^ (par n).L0 : ℕ) : ℝ) ≤ P := by exact_mod_cast h.le
  push_cast at h'
  refine le_trans ?_ h'
  rw [X_natpow]; apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := L0_ge_real n
  have hnR : (2 ^ 20 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num [τq]; linarith

theorem hPup_par (n : ℕ) (hn : 2 ^ 20 ≤ n) : ∀ P ∈ primeSet (par n).L0 (par n).k0,
    (P : ℝ) ≤ (2 : ℝ) ^ ((ηq : ℝ) * nn (q := (par n).q) (d := (par n).d) (par n).s + 1) := by
  intro P hP
  rw [nn_par]
  have h := (mem_primeSet hP).2.2
  have h' : (P : ℝ) ≤ ((2 ^ ((par n).L0 + (par n).k0) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  refine le_trans h' ?_
  rw [X_natpow]; apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := L0k0_le_real n hn
  push_cast at this
  norm_num [ηq]; linarith

theorem d_ge (n : ℕ) : (2 ^ 55 : ℝ) ≤ (par n).d := by
  rw [par_d]; unfold dN
  have : 2 ^ 55 ≤ 2 ^ 55 * (Nat.log2 n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact_mod_cast this

theorem hd_par (n : ℕ) :
    3 * ((Fintype.card (Fin (par n).d) : ℝ) * (2 * 32) ^ 2 / ((εq : ℝ) * (par n).d) ^ 2) ≤ 1 / 2 := by
  rw [Fintype.card_fin, εq_real]
  have hd := d_ge n
  have hd0 : (0 : ℝ) < (par n).d := by linarith
  rw [show ((par n).d : ℝ) * (2 * 32) ^ 2 / (1 / 2 ^ 20 * (par n).d) ^ 2 = 2 ^ 52 / (par n).d by
    field_simp; ring]
  rw [mul_div_assoc', div_le_iff₀ hd0]; linarith

theorem hd0_par (n : ℕ) : 0 < (par n).d := by rw [par_d]; exact dN_pos n

/-- Matches are below `MM = 2^(2n)` on the good event, for table-consistent valid patterns. -/
theorem hMM_par (n : ℕ) (hn : 2 ^ 20 ≤ n) (P : ℕ) [NeZero P]
    (hP : (P : ℝ) ≤ (2 : ℝ) ^ ((ηq : ℝ) * nn (q := (par n).q) (d := (par n).d) (par n).s + 1))
    (b φ : Co (par n).q (par n).d (par n).s → ZMod P) (ω : LI (par n).q (par n).d → Option (ZMod P))
    (hG : Good b φ ω) (pt : Pat (par n).q (par n).d) (hv : Checksum.Valid (q := _) (d := _) pt) (ht : TabOK pt) :
    Mc1 b φ ω pt ≤ (par n).MM := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (2 ^ 20 : ℝ) ≤ n := by exact_mod_cast hn
  rw [nn_par] at hP
  have hM := (hG pt hv).2.2
  have hMc : (Mc b φ ω pt : ℝ) ≤ capM P (par n).q (par n).d (par n).s pt := by
    unfold Mc; rw [card_Mt]; exact hM
  -- the cap
  have hα0 := αq_nonneg (s := (par n).s) pt
  have hα1 := αq_le_one (s := (par n).s) pt
  have hU : -((Uz pt : ℝ)) ≤ 567045 * (par n).d * (par n).q := by
    have : -(Uz pt) ≤ 567045 * (par n).d * (par n).q := by
      unfold Uz TD TA TE
      rw [← sum_add_distrib, ← sum_sub_distrib]
      have : ∑ j, (SD pt j - (SA pt j + SE pt j)) ≤ ∑ _j : Fin (par n).q, (567045 * (par n).d : ℤ) :=
        sum_le_sum fun j _ => by have := ht j; linarith
      rw [sum_const, card_univ, Fintype.card_fin] at this
      simp only [nsmul_eq_mul] at this
      have e : -∑ j, (SA pt j + SE pt j - SD pt j) = ∑ j, (SD pt j - (SA pt j + SE pt j)) := by
        rw [← sum_neg_distrib]; congr 1; ext j; ring
      rw [e]; push_cast at this ⊢; linarith
    exact_mod_cast this
  have hqd := qd_le n
  have hqdR : ((par n).q : ℝ) * (par n).d ≤ n := by exact_mod_cast hqd
  have hq := q_le n
  have hαU : -((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) ≤ 567045 / 2 ^ 20 * n := by
    have ha0 : (0 : ℝ) ≤ αq (par n).s pt := by exact_mod_cast hα0
    have ha1 : (αq (par n).s pt : ℝ) ≤ 1 := by exact_mod_cast hα1
    rcases le_or_gt 0 (Uz pt : ℝ) with h | h
    · have : 0 ≤ (αq (par n).s pt : ℝ) * (Uz pt : ℝ) := mul_nonneg ha0 h
      have : (0 : ℝ) ≤ n := by linarith
      have : 0 ≤ 567045 / 2 ^ 20 * (n : ℝ) := by positivity
      have : (0 : ℝ) ≤ (αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20 := by positivity
      linarith
    · have h2 : -((αq (par n).s pt : ℝ) * (Uz pt : ℝ)) ≤ -(Uz pt : ℝ) := by nlinarith
      have h3 : -(Uz pt : ℝ) ≤ 567045 * n := by nlinarith
      have : -((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) = -((αq (par n).s pt : ℝ) * (Uz pt : ℝ)) / 2 ^ 20 := by
        ring
      rw [this, div_le_iff₀ (by norm_num)]; nlinarith
  have hcard := card_Pat_le n hn0
  have he45 : e45 ≤ 1 / 1000 := e45_le
  have he0 := e45_pos
  have hcap : capM P (par n).q (par n).d (par n).s pt ≤ (2 : ℝ) ^ (2 * n) := by
    unfold capM
    rw [nn_par, εq_real]
    have hexp : -((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) + 4 * ((εq : ℚ) : ℝ) * (par n).q * (par n).d +
        (par n).q ≤ 567045 / 2 ^ 20 * n + 4 / 2 ^ 20 * n + 1 / 2 ^ 20 * n := by
      rw [εq_real]
      have : (0 : ℝ) ≤ (par n).q := Nat.cast_nonneg _
      nlinarith
    have hP2 : (2 : ℝ) * P ≤ 2 ^ ((501 / 1000 : ℝ) * n + 2) := by
      have : (ηq : ℝ) = 501 / 1000 := by norm_num [ηq]
      rw [this] at hP
      rw [Real.rpow_add (by norm_num), Real.rpow_two]
      have h2 : (2 : ℝ) ^ ((501 / 1000 : ℝ) * n + 1) = 2 ^ ((501 / 1000 : ℝ) * n) * 2 := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
      rw [h2] at hP; nlinarith
    have hE : (2 : ℝ) ^ (-((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) + 4 * ((εq : ℚ) : ℝ) * (par n).q *
        (par n).d + (par n).q) ≤ 2 ^ (567045 / 2 ^ 20 * (n : ℝ) + 4 / 2 ^ 20 * n + 1 / 2 ^ 20 * n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hε : (2 : ℝ) ^ (1 / 2 ^ 20 * (n : ℝ)) = (2 : ℝ) ^ (1 / 2 ^ 20 * (n : ℝ)) := rfl
    calc (Fintype.card (Pat (par n).q (par n).d) : ℝ) * (2 : ℝ) ^ (1 / 2 ^ 20 * (n : ℝ)) *
          (2 * P * 2 ^ (-((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) + 4 * (1 / 2 ^ 20) * (par n).q *
            (par n).d + (par n).q))
        ≤ (2 : ℝ) ^ (e45 * n) * (2 : ℝ) ^ (1 / 2 ^ 20 * (n : ℝ)) *
          (2 ^ ((501 / 1000 : ℝ) * n + 2) * 2 ^ (567045 / 2 ^ 20 * (n : ℝ) + 4 / 2 ^ 20 * n + 1 / 2 ^ 20 * n)) := by
          rw [εq_real] at hE
          apply mul_le_mul (mul_le_mul_of_nonneg_right hcard (by positivity))
            (mul_le_mul hP2 hE (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((e45 + 1 / 2 ^ 20 + 501 / 1000 + 567050 / 2 ^ 20) * n + 2) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (2 * n) := by
          rw [show ((2 : ℝ) ^ (2 * n)) = (2 : ℝ) ^ ((2 * n : ℕ) : ℝ) from (Real.rpow_natCast 2 (2 * n)).symm]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          nlinarith
  have hMcR : (Mc b φ ω pt : ℝ) ≤ (2 : ℝ) ^ (2 * n) := hMc.trans hcap
  have hMcN : Mc b φ ω pt ≤ 2 ^ (2 * n) := by exact_mod_cast hMcR
  unfold Mc1; rw [par_MM]
  exact max_le hMcN (Nat.one_le_two_pow)

/-! ## Word widths -/

theorem dec_abs_le (d : ℕ) (c : Fin (Cc d)) : |dec d c| ≤ 2 ^ 25 * d := by
  unfold dec off; have := c.2; unfold Cc at this
  rw [abs_le]; constructor <;> push_cast <;> omega

theorem Wz_abs_le {q d : ℕ} (pt : Pat q d) : |Wz pt| ≤ 4 * q * (2 ^ 25 * d) := by
  unfold Wz TD TA TE
  have hs : ∀ f : Fin q → ℤ, (∀ j, |f j| ≤ 2 ^ 25 * d) → |∑ j, f j| ≤ q * (2 ^ 25 * d) := by
    intro f hf
    calc |∑ j, f j| ≤ ∑ j, |f j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin q, (2 ^ 25 * d : ℤ) := sum_le_sum fun j _ => hf j
      _ = q * (2 ^ 25 * d) := by simp
  have h1 := hs (SD pt) fun j => dec_abs_le d _
  have h2 := hs (SA pt) fun j => dec_abs_le d _
  have h3 := hs (SE pt) fun j => dec_abs_le d _
  rw [abs_le] at *
  constructor <;> linarith

theorem αq_den_le {q d : ℕ} (s : ℕ) (pt : Pat q d) : (αq s pt).den ≤ max 1 (10000 * (Wz pt).natAbs) := by
  unfold αq
  split_ifs with h
  · simp
  · push_neg at h
    have hnn : (0 : ℚ) ≤ Γq * 2 ^ 20 * nn (q := q) (d := d) s := by unfold Γq; positivity
    have hW : (Wz pt : ℚ) ≠ 0 := by intro h0; rw [h0] at h; linarith
    have hW' : Wz pt ≠ 0 := by exact_mod_cast hW
    have e : Γq * 2 ^ 20 * nn (q := q) (d := d) s / Wz pt =
        Rat.divInt (4988 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ)) (10000 * Wz pt) := by
      rw [Rat.divInt_eq_div]; push_cast; unfold Γq; ring
    rw [e]
    have hd := Rat.den_dvd (4988 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ)) (10000 * Wz pt)
    have hpos : (0 : ℤ) < ((Rat.divInt (4988 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ)) (10000 * Wz pt)).den : ℤ) := by
      exact_mod_cast Rat.den_pos _
    have hle := Int.le_of_dvd (by positivity) ((dvd_abs _ _).mpr hd)
    rw [abs_mul] at hle
    have : ((Rat.divInt (4988 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ)) (10000 * Wz pt)).den) ≤
        10000 * (Wz pt).natAbs := by
      have h2 : |(Wz pt)| = ((Wz pt).natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [h2, abs_of_pos (by norm_num : (0 : ℤ) < 10000)] at hle
      have h3 : (((Rat.divInt (4988 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ)) (10000 * Wz pt)).den : ℕ) : ℤ) ≤
          ((10000 * (Wz pt).natAbs : ℕ) : ℤ) := by rw [Nat.cast_mul, Nat.cast_ofNat]; exact hle
      exact_mod_cast h3
    exact le_max_of_le_right this

theorem hwL_par (n : ℕ) (hn : 2 ^ 20 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) :
    ∀ P ∈ primeSet (par n).L0 (par n).k0, ∀ pt : Pat (par n).q (par n).d,
      bitsFor ((αq (par n).s pt).den * P) ≤ w := by
  intro P hP pt
  have hPle := (mem_primeSet hP).2.2
  have hden := αq_den_le (par n).s pt
  have hW := Wz_abs_le pt
  have hqd := qd_le n
  have hWn : (Wz pt).natAbs ≤ 2 ^ 27 * n := by
    have : |Wz pt| ≤ 2 ^ 27 * n := by
      calc |Wz pt| ≤ 4 * (par n).q * (2 ^ 25 * (par n).d) := hW
        _ = 2 ^ 27 * ((par n).q * (par n).d) := by ring
        _ ≤ 2 ^ 27 * n := by exact_mod_cast Nat.mul_le_mul_left _ hqd
    rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  have h1 := log2_small n hn
  have hn2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hden2 : (αq (par n).s pt).den ≤ 2 ^ (41 + (Nat.log2 n + 1)) := by
    rw [pow_add]
    have : max 1 (10000 * (Wz pt).natAbs) ≤ 2 ^ 41 * 2 ^ (Nat.log2 n + 1) := by
      apply max_le
      · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      · have : 10000 * (Wz pt).natAbs ≤ 10000 * (2 ^ 27 * n) := Nat.mul_le_mul_left _ hWn
        have h41 : 10000 * 2 ^ 27 ≤ 2 ^ 41 := by norm_num
        nlinarith
    omega
  have hprod : (αq (par n).s pt).den * P ≤ 2 ^ (41 + (Nat.log2 n + 1) + ((par n).L0 + (par n).k0)) := by
    rw [pow_add]; exact Nat.mul_le_mul hden2 hPle
  have hb := bitsFor_le (by omega) hprod
  have : 41 + (Nat.log2 n + 1) + ((par n).L0 + (par n).k0) ≤ 4 * n := by rw [par_L0, par_k0]; omega
  omega

theorem bQ_le_max {q d : ℕ} (s : ℕ) (pt : Pat q d) : Det.bQ s pt ≤ max 1 (10000 * (Wz pt).natAbs) := by
  unfold Det.bQ; split_ifs
  · exact le_max_left _ _
  · exact le_max_of_le_right (Nat.mul_le_mul_left _ (by omega))

theorem hwL2_par (n : ℕ) (hn : 2 ^ 20 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) :
    ∀ P ∈ primeSet (par n).L0 (par n).k0, ∀ pt : Pat (par n).q (par n).d,
      bitsFor (Det.bQ (par n).s pt * P) ≤ w := by
  intro P hP pt
  have hPle := (mem_primeSet hP).2.2
  have hden := bQ_le_max (par n).s pt
  have hW := Wz_abs_le pt
  have hqd := qd_le n
  have hWn : (Wz pt).natAbs ≤ 2 ^ 27 * n := by
    have : |Wz pt| ≤ 2 ^ 27 * n := by
      calc |Wz pt| ≤ 4 * (par n).q * (2 ^ 25 * (par n).d) := hW
        _ = 2 ^ 27 * ((par n).q * (par n).d) := by ring
        _ ≤ 2 ^ 27 * n := by exact_mod_cast Nat.mul_le_mul_left _ hqd
    rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  have h1 := log2_small n hn
  have hn2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hden2 : Det.bQ (par n).s pt ≤ 2 ^ (41 + (Nat.log2 n + 1)) := by
    rw [pow_add]
    have : max 1 (10000 * (Wz pt).natAbs) ≤ 2 ^ 41 * 2 ^ (Nat.log2 n + 1) := by
      apply max_le
      · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      · have : 10000 * (Wz pt).natAbs ≤ 10000 * (2 ^ 27 * n) := Nat.mul_le_mul_left _ hWn
        have h41 : 10000 * 2 ^ 27 ≤ 2 ^ 41 := by norm_num
        nlinarith
    omega
  have hprod : Det.bQ (par n).s pt * P ≤ 2 ^ (41 + (Nat.log2 n + 1) + ((par n).L0 + (par n).k0)) := by
    rw [pow_add]; exact Nat.mul_le_mul hden2 hPle
  have hb := bitsFor_le (by omega) hprod
  have : 41 + (Nat.log2 n + 1) + ((par n).L0 + (par n).k0) ≤ 4 * n := by rw [par_L0, par_k0]; omega
  omega

theorem hwP_par (n : ℕ) (hn : 2 ^ 20 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) :
    ∀ P ∈ primeSet (par n).L0 (par n).k0, bitsFor P ≤ w := by
  intro P hP
  have hb := bitsFor_le (by rw [par_L0]; omega) (mem_primeSet hP).2.2
  have := log2_small n hn
  have : (par n).L0 + (par n).k0 ≤ 4 * n := by rw [par_L0, par_k0]; omega
  omega

theorem hwM_par (n : ℕ) (hn : 1 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) : bitsFor (par n).MM ≤ w := by
  rw [par_MM]; have := bitsFor_le (show 1 ≤ 2 * n by omega) (le_refl (2 ^ (2 * n))); omega

theorem hwn_par (n : ℕ) (hn : 1 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) : ∀ c, c ≤ n → bitsFor c ≤ w := by
  intro c hc
  have : c ≤ 2 ^ n := le_trans hc Nat.lt_two_pow_self.le
  have := bitsFor_le hn this; omega

theorem hwh_par (n : ℕ) (hn : 2 ^ 20 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) : bitsFor ((par n).h + 1) ≤ w :=
  hwn_par n (by omega) w hw _ (by rw [par_h]; omega)

theorem hw'_par (n : ℕ) (hn : 2 ^ 20 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) : (par n).L' + (par n).k' ≤ w := by
  have := log2_small n hn; rw [par_Lp, par_kp]; omega

theorem hw0_par (n : ℕ) (hn : 2 ^ 20 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) : (par n).L0 + (par n).k0 ≤ w := by
  have := log2_small n hn; rw [par_L0, par_k0]; omega

theorem hLw_par (n : ℕ) (hn : 2 ^ 20 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) : (par n).Lv ≤ w := by
  rw [par_Lv]
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : Nat.log2 (30 * n) < Nat.log2 n + 6 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [show Nat.log2 n + 6 = Nat.log2 n + 1 + 5 by ring, pow_add]; omega
  have := log2_small n hn
  omega

end SS.Fast.Numbers
