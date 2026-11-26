import Submission.Fast.Numbers.Hyp

/-!
# The machine caps on list sizes and on unsampled match counts

`capL` bounds `capS` (high and low lists of every valid pattern on the good event); `capD` bounds `capM` of
every valid pattern outside the sampling branch.
-/

open Finset SS.Fast.Checksum

namespace SS.Fast.Numbers

theorem div_succ_real (a c : ℕ) (hc : 0 < c) : (a : ℝ) / c ≤ ((a / c + 1 : ℕ) : ℝ) := by
  have h : a < (a / c + 1) * c := by
    have := Nat.lt_div_mul_add (a := a) hc; rw [add_mul, one_mul]; exact this
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  rw [div_le_iff₀ hcr]; exact_mod_cast h.le

theorem capC_eq (n : ℕ) : ((par n).capL : ℝ) = (Fintype.card (Pat (par n).q (par n).d) : ℝ) *
    (2 : ℝ) ^ ((n / 2 ^ 20 + 1 : ℕ) : ℝ) *
    (2 : ℝ) ^ ((4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + n / dN n + 2 : ℕ) : ℝ) := by
  rw [← X_natpow, ← X_natpow, par_capL, Det.card_Pat_eq, Det.nPat, par_q, par_d]
  push_cast; ring

theorem exp_main (n : ℕ) :
    (τq : ℝ) * n + 4 * (εq : ℝ) * (par n).q * (par n).d + (par n).q + 2 ≤
      ((4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + n / dN n + 2 : ℕ) : ℝ) := by
  have h1 := div_succ_real (4999 * n) 10000 (by norm_num)
  have h2 := div_succ_real (4 * n) (2 ^ 20) (by positivity)
  have hqd : (((par n).q * (par n).d : ℕ) : ℝ) ≤ n := by exact_mod_cast qd_le n
  have hq : ((par n).q : ℝ) = ((n / dN n : ℕ) : ℝ) := by rw [par_q]
  push_cast at h1 h2 hqd ⊢
  rw [← hq]
  have : 4 * (εq : ℝ) * (par n).q * (par n).d ≤ 4 * (n : ℝ) / 1048576 := by
    have : 4 * (εq : ℝ) * (par n).q * (par n).d = 4 * (((par n).q : ℝ) * (par n).d) / 2 ^ 20 := by
      norm_num [εq]; ring
    rw [this]; gcongr
    norm_num
  have ht : (τq : ℝ) * n = 4999 * (n : ℝ) / 10000 := by norm_num [τq]; ring
  linarith

theorem hCL_par (n : ℕ) : capS (par n).q (par n).d (par n).s ≤ (par n).capL := by
  rw [capC_eq]
  unfold capS
  rw [nn_par]
  have hP : (0 : ℝ) ≤ Fintype.card (Pat (par n).q (par n).d) := by positivity
  apply mul_le_mul (mul_le_mul_of_nonneg_left ?_ hP) ?_ (by positivity) (by positivity)
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := div_succ_real n (2 ^ 20) (by positivity)
    push_cast at this ⊢
    have : (εq : ℝ) * n = (n : ℝ) / 2 ^ 20 := by norm_num [εq]; ring
    linarith
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := exp_main n
    have h3 : 3 * (εq : ℝ) * (par n).q * (par n).d ≤ 4 * (εq : ℝ) * (par n).q * (par n).d := by
      have : (0 : ℝ) ≤ (εq : ℝ) * (par n).q * (par n).d := by norm_num [εq]; positivity
      nlinarith
    push_cast at this ⊢
    linarith

theorem hCD_par (n : ℕ) (hn : 2 ^ 20 ≤ n) : ∀ P ∈ primeSet (par n).L0 (par n).k0, ∀ pt : Pat (par n).q (par n).d,
    Checksum.Valid pt → ¬ Samp (par n).s pt → capM P (par n).q (par n).d (par n).s pt ≤ (par n).capD := by
  intro P hPm pt _ hs
  have hPup := hPup_par n hn P hPm
  rw [nn_par] at hPup
  have hcD : (par n).capD = (par n).capL := by rw [par_capD, par_capL]
  rw [hcD, capC_eq]
  unfold capM
  rw [nn_par]
  unfold Samp at hs
  rw [nn_par] at hs
  push_neg at hs
  have hs' : -((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) ≤ -((Δq : ℝ) * n) := by
    have : ((Δq * 2 ^ 20 * n : ℚ) : ℝ) ≤ ((αq (par n).s pt * Uz pt : ℚ) : ℝ) := by exact_mod_cast hs
    push_cast at this
    have : (Δq : ℝ) * n ≤ (αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hP : (0 : ℝ) ≤ Fintype.card (Pat (par n).q (par n).d) := by positivity
  have hPpos : (0 : ℝ) ≤ P := by positivity
  have key2 : 2 * ((P : ℝ) * (2 : ℝ) ^ (-((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) +
          4 * (εq : ℝ) * (par n).q * (par n).d + (par n).q))
        ≤ (2 : ℝ) ^ (((4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + n / dN n + 2 : ℕ) : ℝ)) := by
    calc 2 * ((P : ℝ) * (2 : ℝ) ^ (-((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) +
          4 * (εq : ℝ) * (par n).q * (par n).d + (par n).q))
        ≤ 2 * ((2 : ℝ) ^ ((ηq : ℝ) * n + 1) * (2 : ℝ) ^ (-((Δq : ℝ) * n) +
          4 * (εq : ℝ) * (par n).q * (par n).d + (par n).q)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul hPup (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((τq : ℝ) * n + 4 * (εq : ℝ) * (par n).q * (par n).d + (par n).q + 2) := by
          rw [← Real.rpow_add (by norm_num)]
          rw [show (2 : ℝ) * 2 ^ ((ηq : ℝ) * n + 1 + (-((Δq : ℝ) * n) +
              4 * (εq : ℝ) * (par n).q * (par n).d + (par n).q)) =
              2 ^ ((ηq : ℝ) * n + 1 + (-((Δq : ℝ) * n) +
              4 * (εq : ℝ) * (par n).q * (par n).d + (par n).q) + 1) by
            rw [Real.rpow_add_one (by norm_num)]; ring]
          congr 1
          have : (τq : ℝ) = ηq - Δq := by norm_num [τq, ηq, Δq]
          rw [this]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (exp_main n)
  have key1 : (2 : ℝ) ^ ((εq : ℝ) * n) ≤ (2 : ℝ) ^ (((n / 2 ^ 20 + 1 : ℕ) : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := div_succ_real n (2 ^ 20) (by positivity)
    push_cast at this ⊢
    have : (εq : ℝ) * n = (n : ℝ) / 2 ^ 20 := by norm_num [εq]; ring
    linarith
  have := mul_le_mul_of_nonneg_left (mul_le_mul key1 key2 (by positivity) (by positivity)) hP
  linarith [show (Fintype.card (Pat (par n).q (par n).d) : ℝ) * ((2 : ℝ) ^ (((n / 2 ^ 20 + 1 : ℕ) : ℝ)) *
      (2 : ℝ) ^ (((4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + n / dN n + 2 : ℕ) : ℝ))) =
      (Fintype.card (Pat (par n).q (par n).d) : ℝ) * (2 : ℝ) ^ (((n / 2 ^ 20 + 1 : ℕ) : ℝ)) *
      (2 : ℝ) ^ (((4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + n / dN n + 2 : ℕ) : ℝ)) by ring]

end SS.Fast.Numbers
