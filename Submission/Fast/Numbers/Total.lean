import Submission.Fast.Numbers.ES

/-!
# The total error, for all large `n`

Low mean deficiency: isolation `n 2^-n`, collisions `n/(30n+1) ≤ 1/30`, the main prime's miss, and
`(30n²+1)(EC + n ES)`; all but the `1/30` vanish, so the total is eventually at most `1/3`.
High mean deficiency: `n 2^-n + n/(n/100 - n/111)²`, eventually at most `1/3`.
-/

open Filter Finset SS.Fast.Checksum

namespace SS.Fast.Numbers

theorem small_UEC : Small UEC := by obtain ⟨C, K, h⟩ := bd_UEC; exact h.small (by norm_num)

theorem UEC_nonneg : ∀ᶠ n in atTop, 0 ≤ UEC n := by
  obtain ⟨C, K, h⟩ := bd_UEC; unfold Bd at h; filter_upwards [h] with n hn; exact hn.1

theorem UES_nonneg (n : ℕ) : 0 ≤ UES n := by unfold UES U5r U6 Bmax; positivity

theorem small_chk : Small (fun n => ((n * (par n).Nv + 1 : ℕ) : ℝ) * (UEC n + n * UES n)) := by
  have a := (small_UEC.mul_pow 2 UEC_nonneg).const_mul 31 (by norm_num)
  have b := (small_UES.mul_pow 3 (Eventually.of_forall UES_nonneg)).const_mul 31 (by norm_num)
  refine (a.add b).mono ?_
  filter_upwards [UEC_nonneg, eventually_ge_atTop 1] with n h0 hn
  rw [par_Nv]; push_cast
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := UES_nonneg n
  have h31 : (n : ℝ) * (30 * n) + 1 ≤ 31 * (n : ℝ) ^ 2 := by nlinarith
  have hs : 0 ≤ UEC n + n * UES n := by positivity
  calc ((n : ℝ) * (30 * n) + 1) * (UEC n + n * UES n) ≤ 31 * (n : ℝ) ^ 2 * (UEC n + n * UES n) :=
        mul_le_mul_of_nonneg_right h31 hs
    _ = 31 * ((n : ℝ) ^ 2 * UEC n) + 31 * ((n : ℝ) ^ 3 * UES n) := by ring

theorem small_iso : Small (fun n => 1 - (1 - (1 / 2 : ℝ) ^ n) ^ n) := by
  refine small_of_le 1 1 (r := 1 / 2) (by norm_num) (by norm_num) (Eventually.of_forall fun n => ?_)
  have := one_sub_one_sub_pow_le (x := (1 / 2 : ℝ) ^ n) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) n
  simpa using this

theorem small_iso_half : Small (fun n => 1 - (1 - (1 / 2 : ℝ) ^ n) ^ (n / 2)) := by
  refine small_iso.mono (Eventually.of_forall fun n => ?_)
  have h0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ n := by
    have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have : (1 - (1 / 2 : ℝ) ^ n) ^ n ≤ (1 - (1 / 2 : ℝ) ^ n) ^ (n / 2) :=
    pow_le_pow_of_le_one h0 (by have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
                                linarith) (Nat.div_le_self n 2)
  linarith

/-- The miss probability of `K` uniform draws from a prime window. -/
theorem rho_pow_le (L k K : ℕ) (hL : 2 ≤ L) (hk : 2 * (L + k) ≤ 2 ^ k) :
    ((2 ^ (L + k) - (primeSet L k).card : ℝ) / 2 ^ (L + k)) ^ K ≤ Real.exp (-(K * (1 / (2 * (2 : ℝ) ^ k)))) := by
  set c := ((primeSet L k).card : ℝ)
  have hc := card_primeSet L k (by omega) hk
  have hcR : (2 : ℝ) ^ L - 2 ≤ c := by
    have : ((2 ^ L : ℕ) : ℝ) ≤ ((primeSet L k).card + 2 : ℕ) := by exact_mod_cast hc
    push_cast at this; linarith
  have hcU : c ≤ 2 ^ (L + k) := by
    have hsub : primeSet L k ⊆ (Finset.Ioc (2 ^ L) (2 ^ (L + k))) := by
      intro p hp; have hp := mem_primeSet hp; exact mem_Ioc.mpr ⟨hp.2.1, hp.2.2⟩
    have := card_le_card hsub
    rw [Nat.card_Ioc] at this
    have := this.trans (Nat.sub_le _ _)
    simp only [c]; exact_mod_cast this
  have h4 : (4 : ℝ) ≤ 2 ^ L := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
    linarith
  have hT : (0 : ℝ) < 2 ^ (L + k) := by positivity
  have hTe : (2 : ℝ) ^ (L + k) = 2 ^ L * 2 ^ k := pow_add _ _ _
  set z := 1 / (2 * (2 : ℝ) ^ k) with hz
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hρ : (2 ^ (L + k) - c) / 2 ^ (L + k) ≤ 1 - z := by
    rw [div_le_iff₀ hT, hz, hTe]
    field_simp
    nlinarith
  have hρ0 : 0 ≤ (2 ^ (L + k) - c) / 2 ^ (L + k) := div_nonneg (by linarith) hT.le
  exact (pow_le_pow_left₀ hρ0 hρ K).trans (one_sub_pow_le_exp hz0 hz1 K)

theorem small_prime : Small (fun n =>
    ((2 ^ ((par n).L0 + (par n).k0) - (primeSet (par n).L0 (par n).k0).card : ℝ) /
      2 ^ ((par n).L0 + (par n).k0)) ^ (par n).K0) := by
  refine small_exp 1 0 (c := 1 / 16) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop (2 ^ 20)] with n hn
  have hn0 : n ≠ 0 := by omega
  have h := rho_pow_le _ _ (par n).K0 (L0_two n hn) (hk0_par n hn)
  have hk : (2 : ℝ) ^ (par n).k0 ≤ 8 * n := by
    have := kp_le n hn0; rwa [par_kp, ← par_k0] at this
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hKz : (n : ℝ) / 16 ≤ ((par n).K0 : ℝ) * (1 / (2 * (2 : ℝ) ^ (par n).k0)) := by
    rw [par_K0]; push_cast
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : Real.exp (-(((par n).K0 : ℝ) * (1 / (2 * (2 : ℝ) ^ (par n).k0)))) ≤ (2 : ℝ) ^ (-(1 / 16 * (n : ℝ))) :=
    (Real.exp_le_exp.mpr (show -(((par n).K0 : ℝ) * (1 / (2 * (2 : ℝ) ^ (par n).k0))) ≤ -((n : ℝ) / 16) by
      linarith)).trans (by
      have := exp_neg_le_two ((n : ℝ) / 16) (by positivity)
      rwa [show (n : ℝ) / 16 = 1 / 16 * n by ring] at this ⊢)
  simpa using h.trans h2

/-- The low-deficiency total. -/
theorem low_total : ∀ᶠ n : ℕ in atTop,
    (1 - (1 - (1 / 2 : ℝ) ^ (par n).Kv) ^ n) + n / (((par n).Nv : ℝ) + 1) +
      ((2 ^ ((par n).L0 + (par n).k0) - (primeSet (par n).L0 (par n).k0).card : ℝ) /
        2 ^ ((par n).L0 + (par n).k0)) ^ (par n).K0 +
      ((n * (par n).Nv + 1 : ℕ) : ℝ) * (UEC n + n * UES n) ≤ 1 / 3 := by
  have hs := ((small_iso.add small_prime).add small_chk).eventually_le (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [hs] with n h
  simp only [par_Kv] at h ⊢
  have hN : (n : ℝ) / (((par n).Nv : ℝ) + 1) ≤ 1 / 30 := by
    rw [par_Nv]; push_cast
    rw [div_le_iff₀ (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  linarith

/-- The high-deficiency total (`Ahi = n/100`, `B₀ = n/111`). -/
theorem high_total : ∀ᶠ n : ℕ in atTop,
    (1 - (1 - (1 / 2 : ℝ) ^ (par n).Kp) ^ (n / 2)) + n / ((n : ℝ) / 100 - n / 111) ^ 2 ≤ 1 / 3 := by
  have hs := small_iso_half.eventually_le (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [hs, eventually_ge_atTop (2 ^ 24)] with n h hn
  simp only [par_Kp]
  have hnR : (2 ^ 24 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have e : (n : ℝ) / ((n : ℝ) / 100 - n / 111) ^ 2 = (11100 / 11) ^ 2 / n := by field_simp; ring
  have h2 : (11100 / 11 : ℝ) ^ 2 / n ≤ 1 / 12 := by
    rw [div_le_iff₀ hn0]; nlinarith
  rw [e]; linarith

theorem hcap_par (n : ℕ) : (2 : ℝ) ^ (((n - n / 2 : ℕ) : ℝ) - (n : ℝ) / 111) ≤ (par n).cap0 := by
  rw [par_cap0]; push_cast
  rw [X_natpow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h1 : ((n / 111 : ℕ) : ℝ) ≤ (n : ℝ) / 111 := Nat.cast_div_le
  have e1 : ((n - n / 2 - n / 111 : ℕ) : ℝ) = ((n - n / 2 : ℕ) : ℝ) - ((n / 111 : ℕ) : ℝ) := Nat.cast_sub (by omega)
  rw [e1]; linarith

theorem hAx_par (n : ℕ) (hn : 2 ^ 20 ≤ n) : (n : ℝ) / 100 / ((1000 : ℕ) : ℝ) ≤ xN n / 2 := by
  rw [xN_eq]; have := h_ge n
  have hnR : (2 ^ 20 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast; nlinarith

theorem hKb_par (n : ℕ) : 1000 * (par n).h ≤ n / 2 := by rw [par_h]; omega

end SS.Fast.Numbers
