import Submission.Fast.Numbers.EC

/-!
# The carry stage's error bound, as `n → ∞`

The parameters of `par n` together with `x = 0.021 m`, `Bd = L₀ + k₀ + log₂ n + 3`, `S = (256/27)^h` and
`X = 2^m + 2·2^⌈(n-m)/2⌉ (77/25)^h` make `esBound` exponentially small for instances of bit length
`B ≤ 32 n 2^(n/2^16)`.
-/

open Filter Finset SS.Fast.Checksum

namespace SS.Fast.Numbers

theorem X_le_two_pow {k : ℕ} {e : ℝ} {n : ℕ} (h : e * n ≤ k) : X e n ≤ (2 : ℝ) ^ k := by
  rw [X_natpow]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem inv_two_pow_le_X {k : ℕ} {e : ℝ} {n : ℕ} (h : e * n ≤ k) : 1 / (2 : ℝ) ^ k ≤ X (-e) n := by
  rw [X_neg]; exact one_div_le_one_div_of_le (X_pos _ _) (X_le_two_pow h)

theorem two_rpow_le_X {y e : ℝ} {n : ℕ} (h : y ≤ e * n) : (2 : ℝ) ^ y ≤ X e n :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem base_pow_le_X {a : ℝ} (ha : 1 ≤ a) (K : ℕ) (hK : a ^ 100 ≤ (2 : ℝ) ^ K) {c : ℝ} (hc : 0 ≤ c)
    (k n : ℕ) (hk : (k : ℝ) ≤ c * n) : a ^ k ≤ X (K / 100 * c) n := by
  have ha0 : 0 ≤ a := by linarith
  have e1 : a ^ k = (a ^ (100 : ℕ)) ^ ((k : ℝ) / 100) := by
    rw [← Real.rpow_natCast a 100, ← Real.rpow_mul ha0, ← Real.rpow_natCast]; congr 1; push_cast; ring
  rw [e1]
  calc (a ^ (100 : ℕ)) ^ ((k : ℝ) / 100) ≤ ((2 : ℝ) ^ K) ^ ((k : ℝ) / 100) :=
        Real.rpow_le_rpow (by positivity) hK (by positivity)
    _ = (2 : ℝ) ^ ((K : ℝ) * ((k : ℝ) / 100)) := by
        rw [← Real.rpow_natCast 2 K, ← Real.rpow_mul (by norm_num)]
    _ ≤ X (K / 100 * c) n := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
        have h2 : (K : ℝ) * ((k : ℝ) / 100) = K / 100 * k := by ring
        rw [h2]
        have := mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ K / 100 by positivity)
        linarith)

/-! ## The parameters, as reals -/

theorem log2_small_aux : ∀ L, 20 ≤ L → 2000 * L ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ]; omega

theorem log2_small (n : ℕ) (hn : 2 ^ 20 ≤ n) : 2000 * Nat.log2 n ≤ n := by
  have hn0 : n ≠ 0 := by omega
  have h20 : 20 ≤ Nat.log2 n := (Nat.le_log2 hn0).mpr hn
  exact (log2_small_aux _ h20).trans (Nat.log2_self_le hn0)

theorem h_le (n : ℕ) : ((par n).h : ℝ) ≤ n / 2000 := by rw [par_h]; exact Nat.cast_div_le

theorem h_ge (n : ℕ) : (n : ℝ) / 2000 - 1 ≤ (par n).h := by
  rw [par_h]
  have : n < 2000 * (n / 2000) + 2000 := by omega
  have h' : (n : ℝ) < 2000 * ((n / 2000 : ℕ) : ℝ) + 2000 := by exact_mod_cast this
  linarith

theorem m_eq (n : ℕ) : (par n).m = 2 * (par n).h := by rw [par_m, par_h]

theorem Lp_le (n : ℕ) : ((par n).L' : ℝ) ≤ 94 / 100 * (par n).h := by
  rw [par_Lp, par_h]
  have : 100 * (47 * (2 * (n / 2000)) / 100) ≤ 94 * (n / 2000) := by omega
  have : (100 : ℝ) * ((47 * (2 * (n / 2000)) / 100 : ℕ) : ℝ) ≤ 94 * ((n / 2000 : ℕ) : ℝ) := by exact_mod_cast this
  linarith

theorem Lp_ge (n : ℕ) : 94 / 100 * ((par n).h : ℝ) - 1 ≤ (par n).L' := by
  rw [par_Lp, par_h]
  have : 94 * (n / 2000) < 100 * (47 * (2 * (n / 2000)) / 100) + 100 := by omega
  have : (94 : ℝ) * ((n / 2000 : ℕ) : ℝ) < 100 * ((47 * (2 * (n / 2000)) / 100 : ℕ) : ℝ) + 100 := by
    exact_mod_cast this
  linarith

theorem Lp_two (n : ℕ) (hn : 2 ^ 20 ≤ n) : 2 ≤ (par n).L' := by rw [par_Lp]; omega

theorem kp_le (n : ℕ) (hn : n ≠ 0) : (2 : ℝ) ^ (par n).k' ≤ 8 * n := by
  rw [par_kp, pow_add]
  have : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn
  have : ((2 ^ Nat.log2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast this
  push_cast at this; norm_num; linarith

theorem kp_ge (n : ℕ) : 4 * (n : ℝ) ≤ (2 : ℝ) ^ (par n).k' := by
  rw [par_kp]
  have : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have : ((n : ℕ) : ℝ) ≤ ((2 ^ (Nat.log2 n + 1) : ℕ) : ℝ) := by exact_mod_cast this.le
  push_cast at this
  rw [show Nat.log2 n + 3 = Nat.log2 n + 1 + 2 by ring, pow_add]; norm_num; linarith

theorem hk_ok (n : ℕ) (L : ℕ) (hL : L ≤ n) (hn : 2 ^ 20 ≤ n) : 2 * (L + (Nat.log2 n + 3)) ≤ 2 ^ (Nat.log2 n + 3) := by
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 := log2_small n hn
  rw [show Nat.log2 n + 3 = Nat.log2 n + 1 + 2 by ring, pow_add]
  omega

theorem L0_ge (n : ℕ) : X (5003 / 10000) n ≤ (2 : ℝ) ^ (par n).L0 := by
  apply X_le_two_pow
  rw [par_L0]
  have : 5003 * n < 10000 * (5003 * n / 10000 + 1) := by omega
  have : (5003 : ℝ) * n < 10000 * ((5003 * n / 10000 + 1 : ℕ) : ℝ) := by exact_mod_cast this
  linarith

theorem L0_two (n : ℕ) (hn : 2 ^ 20 ≤ n) : 2 ≤ (par n).L0 := by rw [par_L0]; omega

theorem cap_ge (n : ℕ) : X (4999 / 10000) n ≤ ((par n).cap : ℝ) := by
  rw [par_cap]; push_cast
  apply X_le_two_pow
  have : 4999 * n < 10000 * (4999 * n / 10000 + 1) := by omega
  have : (4999 : ℝ) * n < 10000 * ((4999 * n / 10000 + 1 : ℕ) : ℝ) := by exact_mod_cast this
  linarith

/-- The prime-window size of the deficiency bound. -/
def BdN (n : ℕ) : ℕ := (par n).L0 + (par n).k0 + Nat.log2 n + 3

theorem BdN_le (n : ℕ) (hn : 2 ^ 20 ≤ n) : BdN n ≤ n := by
  have := log2_small n hn
  unfold BdN; rw [par_L0, par_k0]; omega

theorem Lp_le_BdN (n : ℕ) : (par n).L' ≤ BdN n := by
  unfold BdN; rw [par_Lp, par_L0]; omega

theorem hBd_ok (n : ℕ) : 2 * (n : ℤ) * 2 ^ ((par n).L0 + (par n).k0) < 2 ^ BdN n := by
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : 2 * n * 2 ^ ((par n).L0 + (par n).k0) < 2 ^ BdN n := by
    unfold BdN
    rw [show (par n).L0 + (par n).k0 + Nat.log2 n + 3 = (par n).L0 + (par n).k0 + (Nat.log2 n + 1 + 2) by ring,
      pow_add (2 : ℕ) ((par n).L0 + (par n).k0), pow_add (2 : ℕ) (Nat.log2 n + 1)]
    have : 0 < 2 ^ ((par n).L0 + (par n).k0) := by positivity
    nlinarith
  exact_mod_cast h2

/-! ## The alias stage's success factors -/

theorem trialFac_ge (m L' k' K : ℕ) (hL' : 2 ≤ L') (hk : 2 * (L' + k') ≤ 2 ^ k') (N : ℝ) (hN : 4 ≤ N)
    (hmN : (m : ℝ) + 2 ≤ N) (hK1 : 4 * N ≤ (2 : ℝ) ^ K) (hK2 : 32 * (2 : ℝ) ^ k' ≤ K) :
    1 / 2 ≤ trialFac m L' k' K := by
  unfold trialFac
  set y := (1 / 2 : ℝ) ^ K with hy
  have hy0 : 0 ≤ y := by positivity
  have hyK : y * 2 ^ K = 1 := by rw [hy, ← mul_pow]; norm_num
  have hy1 : y ≤ 1 := by rw [hy]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hA : 3 / 4 ≤ (1 - y) ^ (m + 2) := by
    have h := one_sub_one_sub_pow_le hy0 hy1 (m + 2)
    push_cast at h
    have hyN : y * (4 * N) ≤ 1 := by nlinarith
    have : ((m : ℝ) + 2) * y ≤ 1 / 4 := by nlinarith
    linarith
  set c := ((primeSet L' k').card : ℝ)
  have hc := card_primeSet L' k' (by omega) hk
  have hcR : (2 : ℝ) ^ L' - 2 ≤ c := by
    have : ((2 ^ L' : ℕ) : ℝ) ≤ ((primeSet L' k').card + 2 : ℕ) := by exact_mod_cast hc
    push_cast at this; linarith
  have hcU : c ≤ 2 ^ (L' + k') := by
    have hsub : primeSet L' k' ⊆ (Finset.Ioc (2 ^ L') (2 ^ (L' + k'))) := by
      intro p hp; have hp := mem_primeSet hp; exact mem_Ioc.mpr ⟨hp.2.1, hp.2.2⟩
    have := card_le_card hsub
    rw [Nat.card_Ioc] at this
    have := this.trans (Nat.sub_le _ _)
    simp only [c]; exact_mod_cast this
  have h4 : (4 : ℝ) ≤ 2 ^ L' := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ L' := pow_le_pow_right₀ (by norm_num) hL'
    linarith
  have hT : (0 : ℝ) < 2 ^ (L' + k') := by positivity
  have hTe : (2 : ℝ) ^ (L' + k') = 2 ^ L' * 2 ^ k' := pow_add _ _ _
  set z := 1 / (2 * (2 : ℝ) ^ k') with hz
  have hk0 : (0 : ℝ) < 2 ^ k' := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
    linarith
  have hρ : (2 ^ (L' + k') - c) / 2 ^ (L' + k') ≤ 1 - z := by
    rw [div_le_iff₀ hT, hz, hTe]
    field_simp
    nlinarith
  have hρ0 : 0 ≤ (2 ^ (L' + k') - c) / 2 ^ (L' + k') := div_nonneg (by linarith) hT.le
  have hB : 2 / 3 ≤ 1 - ((2 ^ (L' + k') - c) / 2 ^ (L' + k')) ^ K := by
    have h1 := pow_le_pow_left₀ hρ0 hρ K
    have h2 := one_sub_pow_le_exp hz0 hz1 K
    have hKz : (16 : ℝ) ≤ K * z := by
      rw [hz]; rw [le_div_iff₀ (by positivity)] at *
      have : (16 : ℝ) * (2 * 2 ^ k') = 32 * 2 ^ k' := by ring
      rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    have h3 : Real.exp (-(K * z)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have := Real.add_one_le_exp (2 : ℝ); linarith
    linarith
  have h0 : (0 : ℝ) ≤ 2 / 3 := by norm_num
  calc (1 / 2 : ℝ) = 3 / 4 * (2 / 3) := by norm_num
    _ ≤ _ := mul_le_mul hA hB h0 (by positivity)

theorem choose_ratio_ge (m h : ℕ) (hm : m = 2 * h) : 1 / ((m : ℝ) + 1) ≤ (m.choose h : ℝ) / 2 ^ m := by
  have h1 := Nat.four_pow_le_two_mul_add_one_mul_central_binom h
  have h2 : ((4 ^ h : ℕ) : ℝ) ≤ (((2 * h + 1) * (2 * h).choose h : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  subst hm
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_mul]; push_cast; norm_num; linarith

theorem choose_ratio_le (m h : ℕ) : (m.choose h : ℝ) / 2 ^ m ≤ 1 := by
  rw [div_le_one (by positivity)]; exact_mod_cast Nat.choose_le_two_pow m h

theorem D_mul_le (h L' Bd : ℕ) (x : ℝ) (hL' : 2 ≤ L') (hLx : (L' : ℝ) ≤ h - x) :
    (((h : ℝ) + 1) / (2 : ℝ) ^ ((h : ℝ) - x) + Bd / (L' * ((2 : ℝ) ^ L' - 2))) * 2 ^ L' ≤ (h + 1) + 2 * Bd := by
  have h4 : (4 : ℝ) ≤ 2 ^ L' := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ L' := pow_le_pow_right₀ (by norm_num) hL'
    linarith
  have hL1 : (1 : ℝ) ≤ L' := by exact_mod_cast (show 1 ≤ L' by omega)
  have hp : (0 : ℝ) < 2 ^ ((h : ℝ) - x) := by positivity
  have hle : (2 : ℝ) ^ L' ≤ 2 ^ ((h : ℝ) - x) := by
    rw [X_natpow]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hLx
  have a1 : ((h : ℝ) + 1) / (2 : ℝ) ^ ((h : ℝ) - x) * 2 ^ L' ≤ h + 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    have : (0 : ℝ) ≤ h + 1 := by positivity
    nlinarith
  have hden : (0 : ℝ) < L' * ((2 : ℝ) ^ L' - 2) := by nlinarith
  have a2 : (Bd : ℝ) / (L' * ((2 : ℝ) ^ L' - 2)) * 2 ^ L' ≤ 2 * Bd := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hB : (0 : ℝ) ≤ Bd := Nat.cast_nonneg _
    have : (2 : ℝ) ^ L' ≤ 2 * (L' * ((2 : ℝ) ^ L' - 2)) := by nlinarith
    nlinarith
  rw [add_mul]; linarith

theorem cover_eq (m h L' k' Bd : ℕ) (x : ℝ) :
    coverLB m h L' k' Bd x = ((m.choose h : ℝ) / 2 ^ m) /
      (2 * ((h : ℝ) + 1) * ((((h : ℝ) + 1) / (2 : ℝ) ^ ((h : ℝ) - x) + Bd / (L' * ((2 : ℝ) ^ L' - 2))) *
        2 ^ L' * 2 ^ k')) := by
  unfold coverLB; rw [pow_add]; field_simp

theorem D_pos (h L' Bd : ℕ) (x : ℝ) (hL' : 2 ≤ L') :
    0 < ((h : ℝ) + 1) / (2 : ℝ) ^ ((h : ℝ) - x) + Bd / (L' * ((2 : ℝ) ^ L' - 2)) := by
  have h4 : (4 : ℝ) ≤ 2 ^ L' := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ L' := pow_le_pow_right₀ (by norm_num) hL'
    linarith
  have hL1 : (1 : ℝ) ≤ L' := by exact_mod_cast (show 1 ≤ L' by omega)
  have hden : (0 : ℝ) < L' * ((2 : ℝ) ^ L' - 2) := by nlinarith
  have : (0 : ℝ) ≤ Bd / (L' * ((2 : ℝ) ^ L' - 2)) := div_nonneg (Nat.cast_nonneg _) hden.le
  have : (0 : ℝ) < ((h : ℝ) + 1) / (2 : ℝ) ^ ((h : ℝ) - x) := by positivity
  linarith

theorem cover_ge (m h L' k' Bd : ℕ) (x : ℝ) (hm : m = 2 * h) (hL' : 2 ≤ L') (hLx : (L' : ℝ) ≤ h - x)
    (N : ℝ) (hhN : (h : ℝ) + 1 ≤ N) (hmN : (m : ℝ) + 1 ≤ N) (hBd : (Bd : ℝ) ≤ N) (hk : (2 : ℝ) ^ k' ≤ 8 * N) :
    1 / (48 * N ^ 4) ≤ coverLB m h L' k' Bd x := by
  rw [cover_eq]
  have hD := D_mul_le h L' Bd x hL' hLx
  have hD0 := D_pos h L' Bd x hL'
  set D := ((h : ℝ) + 1) / (2 : ℝ) ^ ((h : ℝ) - x) + Bd / (L' * ((2 : ℝ) ^ L' - 2))
  have hA := choose_ratio_ge m h hm
  have hN1 : (1 : ℝ) ≤ N := by have : (0 : ℝ) ≤ h := Nat.cast_nonneg _; linarith
  have hk0 : (0 : ℝ) < 2 ^ k' := by positivity
  have hL0 : (0 : ℝ) < 2 ^ L' := by positivity
  have hDL : D * 2 ^ L' ≤ 3 * N := by linarith
  have hDT : D * 2 ^ L' * 2 ^ k' ≤ 3 * N * (8 * N) :=
    mul_le_mul hDL hk (by positivity) (by linarith)
  have hden : 2 * ((h : ℝ) + 1) * (D * 2 ^ L' * 2 ^ k') ≤ 2 * N * (3 * N * (8 * N)) := by
    have : (0 : ℝ) ≤ 2 * ((h : ℝ) + 1) := by positivity
    calc 2 * ((h : ℝ) + 1) * (D * 2 ^ L' * 2 ^ k') ≤ 2 * ((h : ℝ) + 1) * (3 * N * (8 * N)) :=
          mul_le_mul_of_nonneg_left hDT this
      _ ≤ 2 * N * (3 * N * (8 * N)) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hA' : 1 / N ≤ (m.choose h : ℝ) / 2 ^ m :=
    le_trans (one_div_le_one_div_of_le (by positivity) hmN) hA
  calc 1 / (48 * N ^ 4) = (1 / N) / (2 * N * (3 * N * (8 * N))) := by field_simp; ring
    _ ≤ ((m.choose h : ℝ) / 2 ^ m) / (2 * ((h : ℝ) + 1) * (D * 2 ^ L' * 2 ^ k')) :=
        div_le_div₀ (by positivity) hA' (by positivity) hden

theorem cover_le_one (m h L' k' Bd : ℕ) (x : ℝ) (hL' : 2 ≤ L') (hLB : L' ≤ Bd) :
    coverLB m h L' k' Bd x ≤ 1 := by
  rw [cover_eq]
  have hD0 := D_pos h L' Bd x hL'
  set D := ((h : ℝ) + 1) / (2 : ℝ) ^ ((h : ℝ) - x) + Bd / (L' * ((2 : ℝ) ^ L' - 2)) with hDdef
  have h4 : (4 : ℝ) ≤ 2 ^ L' := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ L' := pow_le_pow_right₀ (by norm_num) hL'
    linarith
  have hL1 : (1 : ℝ) ≤ L' := by exact_mod_cast (show 1 ≤ L' by omega)
  have hLB' : (L' : ℝ) ≤ Bd := by exact_mod_cast hLB
  have hden : (0 : ℝ) < L' * ((2 : ℝ) ^ L' - 2) := by nlinarith
  have hD1 : (Bd : ℝ) / (L' * ((2 : ℝ) ^ L' - 2)) * 2 ^ L' ≥ 1 := by
    rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hden]; nlinarith
  have hD2 : D * 2 ^ L' ≥ 1 := by
    have : (0 : ℝ) ≤ ((h : ℝ) + 1) / (2 : ℝ) ^ ((h : ℝ) - x) := by positivity
    rw [hDdef, add_mul]; nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) L']
  have hk : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have hT : 1 ≤ D * 2 ^ L' * 2 ^ k' := by nlinarith
  have hh : (1 : ℝ) ≤ (h : ℝ) + 1 := by have : (0 : ℝ) ≤ h := Nat.cast_nonneg _; linarith
  have hA := choose_ratio_le m h
  have hA0 : (0 : ℝ) ≤ (m.choose h : ℝ) / 2 ^ m := by positivity
  rw [div_le_one (by positivity)]
  nlinarith

/-! ## The stage parameters at `n` -/

/-- The deficiency slack `x = 0.021 m`. -/
noncomputable def xN (n : ℕ) : ℝ := 21 * ((par n).m : ℝ) / 1000

theorem xN_eq (n : ℕ) : xN n = 42 / 1000 * ((par n).h : ℝ) := by
  unfold xN; rw [m_eq]; push_cast; ring

theorem hLx_par (n : ℕ) : ((par n).L' : ℝ) ≤ (par n).h - xN n := by
  rw [xN_eq]; have := Lp_le n; have : (0 : ℝ) ≤ (par n).h := Nat.cast_nonneg _; linarith

theorem h_big (n : ℕ) (hn : 2 ^ 20 ≤ n) : 500 ≤ (par n).h := by rw [par_h]; omega

theorem cover_par (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    1 / (48 * (n : ℝ) ^ 4) ≤ coverLB (par n).m (par n).h (par n).L' (par n).k' (BdN n) (xN n) := by
  have hn0 : n ≠ 0 := by omega
  apply cover_ge _ _ _ _ _ _ (m_eq n) (Lp_two n hn) (hLx_par n)
  · have : (par n).h + 1 ≤ n := by rw [par_h]; omega
    exact_mod_cast this
  · have : (par n).m + 1 ≤ n := by rw [par_m]; omega
    exact_mod_cast this
  · exact_mod_cast BdN_le n hn
  · exact kp_le n hn0

theorem cover_par_le (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    coverLB (par n).m (par n).h (par n).L' (par n).k' (BdN n) (xN n) ≤ 1 :=
  cover_le_one _ _ _ _ _ _ (Lp_two n hn) (Lp_le_BdN n)

theorem cover_par_pos (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    0 < coverLB (par n).m (par n).h (par n).L' (par n).k' (BdN n) (xN n) :=
  lt_of_lt_of_le (by have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
                     positivity) (cover_par n hn)

theorem hk'_par (n : ℕ) (hn : 2 ^ 20 ≤ n) : 2 * ((par n).L' + (par n).k') ≤ 2 ^ (par n).k' := by
  rw [par_kp]; exact hk_ok n _ (by rw [par_Lp]; omega) hn

theorem hk0_par (n : ℕ) (hn : 2 ^ 20 ≤ n) : 2 * ((par n).L0 + (par n).k0) ≤ 2 ^ (par n).k0 := by
  rw [par_k0]; exact hk_ok n _ (by rw [par_L0]; omega) hn

theorem trialFac_par (n : ℕ) (hn : 2 ^ 20 ≤ n) : 1 / 2 ≤ trialFac (par n).m (par n).L' (par n).k' (par n).Ka := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (2 ^ 20 : ℝ) ≤ n := by exact_mod_cast hn
  apply trialFac_ge _ _ _ _ (Lp_two n hn) (hk'_par n hn) n (by linarith)
  · have : (par n).m + 2 ≤ n := by rw [par_m]; omega
    exact_mod_cast this
  · rw [par_Ka]
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ (n + 2) ≤ 2 ^ (n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h3 : 4 * n ≤ 2 ^ (n ^ 2) := by rw [pow_add] at h2; omega
    exact_mod_cast h3
  · rw [par_Ka]; have := kp_le n hn0; push_cast; nlinarith

/-- The third term of `esBound`. -/
theorem es3_le (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    (2 : ℝ) ^ n * (1 - trialFac (par n).m (par n).L' (par n).k' (par n).Ka *
      (coverLB (par n).m (par n).h (par n).L' (par n).k' (BdN n) (xN n) / 2)) ^ (par n).Ntr ≤ X (-1) n := by
  have hnR : (2 ^ 20 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht := trialFac_par n hn
  have ht1 := trialFac_le_one (par n).m (par n).L' (par n).k' (par n).Ka
  have hc := cover_par n hn
  have hc1 := cover_par_le n hn
  set t := trialFac (par n).m (par n).L' (par n).k' (par n).Ka
  set c := coverLB (par n).m (par n).h (par n).L' (par n).k' (BdN n) (xN n)
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hy0 : 0 ≤ t * (c / 2) := by positivity
  have hy1 : t * (c / 2) ≤ 1 := by nlinarith
  have hy : 1 / (192 * (n : ℝ) ^ 4) ≤ t * (c / 2) := by
    have : 1 / (192 * (n : ℝ) ^ 4) = 1 / 2 * (1 / (48 * (n : ℝ) ^ 4) / 2) := by field_simp; ring
    rw [this]; exact mul_le_mul ht (by linarith) (by positivity) (by linarith)
  have h1 := one_sub_pow_le_exp hy0 hy1 (par n).Ntr
  rw [par_Ntr] at h1 ⊢
  have hk : (n : ℝ) ^ 2 / 192 ≤ ((n ^ 6 : ℕ) : ℝ) * (t * (c / 2)) := by
    push_cast
    have : (n : ℝ) ^ 2 / 192 = (n : ℝ) ^ 6 * (1 / (192 * (n : ℝ) ^ 4)) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hy (by positivity)
  have h2 : Real.exp (-(((n ^ 6 : ℕ) : ℝ) * (t * (c / 2)))) ≤ (2 : ℝ) ^ (-((n : ℝ) ^ 2 / 192)) :=
    (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_two _ (by positivity))
  have h3 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-((n : ℝ) ^ 2 / 192)) ≤ X (-1) n := by
    rw [X_natpow, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  calc (2 : ℝ) ^ n * (1 - t * (c / 2)) ^ (n ^ 6) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (-((n : ℝ) ^ 2 / 192)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ ≤ X (-1) n := h3

/-! ## The divisibility term and the first term of `esBound` -/

theorem m_le (n : ℕ) : ((par n).m : ℝ) ≤ n / 1000 := by
  rw [m_eq]; push_cast; have := h_le n; linarith

theorem m_ge (n : ℕ) : (n : ℝ) / 1000 - 2 ≤ (par n).m := by
  rw [m_eq]; push_cast; have := h_ge n; linarith

theorem beta_le (n : ℕ) (hn : 2 ^ 20 ≤ n) (B : ℕ) :
    (B : ℝ) / ((par n).L0 * ((2 : ℝ) ^ (par n).L0 - 2)) ≤ B * X (-(5003 / 10000)) n := by
  have hL := L0_two n hn
  have h4 : (4 : ℝ) ≤ 2 ^ (par n).L0 := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ (par n).L0 := pow_le_pow_right₀ (by norm_num) hL
    linarith
  have hL2 : (2 : ℝ) ≤ (par n).L0 := by exact_mod_cast hL
  have hden : (2 : ℝ) ^ (par n).L0 ≤ (par n).L0 * ((2 : ℝ) ^ (par n).L0 - 2) := by nlinarith
  have hX := L0_ge n
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  calc (B : ℝ) / ((par n).L0 * ((2 : ℝ) ^ (par n).L0 - 2)) ≤ B / X (5003 / 10000) n :=
        div_le_div_of_nonneg_left hB (X_pos _ _) (hX.trans hden)
    _ = B * X (-(5003 / 10000)) n := by rw [X_neg]; ring

theorem sum_choose_par (n : ℕ) :
    ∑ j ∈ range ((par n).m + 1), (n.choose j : ℝ) ≤ 2 * X (1 / 100 + 1 / 512) n := by
  set m := (par n).m
  have hmn : m ≤ n := by simp only [m]; rw [par_m]; omega
  have hS := sum_choose_le n m (1 / 1024) (by norm_num) (by norm_num) hmn
  set a := n / 512
  have hp : (1 / 2 : ℝ) ≤ (1 - 1 / 1024) ^ 512 := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 1024) by norm_num) 512
    norm_num at this ⊢; linarith
  have hq1 : (1 - 1 / 1024 : ℝ) ^ (512 * (a + 1)) ≤ (1 - 1 / 1024) ^ (n - m) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp only [a]; omega)
  have hq2 : (1 / 2 : ℝ) ^ (a + 1) ≤ (1 - 1 / 1024) ^ (512 * (a + 1)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) hp _
  have hpm : ((1 : ℝ) / 1024) ^ m = 1 / 2 ^ (10 * m) := by
    rw [pow_mul, div_pow, one_pow]; norm_num
  have hP : 1 / (2 : ℝ) ^ (10 * m) * (1 / 2) ^ (a + 1) ≤ (1 / 1024) ^ m * (1 - 1 / 1024) ^ (n - m) := by
    rw [hpm]; exact mul_le_mul_of_nonneg_left (hq2.trans hq1) (by positivity)
  have hU : (2 : ℝ) ^ (10 * m) * 2 ^ (a + 1) ≤ 2 * X (1 / 100 + 1 / 512) n := by
    have e1 : (2 : ℝ) ^ (10 * m) * 2 ^ (a + 1) = 2 * ((2 : ℝ) ^ (10 * m) * 2 ^ a) := by rw [pow_succ]; ring
    rw [e1, ← X_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul (two_pow_le_X _) (two_pow_le_X _) (by positivity) (X_pos _ _).le
    · have := m_le n; push_cast; linarith
    · have : (a : ℝ) ≤ n / 512 := by simp only [a]; exact Nat.cast_div_le
      linarith
  have hS0 : 0 ≤ ∑ j ∈ range (m + 1), (n.choose j : ℝ) := by positivity
  have hPpos : 0 < 1 / (2 : ℝ) ^ (10 * m) * (1 / 2) ^ (a + 1) := by positivity
  have key : (∑ j ∈ range (m + 1), (n.choose j : ℝ)) * (1 / (2 : ℝ) ^ (10 * m) * (1 / 2) ^ (a + 1)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hP hS0) hS
  have e : 1 / (2 : ℝ) ^ (10 * m) * (1 / 2) ^ (a + 1) = 1 / ((2 : ℝ) ^ (10 * m) * 2 ^ (a + 1)) := by
    rw [one_div_pow]; field_simp
  rw [e, mul_one_div, div_le_one (by positivity)] at key
  linarith

/-- The first term's monomial bound. -/
noncomputable def U5 (n : ℕ) (B : ℕ) : ℝ := (2 * X (1 / 100 + 1 / 512) n) ^ 2 * (B * X (-(5003 / 10000)) n)

theorem es1_le (n : ℕ) (hn : 2 ^ 20 ≤ n) (B : ℕ) :
    (∑ j ∈ range ((par n).m + 1), (n.choose j : ℝ)) ^ 2 *
      ((B : ℝ) / ((par n).L0 * ((2 : ℝ) ^ (par n).L0 - 2))) ≤ U5 n B := by
  have h1 := sum_choose_par n
  have h2 := beta_le n hn B
  have h0 : 0 ≤ ∑ j ∈ range ((par n).m + 1), (n.choose j : ℝ) := by positivity
  have hb : 0 ≤ (B : ℝ) / ((par n).L0 * ((2 : ℝ) ^ (par n).L0 - 2)) := by
    have := L0_two n hn
    have h4 : (4 : ℝ) ≤ 2 ^ (par n).L0 := by
      have : (2 : ℝ) ^ 2 ≤ 2 ^ (par n).L0 := pow_le_pow_right₀ (by norm_num) this
      linarith
    have hL2 : (2 : ℝ) ≤ (par n).L0 := by exact_mod_cast this
    exact div_nonneg (Nat.cast_nonneg _) (by nlinarith)
  unfold U5
  exact mul_le_mul (pow_le_pow_left₀ h0 h1 2) h2 hb (by positivity)

/-! ## The second term of `esBound` -/

/-- The pair-count bound `(256/27)^h`. -/
noncomputable def SN (n : ℕ) : ℝ := (256 / 27 : ℝ) ^ (par n).h

noncomputable def YN (n : ℕ) : ℝ := (2 : ℝ) ^ ((n - (par n).m + 1) / 2) * (77 / 25 : ℝ) ^ (par n).h

/-- The square-root bound `X ≥ √(4^m + 4·2^(n-m) S)`. -/
noncomputable def XN (n : ℕ) : ℝ := 2 ^ (par n).m + 2 * YN n

theorem hS_par (n : ℕ) : ∀ k ≤ (par n).h,
    (((par n).m.choose k * (par n).m.choose ((par n).h - k) : ℕ) : ℝ) ≤ SN n := by
  intro k hk; push_cast; rw [m_eq]; exact choose_pair_le _ k hk

theorem XN_nonneg (n : ℕ) : 0 ≤ XN n := by unfold XN YN; positivity

theorem hX_par (n : ℕ) : (4 : ℝ) ^ (par n).m + 4 * (2 ^ (n - (par n).m) * SN n) ≤ XN n ^ 2 := by
  unfold XN YN SN
  set m := (par n).m
  set h := (par n).h
  have e1 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have h1 : (2 : ℝ) ^ (n - m) ≤ ((2 : ℝ) ^ ((n - m + 1) / 2)) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (256 / 27 : ℝ) ^ h ≤ ((77 / 25 : ℝ) ^ h) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h3 : (2 : ℝ) ^ (n - m) * (256 / 27 : ℝ) ^ h ≤ ((2 : ℝ) ^ ((n - m + 1) / 2) * (77 / 25 : ℝ) ^ h) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : (0 : ℝ) ≤ 2 ^ m * ((2 : ℝ) ^ ((n - m + 1) / 2) * (77 / 25 : ℝ) ^ h) := by positivity
  rw [e1]; nlinarith

theorem two_pow_nm_le (n : ℕ) : (2 : ℝ) ^ (n - (par n).m) ≤ 4 * X (999 / 1000) n := by
  have hmn : (par n).m ≤ n := by rw [par_m]; omega
  have hm := m_ge n
  have e : (2 : ℝ) ^ (n - (par n).m) * 1 ≤ 2 ^ 2 * X (999 / 1000) n := by
    rw [mul_one]
    calc (2 : ℝ) ^ (n - (par n).m) ≤ 2 ^ (2 : ℝ) * X (999 / 1000) n := by
          rw [X, ← Real.rpow_add (by norm_num), X_natpow]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [Nat.cast_sub hmn]; linarith
      _ = 2 ^ 2 * X (999 / 1000) n := by norm_num
  linarith

theorem SN_le (n : ℕ) : SN n ≤ X (325 / 100 * (1 / 2000)) n := by
  unfold SN
  have hb : (256 / 27 : ℝ) ^ 100 ≤ (2 : ℝ) ^ 325 := by
    rw [show (100 : ℕ) = 20 * 5 by rfl, show (325 : ℕ) = 65 * 5 by rfl, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 5
  apply base_pow_le_X (by norm_num) 325 hb (by norm_num)
  have := h_le n; linarith

/-- The exponent of `X`. -/
noncomputable def eX : ℝ := 4995 / 10000 + 163 / 100 * (1 / 2000)

theorem XN_le (n : ℕ) : XN n ≤ 9 * X eX n := by
  unfold XN YN
  have hm := m_ge n
  have hmn : (par n).m ≤ n := by rw [par_m]; omega
  have a1 : (2 : ℝ) ^ (par n).m ≤ X eX n := by
    apply two_pow_le_X; have := m_le n; unfold eX
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have a2 : (2 : ℝ) ^ ((n - (par n).m + 1) / 2) ≤ 4 * X (4995 / 10000) n := by
    have hk : (((n - (par n).m + 1) / 2 : ℕ) : ℝ) ≤ 4995 / 10000 * n + 2 := by
      have : 2 * ((n - (par n).m + 1) / 2) ≤ n - (par n).m + 1 := Nat.mul_div_le _ _
      have : (2 : ℝ) * (((n - (par n).m + 1) / 2 : ℕ) : ℝ) ≤ ((n - (par n).m + 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_add, Nat.cast_sub hmn] at this; push_cast at this; linarith
    calc (2 : ℝ) ^ ((n - (par n).m + 1) / 2) ≤ 2 ^ (2 : ℝ) * X (4995 / 10000) n := by
          rw [X, ← Real.rpow_add (by norm_num), X_natpow]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 * X (4995 / 10000) n := by norm_num
  have a3 : (77 / 25 : ℝ) ^ (par n).h ≤ X (163 / 100 * (1 / 2000)) n :=
    base_pow_le_X (by norm_num) 163 (by norm_num) (by norm_num) _ n (by have := h_le n; linarith)
  have a4 : (2 : ℝ) ^ ((n - (par n).m + 1) / 2) * (77 / 25 : ℝ) ^ (par n).h ≤ 4 * X eX n := by
    calc _ ≤ 4 * X (4995 / 10000) n * X (163 / 100 * (1 / 2000)) n := mul_le_mul a2 a3 (by positivity) (by positivity)
      _ = 4 * X eX n := by rw [mul_assoc, X_mul]; rfl
  linarith

theorem D_par_le (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    ((((par n).h : ℝ) + 1) / (2 : ℝ) ^ (((par n).h : ℝ) - xN n) +
      (BdN n : ℝ) / ((par n).L' * ((2 : ℝ) ^ (par n).L' - 2))) ≤ 10 * n * X (-(47 / 100000)) n := by
  have hL := Lp_two n hn
  have h4 : (4 : ℝ) ≤ 2 ^ (par n).L' := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ (par n).L' := pow_le_pow_right₀ (by norm_num) hL
    linarith
  have hL1 : (1 : ℝ) ≤ (par n).L' := by exact_mod_cast (show 1 ≤ (par n).L' by omega)
  have hBd : (BdN n : ℝ) ≤ n := by exact_mod_cast BdN_le n hn
  have hh1 : ((par n).h : ℝ) + 1 ≤ n := by
    have : (par n).h + 1 ≤ n := by rw [par_h]; omega
    exact_mod_cast this
  have hhg := h_ge n
  -- first part
  have b1 : 1 / (2 : ℝ) ^ (((par n).h : ℝ) - xN n) ≤ 2 * X (-(47 / 100000)) n := by
    rw [xN_eq, one_div, ← Real.rpow_neg (by norm_num), X]
    calc (2 : ℝ) ^ (-(((par n).h : ℝ) - 42 / 1000 * (par n).h)) ≤ 2 ^ ((1 : ℝ) + -(47 / 100000) * n) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * 2 ^ (-(47 / 100000) * (n : ℝ)) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have p1 : (((par n).h : ℝ) + 1) / (2 : ℝ) ^ (((par n).h : ℝ) - xN n) ≤ n * (2 * X (-(47 / 100000)) n) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hh1 b1 (by positivity) (by positivity)
  -- second part
  have hLg := Lp_ge n
  have b2 : 1 / (2 : ℝ) ^ (par n).L' ≤ 4 * X (-(47 / 100000)) n := by
    rw [X_natpow, one_div, ← Real.rpow_neg (by norm_num), X]
    calc (2 : ℝ) ^ (-((par n).L' : ℝ)) ≤ 2 ^ ((2 : ℝ) + -(47 / 100000) * n) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 * 2 ^ (-(47 / 100000) * (n : ℝ)) := by rw [Real.rpow_add (by norm_num)]; norm_num
  have hden : (0 : ℝ) < (par n).L' * ((2 : ℝ) ^ (par n).L' - 2) := by nlinarith
  have p2 : (BdN n : ℝ) / ((par n).L' * ((2 : ℝ) ^ (par n).L' - 2)) ≤ n * (8 * X (-(47 / 100000)) n) := by
    have hle : (2 : ℝ) ^ (par n).L' / 2 ≤ (par n).L' * ((2 : ℝ) ^ (par n).L' - 2) := by nlinarith
    have hB0 : (0 : ℝ) ≤ BdN n := Nat.cast_nonneg _
    calc (BdN n : ℝ) / ((par n).L' * ((2 : ℝ) ^ (par n).L' - 2)) ≤ (BdN n : ℝ) / ((2 : ℝ) ^ (par n).L' / 2) :=
          div_le_div_of_nonneg_left hB0 (by positivity) hle
      _ = BdN n * 2 * (1 / (2 : ℝ) ^ (par n).L') := by field_simp
      _ ≤ n * 2 * (4 * X (-(47 / 100000)) n) := mul_le_mul (by linarith) b2 (by positivity) (by positivity)
      _ = n * (8 * X (-(47 / 100000)) n) := by ring
  nlinarith

/-- The second term's monomial bound (for an instance bound `B`). -/
noncomputable def U6 (n : ℕ) (B : ℝ) : ℝ :=
  320 * (n : ℝ) ^ 4 * (18 * X eX n + 4 * X (999 / 1000) n * X (325 / 100 * (1 / 2000)) n *
    (B * X (-(5003 / 10000)) n)) * (X (-(47 / 100000)) n * X (-(4999 / 10000)) n)

theorem es2_le (n : ℕ) (hn : 2 ^ 20 ≤ n) (B : ℕ) :
    (2 * XN n + 2 ^ (n - (par n).m) * SN n * (B / ((par n).L0 * ((2 : ℝ) ^ (par n).L0 - 2)))) /
      (2 ^ (par n).L' * (par n).cap) /
      (coverLB (par n).m (par n).h (par n).L' (par n).k' (BdN n) (xN n) / 2) ≤ U6 n B := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (2 ^ 20 : ℝ) ≤ n := by exact_mod_cast hn
  rw [cover_eq]
  have hD0 := D_pos (par n).h (par n).L' (BdN n) (xN n) (Lp_two n hn)
  have hD := D_par_le n hn
  set D := (((par n).h : ℝ) + 1) / (2 : ℝ) ^ (((par n).h : ℝ) - xN n) +
      (BdN n : ℝ) / ((par n).L' * ((2 : ℝ) ^ (par n).L' - 2))
  set A := ((par n).m.choose (par n).h : ℝ) / 2 ^ (par n).m
  have hA := choose_ratio_ge _ _ (m_eq n)
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hcap := cap_ge n
  have hcap0 : (0 : ℝ) < (par n).cap := lt_of_lt_of_le (X_pos _ _) hcap
  set β := (B : ℝ) / ((par n).L0 * ((2 : ℝ) ^ (par n).L0 - 2))
  have hβ := beta_le n hn B
  have hβ0 : 0 ≤ β := by
    have hL2 : (2 : ℝ) ≤ (par n).L0 := by exact_mod_cast L0_two n hn
    have h4 : (4 : ℝ) ≤ 2 ^ (par n).L0 := by
      have : (2 : ℝ) ^ 2 ≤ 2 ^ (par n).L0 := pow_le_pow_right₀ (by norm_num) (L0_two n hn)
      linarith
    exact div_nonneg (Nat.cast_nonneg _) (by nlinarith)
  set num := 2 * XN n + 2 ^ (n - (par n).m) * SN n * β
  have hnum0 : 0 ≤ num := by
    have h1 := XN_nonneg n
    have h2 : (0 : ℝ) ≤ 2 ^ (n - (par n).m) * SN n := by unfold SN; positivity
    exact add_nonneg (by linarith) (mul_nonneg h2 hβ0)
  have hnum : num ≤ 18 * X eX n + 4 * X (999 / 1000) n * X (325 / 100 * (1 / 2000)) n *
      (B * X (-(5003 / 10000)) n) := by
    have a1 := XN_le n
    have a2 := two_pow_nm_le n
    have a3 := SN_le n
    have a4 : 2 ^ (n - (par n).m) * SN n ≤ 4 * X (999 / 1000) n * X (325 / 100 * (1 / 2000)) n := by
      unfold SN at *; exact mul_le_mul a2 a3 (by positivity) (by positivity)
    have a5 : 2 ^ (n - (par n).m) * SN n * β ≤ 4 * X (999 / 1000) n * X (325 / 100 * (1 / 2000)) n *
        (B * X (-(5003 / 10000)) n) := mul_le_mul a4 hβ hβ0 (by positivity)
    simp only [num]; linarith
  have e : num / (2 ^ (par n).L' * (par n).cap) / (A / (2 * (((par n).h : ℝ) + 1) * (D * 2 ^ (par n).L' * 2 ^ (par n).k')) / 2)
      = num * (4 * (((par n).h : ℝ) + 1) * D * 2 ^ (par n).k') * (1 / (A * (par n).cap)) := by
    field_simp; ring
  rw [e]
  have hh1 : ((par n).h : ℝ) + 1 ≤ n := by
    have : (par n).h + 1 ≤ n := by rw [par_h]; omega
    exact_mod_cast this
  have hm1 : ((par n).m : ℝ) + 1 ≤ n := by
    have : (par n).m + 1 ≤ n := by rw [par_m]; omega
    exact_mod_cast this
  have hk := kp_le n hn0
  have hinv : 1 / (A * (par n).cap) ≤ n * X (-(4999 / 10000)) n := by
    have h1 : 1 / (n : ℝ) ≤ A := le_trans (one_div_le_one_div_of_le (by positivity) hm1) hA
    have h2 : X (4999 / 10000) n / n ≤ A * (par n).cap := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul h1 hcap (X_pos _ _).le hA0.le
    calc 1 / (A * (par n).cap) ≤ 1 / (X (4999 / 10000) n / n) :=
          one_div_le_one_div_of_le (div_pos (X_pos _ _) (by linarith)) h2
      _ = n * X (-(4999 / 10000)) n := by rw [X_neg]; field_simp
  have hF : 4 * (((par n).h : ℝ) + 1) * D * 2 ^ (par n).k' ≤ 4 * n * (10 * n * X (-(47 / 100000)) n) * (8 * n) := by
    have : (0 : ℝ) ≤ 4 * (((par n).h : ℝ) + 1) := by positivity
    apply mul_le_mul (mul_le_mul (by linarith) hD hD0.le (by positivity)) hk (by positivity) (by positivity)
  have hF0 : 0 ≤ 4 * (((par n).h : ℝ) + 1) * D * 2 ^ (par n).k' := by positivity
  calc num * (4 * (((par n).h : ℝ) + 1) * D * 2 ^ (par n).k') * (1 / (A * (par n).cap))
      ≤ (18 * X eX n + 4 * X (999 / 1000) n * X (325 / 100 * (1 / 2000)) n * (B * X (-(5003 / 10000)) n)) *
          (4 * n * (10 * n * X (-(47 / 100000)) n) * (8 * n)) * (n * X (-(4999 / 10000)) n) :=
        mul_le_mul (mul_le_mul hnum hF hF0 (by positivity)) hinv (by positivity) (by positivity)
    _ = U6 n B := by unfold U6; ring

/-! ## The whole stage bound -/

/-- The instance-size bound on the fast path: `B ≤ 32 n 2^(n/2^16)`. -/
noncomputable def Bmax (n : ℕ) : ℝ := 32 * n * X (1 / 65536) n

noncomputable def U5r (n : ℕ) (B : ℝ) : ℝ := (2 * X (1 / 100 + 1 / 512) n) ^ 2 * (B * X (-(5003 / 10000)) n)

/-- The stage's error bound in monomial form. -/
noncomputable def UES (n : ℕ) : ℝ := U5r n (Bmax n) + U6 n (Bmax n) + X (-1) n

theorem esBound_le (n : ℕ) (hn : 2 ^ 20 ≤ n) (B : ℕ) (hB : (B : ℝ) ≤ Bmax n) :
    esBound (n := n) (par n) B (BdN n) (xN n) (SN n) (XN n) ≤ UES n := by
  unfold esBound UES
  have h1 := es1_le n hn B
  have h2 := es2_le n hn B
  have h3 := es3_le n hn
  have m5 : U5 n B ≤ U5r n (Bmax n) := by
    unfold U5 U5r; gcongr
  have m6 : U6 n B ≤ U6 n (Bmax n) := by
    unfold U6; gcongr
  linarith

theorem Bd.congr {f g : ℕ → ℝ} {C : ℝ} {K : ℕ} {e : ℝ} (hg : Bd g C K e) (h : ∀ n, f n = g n) :
    Bd f C K e := by
  unfold Bd at *
  filter_upwards [hg] with n hn; rw [h n]; exact hn

theorem bd_id : Bd (fun n => (n : ℝ)) 1 1 0 := by simpa using bd_pow 1

theorem small_UES : Small UES := by
  have bB := ((bd_const (32 : ℝ) (by norm_num)).mul bd_id).mul (bd_X (1 / 65536))
  have b5 := (((bd_const (2 : ℝ) (by norm_num)).mul (bd_X (1 / 100 + 1 / 512))).mul
    ((bd_const (2 : ℝ) (by norm_num)).mul (bd_X (1 / 100 + 1 / 512)))).mul (bB.mul (bd_X (-(5003 / 10000))))
  have b6 := (((bd_const (320 : ℝ) (by norm_num)).mul (bd_pow 4)).mul
    (((bd_const (18 : ℝ) (by norm_num)).mul (bd_X eX)).add
      ((((bd_const (4 : ℝ) (by norm_num)).mul (bd_X (999 / 1000))).mul (bd_X (325 / 100 * (1 / 2000)))).mul
        (bB.mul (bd_X (-(5003 / 10000))))))).mul ((bd_X (-(47 / 100000))).mul (bd_X (-(4999 / 10000))))
  have b := ((b5.add b6).add (bd_X (-1)))
  have b' := b.congr (f := UES) (fun n => by unfold UES U5r U6 Bmax; ring)
  refine b'.small ?_
  simp only [eX, max_lt_iff]; norm_num

end SS.Fast.Numbers
