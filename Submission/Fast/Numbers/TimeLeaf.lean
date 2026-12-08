import Submission.Fast.Numbers.TimeCost

/-!
# Growth rates of the single parameters
-/

open Filter Topology SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Numbers

theorem tmN_add' {f g : ℕ → ℕ} {a : ℝ} (hf : tmN f a) (hg : tmN g a) : tmN (fun n => f n + g n) a := by
  have := tmN_add hf hg; rwa [max_self] at this

theorem tm_log2_le (n : ℕ) : Nat.log2 n ≤ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact ((Nat.log2_lt h.ne').mpr Nat.lt_two_pow_self).le

theorem tmN_lin (a b : ℕ) : tmN (fun n => a * n + b) 0 := by
  have := tmN_add (tmN_mul (tmN_c a) tmN_id) (tmN_c b)
  simpa using this

theorem tmN_cpow (a k : ℕ) : tmN (fun n => a * n ^ k) 0 := by
  have := tmN_mul (tmN_c a) (tmN_npow k)
  simpa using this

theorem tm_q : tmN (fun n => (par n).q) 0 :=
  tmN_mono (fun n => by rw [par_q]; exact Nat.div_le_self _ _) tmN_id

theorem tm_d : tmN (fun n => (par n).d) 0 := by
  refine tmN_mono (fun n => ?_) (tmN_lin (2 ^ 55) (2 ^ 55))
  rw [par_d]; unfold dN
  have := tm_log2_le n
  nlinarith

theorem tm_log2 : tmN (fun n => Nat.log2 n) 0 := by
  exact tmN_mono tm_log2_le tmN_id

theorem tm_Rmax : tmN (fun n => Rmax (par n).d) 0 := by
  refine tmN_mono_ev ?_ (tmN_cpow (2 ^ (2 * E55)) (2 * E55))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := two_pow_dN_le n (by omega)
  unfold Rmax; rw [par_d]
  calc 2 ^ (2 * dN n) = (2 ^ dN n) ^ 2 := by rw [← pow_mul, mul_comm]
    _ ≤ ((2 * n) ^ E55) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * E55) * n ^ (2 * E55) := by rw [← pow_mul, mul_pow, mul_comm E55 2]

theorem tm_dN_atTop : Tendsto dN atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2 ^ b)] with n hn
  have hn0 : n ≠ 0 := fun h => by subst h; exact absurd hn (Nat.not_le.mpr (Nat.two_pow_pos b))
  have hlog : b ≤ Nat.log2 n := (Nat.le_log2 hn0).mpr hn
  unfold dN
  calc b ≤ Nat.log2 n + 1 := Nat.le_succ_of_le hlog
    _ ≤ 2 ^ 55 * (Nat.log2 n + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 55)

theorem tm_Cc3 : tmN (fun d => Cc d * (Cc d * Cc d)) 0 := by
  have hCc : tmN (fun d => Cc d) 0 := tmN_lin (2 ^ 26) 1
  have h := tmN_mul hCc (tmN_mul hCc hCc)
  rw [show (0 : ℝ) + (0 + 0) = 0 by norm_num] at h
  exact h

theorem tm_qd_le (n : ℕ) : (par n).q * (par n).d ≤ n := by
  rw [par_q, par_d]; exact Nat.div_mul_le_self n (dN n)

/-- Polynomially many labels per growing block give a subexponential pattern count. -/
theorem tm_nPat : tmN (fun n => nPat (par n).q (par n).d) 0 := by
  have h := tmN_blocks (f := fun d => Cc d * (Cc d * Cc d)) (q := fun n => (par n).q)
    (d := fun n => (par n).d) tm_Cc3 (by simpa only [par_d] using tm_dN_atTop) tm_qd_le
  unfold nPat
  exact h

/-- The per-block rounding factor has rate zero. -/
theorem tm_two_pow_q : tmN (fun n => 2 ^ (par n).q) 0 :=
  tmN_blocks (tmN_c 2) (by simpa only [par_d] using tm_dN_atTop) tm_qd_le

theorem tm_divd (n : ℕ) : ((n / dN n : ℕ) : ℝ) ≤ n / 2 ^ 55 := by
  have h1 : n / dN n ≤ n / 2 ^ 55 := Nat.div_le_div_left (by unfold dN; nlinarith) (by positivity)
  calc ((n / dN n : ℕ) : ℝ) ≤ ((n / 2 ^ 55 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := by have := Nat.cast_div_le (α := ℝ) (m := n) (n := 2 ^ 55); norm_num at this ⊢; exact this

theorem tm_CL : tmN (fun n => (par n).capL) tmAC := by
  have h1 := tmN_two_pow_lin (fun n => n / 2 ^ 20 + 1) (2 ^ 20) 1 0 (2 ^ 20) (by norm_num)
    (fun n => by omega)
  have h2 := tmN_two_pow_lin (fun n => 4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + 2)
    (10000 * 2 ^ 20) (4999 * 2 ^ 20 + 40000) 0 (4 * 10000 * 2 ^ 20) (by norm_num) (fun n => by omega)
  have h := tmN_mul (tmN_mul tm_nPat h1) (tmN_mul h2 tm_two_pow_q)
  refine tmN_le ?_ (tmN_mono (fun n => le_of_eq ?_) h)
  · unfold tmAC; norm_num
  · rw [par_capL, nPat, par_q, par_d]
    simp only [pow_add]
    ring

theorem tm_cap : tmN (fun n => (par n).cap) tmAC := by
  have := tmN_two_pow_lin (fun n => 4999 * n / 10000 + 1) 10000 4999 0 10000 (by norm_num) (fun n => by omega)
  refine tmN_le ?_ (tmN_mono (fun n => by rw [par_cap]) this)
  unfold tmAC; norm_num

theorem tm_Nc : tmN (fun n => (par n).Nc) tmAC := by
  have := tmN_two_pow_lin (fun n => 4873 * n / 10000 + 1) 10000 4873 0 10000 (by norm_num) (fun n => by omega)
  refine tmN_le ?_ (tmN_mono (fun n => by rw [par_Nc]) this)
  unfold tmAC; norm_num

theorem tm_cap0 : tmN (fun n => (par n).cap0) tmAC := by
  have := tmN_two_pow_lin (fun n => n - n / 2 - n / 111) 222 109 0 331 (by norm_num) (fun n => by omega)
  refine tmN_le ?_ (tmN_mono (fun n => by rw [par_cap0]) this)
  unfold tmAC; norm_num

theorem tm_Z : tmN tmZ tmAC := by
  have := tmN_two_pow_lin tmZe 4000 1006 0 12000 (by norm_num) (fun n => by unfold tmZe; rw [par_m]; omega)
  refine tmN_le ?_ (tmN_mono (fun n => le_refl _) this)
  unfold tmAC; norm_num

theorem tm_Rt : tmN tmRt tmAC := by
  have := tmN_two_pow_lin (fun n => ((par n).L' + (par n).k') / 2 + 1) 200000 94 100000 600000 (by norm_num)
    (fun n => by rw [par_Lp, par_kp]; omega)
  refine tmN_le ?_ (tmN_mono (fun n => le_refl _) this)
  unfold tmAC; norm_num

theorem tm_R0 : tmN tmR0 tmAC := by
  have := tmN_two_pow_lin (fun n => ((par n).L0 + (par n).k0) / 2 + 1) 20000 5003 10000 100000 (by norm_num)
    (fun n => by rw [par_L0, par_k0]; omega)
  refine tmN_le ?_ (tmN_mono (fun n => le_refl _) this)
  unfold tmAC; norm_num

theorem tm_HB : tmN tmHB tmAC := by
  have h1 := tmN_two_pow_lin (fun n => 4999 * n / 10000 + 1) 10000 4999 0 10000 (by norm_num) (fun n => by omega)
  have h2 := tmN_two_pow_lin (fun n => (par n).L0 + (par n).k0 - 11 * n / 10000) 10000 4992 10000 50000
    (by norm_num) (fun n => by rw [par_L0, par_k0]; omega)
  have := tmN_add (tmN_add h1 h2) (tmN_c 1)
  refine tmN_le ?_ (tmN_mono (fun n => le_refl _) this)
  unfold tmAC; norm_num

theorem tm_Fmax : tmN tmFmax tmAC := by
  have := tmN_mul (tmN_npow 6) tm_cap
  refine tmN_le (by simp) (tmN_mono (fun n => by unfold tmFmax; rw [par_Ntr]) this)

theorem tm_logCL : tmN (fun n => Nat.log 2 (par n).capL) 0 := tmN_log tmAC_nonneg tm_CL

/-- `n Fmax` and its logarithms. -/
theorem tm_LM : tmN (fun n => n * tmFmax n) tmAC := by
  have := tmN_mul tmN_id tm_Fmax
  simpa using this

theorem tm_logLM : tmN (fun n => Nat.log 2 (n * tmFmax n)) 0 := tmN_log tmAC_nonneg tm_LM

theorem tm_dcF : tmN (fun n => tmDcF (n * tmFmax n)) 0 := by
  have h2 : tmN (fun n => n * tmFmax n + 2) tmAC := by
    have := tmN_add tm_LM (tmN_c 2)
    exact tmN_le (by simp [tmAC_nonneg]) this
  have := tmN_add (tmN_mul (tmN_c 2) (tmN_add (tmN_log tmAC_nonneg h2) (tmN_c 1))) (tmN_c 12)
  simpa [tmDcF] using this

theorem tm_L : tmN tmL 0 := by
  exact tmN_add' tm_log2 (tmN_c 6)

theorem tm_Kb : tmN tmKb 0 := tmN_lin 2 10

theorem tm_Lc : tmN tmLc 0 := by
  exact tmN_mono (fun n => by simp [tmLc]) (tmN_cpow 2 1)

theorem tm_Lc2 : tmN tmLc2 0 := by
  refine tmN_mono (fun n => ?_) (tmN_add' (tmN_lin 3 3) tm_log2)
  unfold tmLc2; rw [par_Lp, par_kp]; omega

theorem tm_m : tmN (fun n => (par n).m) 0 := tmN_mono (fun n => by rw [par_m]; omega) (tmN_lin 1 0)
theorem tm_h : tmN (fun n => (par n).h) 0 := tmN_mono (fun n => by rw [par_h]; omega) (tmN_lin 1 0)
theorem tm_Ka : tmN (fun n => (par n).Ka) 0 := tmN_mono (fun n => by rw [par_Ka]) (tmN_npow 2)
theorem tm_K0 : tmN (fun n => (par n).K0) 0 := tmN_mono (fun n => by rw [par_K0]) (tmN_npow 2)
theorem tm_Ntr : tmN (fun n => (par n).Ntr) 0 := tmN_mono (fun n => by rw [par_Ntr]) (tmN_npow 6)
theorem tm_Kc : tmN (fun n => (par n).Kc) 0 := tmN_mono (fun n => by rw [par_Kc]) tmN_id
theorem tm_Kp : tmN (fun n => (par n).Kp) 0 := tmN_mono (fun n => by rw [par_Kp]) tmN_id
theorem tm_Kv : tmN (fun n => (par n).Kv) 0 := tmN_mono (fun n => by rw [par_Kv]) tmN_id
theorem tm_Nv : tmN (fun n => (par n).Nv) 0 := tmN_mono (fun n => by rw [par_Nv]; omega) (tmN_lin 30 0)
theorem tm_half : tmN (fun n => n / 2) 0 := tmN_mono (fun _ => Nat.div_le_self _ _) tmN_id

end SS.Fast.Numbers
