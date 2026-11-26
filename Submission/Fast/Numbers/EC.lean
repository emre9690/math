import Submission.Fast.Numbers.Par

/-!
# The checksum's error bound vanishes

`ecBound (par n) (1/8)` is eventually below `C n^K 2^(-c n)`.
-/

open Filter Topology Finset SS.Fast.Checksum

namespace SS.Fast.Numbers

/-- `2^(e n)`. -/
noncomputable abbrev X (e : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (e * n)

theorem X_pos (e : ℝ) (n : ℕ) : 0 < X e n := by unfold X; positivity

theorem X_mul (e f : ℝ) (n : ℕ) : X e n * X f n = X (e + f) n := by
  unfold X; rw [← Real.rpow_add (by norm_num)]; ring_nf

theorem X_mono {e f : ℝ} (h : e ≤ f) (n : ℕ) : X e n ≤ X f n :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))

theorem X_natpow (k : ℕ) : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm

theorem two_pow_le_X {k : ℕ} {e : ℝ} {n : ℕ} (h : (k : ℝ) ≤ e * n) : (2 : ℝ) ^ k ≤ X e n := by
  rw [X_natpow]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem bd_X (e : ℝ) : Bd (X e) 1 0 e := Eventually.of_forall fun n => ⟨(X_pos e n).le, by simp [X]⟩

/-- `|Pat|` as a bound atom. -/
theorem card_Pat_X (n : ℕ) (hn : n ≠ 0) :
    (Fintype.card (Pat (par n).q (par n).d) : ℝ) ≤ X (e45) n := card_Pat_le n hn

/-- `2^(k d) ≤ 2^(k 2^55) n^(k 2^55)`. -/
theorem two_pow_kd (n : ℕ) (hn : n ≠ 0) (k : ℕ) :
    (2 : ℝ) ^ (k * (par n).d) ≤ (2 : ℝ) ^ (k * E55) * (n : ℝ) ^ (k * E55) := two_pow_dN_le_real n hn k

theorem card_Co_par (n : ℕ) : Fintype.card (Co (par n).q (par n).d (par n).s) = n := by
  simp only [Co, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact nn_par n

theorem card_LI (q d : ℕ) : Fintype.card (LI q d) = Fintype.card (Pat q d) * (Rmax d * (q * d)) := by
  simp only [LI, Fintype.card_prod, Fintype.card_fin]

theorem Nc_le (n : ℕ) : ((par n).Nc : ℝ) ≤ 2 * X (4873 / 10000) n := by
  rw [par_Nc]; push_cast
  rw [pow_succ, mul_comm]
  refine mul_le_mul_of_nonneg_left (two_pow_le_X ?_) (by norm_num)
  have : ((4873 * n / 10000 : ℕ) : ℝ) ≤ 4873 * n / 10000 := by
    rw [le_div_iff₀ (by norm_num)]
    have := Nat.div_mul_le_self (4873 * n) 10000
    exact_mod_cast this
  linarith

theorem Nc_ge (n : ℕ) : X (4873 / 10000) n ≤ ((par n).Nc : ℝ) := by
  rw [par_Nc]; push_cast
  rw [X_natpow]; unfold X
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have := Nat.lt_div_mul_add (a := 4873 * n) (show 0 < 10000 by norm_num)
  have h : (4873 * n : ℝ) < ((4873 * n / 10000 : ℕ) : ℝ) * 10000 + 10000 := by exact_mod_cast this
  push_cast; linarith

theorem Nc_pos (n : ℕ) : (0 : ℝ) < (par n).Nc := by rw [par_Nc]; positivity

/-! ## The first term: the samplers' failures -/

noncomputable def U1 (n : ℕ) : ℝ :=
  (n + X (e45) n * ((2 : ℝ) ^ (2 * E55) * (n : ℝ) ^ (2 * E55)) * n +
    X (e45) n * (2 * X (4873 / 10000) n)) * X (-1) n

theorem T1_le (n : ℕ) (hn : n ≠ 0) :
    1 - (1 - (1 / 2 : ℝ) ^ (par n).Kc) ^ (Fintype.card (Co (par n).q (par n).d (par n).s) +
      Fintype.card (LI (par n).q (par n).d) + Fintype.card (Pat (par n).q (par n).d × Fin (par n).Nc)) ≤ U1 n := by
  have hx0 : (0 : ℝ) ≤ (1 / 2) ^ (par n).Kc := by positivity
  have hx1 : ((1 : ℝ) / 2) ^ (par n).Kc ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine (one_sub_one_sub_pow_le hx0 hx1 _).trans ?_
  unfold U1
  have hK : ((1 : ℝ) / 2) ^ (par n).Kc = X (-1) n := by
    rw [par_Kc]; unfold X; rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]; ring_nf
  rw [hK]
  refine mul_le_mul_of_nonneg_right ?_ (X_pos _ _).le
  rw [card_Co_par, card_LI, Fintype.card_prod, Fintype.card_fin]
  simp only [Nat.cast_add, Nat.cast_mul]
  have hP := card_Pat_X n hn
  have hP0 : (0 : ℝ) ≤ Fintype.card (Pat (par n).q (par n).d) := Nat.cast_nonneg _
  have hR : (Rmax (par n).d : ℝ) ≤ (2 : ℝ) ^ (2 * E55) * (n : ℝ) ^ (2 * E55) := by
    unfold Rmax; push_cast; exact two_pow_kd n hn 2
  have hqd : ((par n).q : ℝ) * (par n).d ≤ n := by exact_mod_cast qd_le n
  have h1 : (Fintype.card (Pat (par n).q (par n).d) : ℝ) * ((Rmax (par n).d : ℝ) * ((par n).q * (par n).d)) ≤
      X (e45) n * ((2 : ℝ) ^ (2 * E55) * (n : ℝ) ^ (2 * E55)) * n := by
    rw [mul_assoc]
    exact mul_le_mul hP (mul_le_mul hR hqd (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by positivity)) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (X_pos _ _).le
  have h2 : (Fintype.card (Pat (par n).q (par n).d) : ℝ) * (par n).Nc ≤
      X (e45) n * (2 * X (4873 / 10000) n) :=
    mul_le_mul hP (Nc_le n) (by positivity) (X_pos _ _).le
  linarith

theorem bd_U1 : Bd U1 (1 + 2 ^ (2 * E55) + 2) (1 + (2 * E55 + 1)) (max (max 0 (e45))
    (e45 + 4873 / 10000) + -1) := by
  have a1 : Bd (fun n => (n : ℝ)) 1 1 0 := by simpa using bd_pow 1
  have a2 : Bd (fun n => X (e45) n * ((2 : ℝ) ^ (2 * E55) * (n : ℝ) ^ (2 * E55)) * n)
      (1 * (2 ^ (2 * E55) * 1) * 1) (0 + (0 + 2 * E55) + 1) (e45 + (0 + 0) + 0) :=
    ((bd_X _).mul ((bd_const ((2 : ℝ) ^ (2 * E55)) (by positivity)).mul (bd_pow _))).mul a1
  have a3 : Bd (fun n => X (e45) n * (2 * X (4873 / 10000) n)) (1 * (2 * 1)) (0 + (0 + 0))
      (e45 + (0 + 4873 / 10000)) := (bd_X _).mul ((bd_const 2 (by norm_num)).mul (bd_X _))
  have := ((a1.add a2).add a3).mul (bd_X (-1))
  refine (this.weaken ?_ ?_ ?_)
  · simp
  · simp
  · simp

theorem small_U1 : Small U1 := by
  refine bd_U1.small ?_
  have h := e45_le
  have h0 := e45_pos
  have : max (max 0 (e45)) (e45 + 4873 / 10000) < 1 :=
    max_lt (max_lt (by norm_num) (by linarith)) (by linarith)
  linarith


/-! ## The other terms -/

theorem εq_real : ((εq : ℚ) : ℝ) = 1 / 2 ^ 20 := by simp [εq]

theorem X_neg (e : ℝ) (n : ℕ) : X (-e) n = 1 / X e n := by
  unfold X; rw [neg_mul, Real.rpow_neg (by norm_num), one_div]

theorem q_le (n : ℕ) : ((par n).q : ℝ) * 2 ^ 55 ≤ n := by
  have h1 : (par n).q * 2 ^ 55 ≤ (par n).q * (par n).d := by
    apply Nat.mul_le_mul_left; rw [par_d, dN]; exact Nat.le_mul_of_pos_right _ (by omega)
  exact_mod_cast h1.trans (qd_le n)

theorem q_le_n (n : ℕ) : ((par n).q : ℝ) ≤ n := by
  have := q_le n; nlinarith [show (0 : ℝ) ≤ (par n).q from Nat.cast_nonneg _]

theorem exp_neg_le_two (y : ℝ) (hy : 0 ≤ y) : Real.exp (-y) ≤ (2 : ℝ) ^ (-y) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  have : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); linarith
  nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

/-- The bias term's exponential is tiny. -/
theorem bias_exp_le (n : ℕ) (hn : n ≠ 0) :
    Real.exp (-((2 : ℝ) ^ ((εq : ℝ) * (par n).d) / 2)) ≤ X (-3) n := by
  set L := Nat.log2 n
  have hd : ((εq : ℝ) * (par n).d) = ((2 ^ 35 * (L + 1) : ℕ) : ℝ) := by
    rw [εq_real, par_d, dN]; push_cast; ring
  have hn' : (n : ℝ) < 2 ^ (L + 1) := by exact_mod_cast Nat.lt_log2_self
  have hbig : (6 : ℝ) * n ≤ (2 : ℝ) ^ ((εq : ℝ) * (par n).d) / 2 := by
    rw [hd, Real.rpow_natCast]
    have h1 : L + 5 ≤ 2 ^ 35 * (L + 1) := by
      have a : 6 ≤ 2 ^ 35 := by norm_num
      calc L + 5 ≤ 6 * (L + 1) := by omega
        _ ≤ 2 ^ 35 * (L + 1) := Nat.mul_le_mul_right _ a
    have h2 : (2 : ℝ) ^ (L + 5) ≤ (2 : ℝ) ^ (2 ^ 35 * (L + 1)) := pow_le_pow_right₀ (by norm_num) h1
    have h3 : (2 : ℝ) ^ (L + 5) = 16 * 2 ^ (L + 1) := by
      rw [show L + 5 = (L + 1) + 4 by ring, pow_add]; ring
    rw [h3] at h2
    generalize (2 : ℝ) ^ (2 ^ 35 * (L + 1)) = Y at h2 ⊢
    generalize (2 : ℝ) ^ (L + 1) = Z at h2 hn'
    linarith
  calc Real.exp (-((2 : ℝ) ^ ((εq : ℝ) * (par n).d) / 2)) ≤ Real.exp (-(3 * n)) :=
        Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    _ ≤ (2 : ℝ) ^ (-(3 * n : ℝ)) := exp_neg_le_two _ (by positivity)
    _ = X (-3) n := by unfold X; ring_nf

noncomputable def U2 (n : ℕ) : ℝ := 192 * X (-(1 / 2 ^ 20)) n

noncomputable def U3 (n : ℕ) : ℝ :=
  128 * X (e45) n * (X (e45) n * X (1 / 2 ^ 20) n * 2 *
    X (4 / 2 ^ 20 + 1 / 2 ^ 55) n * X (-(11 / 10000)) n * (2 * ((2 : ℝ) ^ (1 * E55) * (n : ℝ) ^ (1 * E55))) *
    X (2000 / 4096) n * ((2 : ℝ) ^ (2 * E55) * (n : ℝ) ^ (2 * E55)) * X (-(4873 / 10000)) n)

noncomputable def U4 (n : ℕ) : ℝ := 128 * (X 2 n * (n * X (-3) n))

theorem t2_eq (n : ℕ) : (2 : ℝ) ^ (-((εq : ℝ) * nn (q := (par n).q) (d := (par n).d) (par n).s)) =
    X (-(1 / 2 ^ 20)) n := by
  rw [nn_par, εq_real]; unfold X; ring_nf

noncomputable def T3 (n : ℕ) : ℝ :=
    2 * (Fintype.card (Pat (par n).q (par n).d) : ℝ) *
        (Fintype.card (Pat (par n).q (par n).d) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := (par n).q) (d := (par n).d) (par n).s) * 2 *
          (2 : ℝ) ^ (4 * (εq : ℝ) * (par n).q * (par n).d + (par n).q) *
          (2 : ℝ) ^ (-((11 : ℝ) / 10000 * nn (q := (par n).q) (d := (par n).d) (par n).s)) *
          ((2 : ℝ) ^ (10 * (11 / 10000 * ((par n).s : ℝ))) + 1) *
          ((2 : ℝ) ^ ((2000 : ℝ) / 4096)) ^ ((par n).q * (par n).d) * 4 ^ (par n).s / (par n).Nc)

noncomputable def T4 (n : ℕ) : ℝ :=
    2 * (4 ^ ((par n).q * (par n).d + (par n).s) * ((par n).q *
      Real.exp (-((2 : ℝ) ^ ((εq : ℝ) * (par n).d) / 2))))

theorem t3_le (n : ℕ) (hn : n ≠ 0) : T3 n * 64 ≤ U3 n := by
  unfold T3
  rw [nn_par, εq_real]
  have hP := card_Pat_X n hn
  have hq0 : (0 : ℝ) ≤ (par n).q := Nat.cast_nonneg _
  have hqd : ((par n).q : ℝ) * (par n).d ≤ n := by exact_mod_cast qd_le n
  have hsd : ((par n).s : ℝ) ≤ (par n).d := by exact_mod_cast (s_lt n).le
  have f1 : (2 : ℝ) ^ (1 / 2 ^ 20 * (n : ℝ)) = X (1 / 2 ^ 20) n := rfl
  have f2 : (2 : ℝ) ^ (4 * (1 / 2 ^ 20 : ℝ) * (par n).q * (par n).d + (par n).q) ≤
      X (4 / 2 ^ 20 + 1 / 2 ^ 55) n := by
    unfold X; refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := q_le n
    have e : (4 / 2 ^ 20 + 1 / 2 ^ 55 : ℝ) * n = 4 / 2 ^ 20 * n + n / 2 ^ 55 := by ring
    rw [e]
    have : ((par n).q : ℝ) ≤ n / 2 ^ 55 := by rw [le_div_iff₀ (by positivity)]; exact this
    nlinarith
  have f3 : (2 : ℝ) ^ (-((11 : ℝ) / 10000 * n)) = X (-(11 / 10000)) n := by unfold X; ring_nf
  have f4 : (2 : ℝ) ^ (10 * (11 / 10000 * ((par n).s : ℝ))) + 1 ≤
      2 * ((2 : ℝ) ^ (1 * E55) * (n : ℝ) ^ (1 * E55)) := by
    have h1 : (2 : ℝ) ^ (10 * (11 / 10000 * ((par n).s : ℝ))) ≤ (2 : ℝ) ^ (1 * (par n).d) := by
      rw [X_natpow]; refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_; push_cast; linarith
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 * (par n).d) := one_le_pow₀ (by norm_num)
    have h3 := two_pow_kd n hn 1
    generalize (2 : ℝ) ^ (1 * (par n).d) = Y at h1 h2 h3
    generalize (2 : ℝ) ^ (1 * E55) * (n : ℝ) ^ (1 * E55) = Z at h3 ⊢
    generalize (2 : ℝ) ^ (10 * (11 / 10000 * ((par n).s : ℝ))) = W at h1 ⊢
    linarith
  have f5 : ((2 : ℝ) ^ ((2000 : ℝ) / 4096)) ^ ((par n).q * (par n).d) ≤ X (2000 / 4096) n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; unfold X
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_; push_cast; nlinarith
  have f6 : (4 : ℝ) ^ (par n).s ≤ (2 : ℝ) ^ (2 * E55) * (n : ℝ) ^ (2 * E55) := by
    refine le_trans ?_ (two_pow_kd n hn 2)
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (s_lt n).le
  have f7 : 1 / ((par n).Nc : ℝ) ≤ X (-(4873 / 10000)) n := by
    rw [X_neg]; exact one_div_le_one_div_of_le (X_pos _ _) (Nc_ge n)
  unfold U3
  rw [f1, f3, div_eq_mul_one_div _ ((par n).Nc : ℝ)]
  have hN0 : 0 ≤ 1 / ((par n).Nc : ℝ) := by have := Nc_pos n; positivity
  have hP0 : (0 : ℝ) ≤ Fintype.card (Pat (par n).q (par n).d) := Nat.cast_nonneg _
  have k1 := mul_le_mul hP (le_refl (X (1 / 2 ^ 20) n)) (X_pos _ _).le (X_pos _ _).le
  have k2 := mul_le_mul (mul_le_mul_of_nonneg_right k1 (by norm_num : (0:ℝ) ≤ 2)) f2 (by positivity)
    (by positivity)
  have k3 := mul_le_mul_of_nonneg_right k2 (X_pos (-(11 / 10000)) n).le
  have k4 := mul_le_mul k3 f4 (by positivity) (by positivity)
  have k5 := mul_le_mul k4 f5 (by positivity) (by positivity)
  have k6 := mul_le_mul k5 f6 (by positivity) (by positivity)
  have k7 := mul_le_mul k6 f7 hN0 (by positivity)
  have k8 := mul_le_mul_of_nonneg_left (mul_le_mul hP k7 (by positivity) (by positivity))
    (by norm_num : (0 : ℝ) ≤ 128)
  calc _ = 128 * (↑(Fintype.card (Pat (par n).q (par n).d)) *
        (↑(Fintype.card (Pat (par n).q (par n).d)) * X (1 / 2 ^ 20) n * 2 *
          2 ^ (4 * (1 / 2 ^ 20 : ℝ) * ↑(par n).q * ↑(par n).d + ↑(par n).q) * X (-(11 / 10000)) n *
          (2 ^ (10 * (11 / 10000 * ((par n).s : ℝ))) + 1) * (2 ^ ((2000 : ℝ) / 4096)) ^ ((par n).q * (par n).d) *
          4 ^ (par n).s * (1 / ↑(par n).Nc))) := by ring
    _ ≤ _ := k8
    _ = _ := by ring

theorem t4_le (n : ℕ) (hn : n ≠ 0) : T4 n * 64 ≤ U4 n := by
  unfold T4
  have g1 : (4 : ℝ) ^ ((par n).q * (par n).d + (par n).s) = X 2 n := by
    have : (par n).q * (par n).d + (par n).s = n := nn_par n
    rw [this]; unfold X; rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
  have g2 := bias_exp_le n hn
  unfold U4; rw [g1]
  have h1 := mul_le_mul (q_le_n n) g2 (Real.exp_pos _).le (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (X_pos 2 n).le
  have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 128)
  calc _ = 128 * (X 2 n * (↑(par n).q * Real.exp (-((2 : ℝ) ^ ((εq : ℝ) * (par n).d) / 2)))) := by ring
    _ ≤ _ := h3

theorem ecBound_le (n : ℕ) (hn : n ≠ 0) : ecBound (par n) (1 / 8) ≤ U1 n + (U2 n + U3 n + U4 n) := by
  unfold ecBound
  rw [show (2 * (4 ^ ((par n).q * (par n).d + (par n).s) * ((par n).q *
      Real.exp (-((2 : ℝ) ^ ((εq : ℝ) * (par n).d) / 2))))) = T4 n from rfl, show (2 * (Fintype.card (Pat (par n).q (par n).d) : ℝ) *
        (Fintype.card (Pat (par n).q (par n).d) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := (par n).q) (d := (par n).d) (par n).s) * 2 *
          (2 : ℝ) ^ (4 * (εq : ℝ) * (par n).q * (par n).d + (par n).q) *
          (2 : ℝ) ^ (-((11 : ℝ) / 10000 * nn (q := (par n).q) (d := (par n).d) (par n).s)) *
          ((2 : ℝ) ^ (10 * (11 / 10000 * ((par n).s : ℝ))) + 1) *
          ((2 : ℝ) ^ ((2000 : ℝ) / 4096)) ^ ((par n).q * (par n).d) * 4 ^ (par n).s / (par n).Nc)) = T3 n from rfl]
  refine add_le_add (T1_le n hn) ?_
  have hden : ((1 : ℝ) / 4 - 1 / 8) ^ 2 = 1 / 64 := by norm_num
  rw [hden, t2_eq]
  have h3 := t3_le n hn
  have h4 := t4_le n hn
  unfold U2
  have hA := X_pos (-(1 / 2 ^ 20)) n
  generalize X (-(1 / 2 ^ 20)) n = A at hA ⊢
  generalize U3 n = B at h3 ⊢
  generalize U4 n = C at h4 ⊢
  generalize T3 n = D at h3 ⊢
  generalize T4 n = F at h4 ⊢
  rw [div_div_eq_mul_div, div_one]
  linarith

theorem bd_U2 : Bd U2 192 0 (-(1 / 2 ^ 20)) := by
  have := (bd_const (192 : ℝ) (by norm_num)).mul (bd_X (-(1 / 2 ^ 20)))
  exact this.weaken (by norm_num) (by norm_num) (by norm_num)

theorem bd_U3 : Bd U3 (128 * 1 * (1 * 1 * 2 * 1 * 1 * (2 * (2 ^ (1 * E55) * 1)) * 1 * (2 ^ (2 * E55) * 1) * 1))
    (0 + 0 + (0 + 0 + 0 + 0 + 0 + (0 + (0 + 1 * E55)) + 0 + (0 + 2 * E55) + 0))
    (0 + e45 + (e45 + 1 / 2 ^ 20 + 0 + (4 / 2 ^ 20 + 1 / 2 ^ 55) + -(11 / 10000) + (0 + (0 + 0)) + 2000 / 4096 +
      (0 + 0) + -(4873 / 10000))) := by
  have c2 := bd_const (2 : ℝ) (by norm_num)
  have p1 := (bd_const ((2 : ℝ) ^ (1 * E55)) (by positivity)).mul (bd_pow (1 * E55))
  have p2 := (bd_const ((2 : ℝ) ^ (2 * E55)) (by positivity)).mul (bd_pow (2 * E55))
  exact ((bd_const (128 : ℝ) (by norm_num)).mul (bd_X e45)).mul
    (((((((((bd_X e45).mul (bd_X (1 / 2 ^ 20))).mul c2).mul (bd_X (4 / 2 ^ 20 + 1 / 2 ^ 55))).mul
      (bd_X (-(11 / 10000)))).mul (c2.mul p1)).mul (bd_X (2000 / 4096))).mul p2).mul (bd_X (-(4873 / 10000))))

theorem bd_U4 : Bd U4 (128 * (1 * (1 * 1))) (0 + (0 + (1 + 0))) (0 + (2 + (0 + -3))) := by
  have a1 : Bd (fun n => (n : ℝ)) 1 1 0 := by simpa using bd_pow 1
  exact (bd_const (128 : ℝ) (by norm_num)).mul ((bd_X 2).mul (a1.mul (bd_X (-3))))

/-- The checksum's bound, in monomial form. -/
noncomputable def UEC (n : ℕ) : ℝ := U1 n + (U2 n + U3 n + U4 n)

theorem bd_UEC : ∃ C K, Bd UEC C K (-(1 / 2 ^ 20)) := by
  have h := bd_U1.add ((bd_U2.add bd_U3).add bd_U4)
  refine ⟨_, _, h.weaken le_rfl le_rfl ?_⟩
  have h1 : e45 ≤ 1 / 2 ^ 40 := by rw [e45_eq]; norm_num
  have h2 := e45_pos
  have hm : max (max 0 e45) (e45 + 4873 / 10000) ≤ 1 / 2 :=
    max_le (max_le (by norm_num) (by linarith)) (by linarith)
  refine max_le (by linarith) (max_le (max_le le_rfl ?_) ?_)
  · norm_num; linarith
  · norm_num

theorem ecBound_le_UEC (n : ℕ) (hn : n ≠ 0) : ecBound (par n) (1 / 8) ≤ UEC n := ecBound_le n hn

end SS.Fast.Numbers
