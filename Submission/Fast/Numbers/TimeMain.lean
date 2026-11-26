import Submission.Fast.Numbers.TimeLeaf
import Submission.Fast.Alias.Balance

/-!
# The whole-run time bound

`tm_bigO`: `BigO (tmT B N0 Ci) (49995/100000)` for every constant `B`, threshold `N0`, and init cost `Ci` of rate
`0.4999`. The rate of `tmT` is `0.4999 + 6/2^20 + 2^(-45) < 0.49995`.
-/

open Filter Topology SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Numbers

theorem tm_max_add (a b c : ℝ) : max a b + c = max (a + c) (b + c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left h, max_eq_left (by linarith)]

theorem tm_add_max (a b c : ℝ) : c + max a b = max (c + a) (c + b) := by
  rw [add_comm, tm_max_add, add_comm a, add_comm b]

theorem tmN_up {f : ℕ → ℕ} {a b : ℝ} (hf : tmN f a) (hab : a ≤ b) : tmN f b := tmN_le hab hf

/-- Build a rate from the leaves in the context. -/
macro "tm_go" : tactic =>
  `(tactic| repeat (first | with_reducible assumption | with_reducible exact tmN_c _ |
      with_reducible exact tmN_id | with_reducible apply tmN_add | with_reducible apply tmN_mul))

/-- Close a rate inequality built by `tm_go`. -/
macro "tm_ineq" : tactic =>
  `(tactic| (simp only [tm_max_add, tm_add_max, add_zero, zero_add]
             repeat' apply max_le
             all_goals linarith [tmAC_nonneg, e45_pos]))

theorem tm_cvB : tmN (fun n => tmCvB (par n).q (par n).d n (tmL n)) 0 := by
  have hq := tm_q; have hd := tm_d; have hR := tm_Rmax; have hL := tm_L
  unfold tmCvB
  apply tmN_up
  · tm_go
  · tm_ineq

theorem tm_vtB : tmN (fun n => tmVtB (par n).q (par n).d n (tmL n) (par n).Nc (par n).Kc (tmKb n) (tmLc n)
    (par n).capL (tmHB n)) tmAC := by
  have hq := tm_q; have hd := tm_d; have hR := tm_Rmax; have hL := tm_L; have hN := tm_Nc; have hK := tm_Kc
  have hKb := tm_Kb; have hLc := tm_Lc; have hCL := tm_CL; have hlCL := tm_logCL; have hHB := tm_HB
  have hcv := tm_cvB
  unfold tmVtB
  apply tmN_up
  · tm_go
  · tm_ineq

theorem tm_chkB : tmN (fun n => tmChkB (par n).q (par n).d n (tmL n) (par n).Nc (par n).Kc (tmKb n) (tmLc n)
    (par n).capL (tmHB n)) (tmAC + e45) := by
  have hq := tm_q; have hd := tm_d; have hR := tm_Rmax; have hN := tm_Nc; have hK := tm_Kc
  have hLc := tm_Lc; have hP := tm_nPat; have hv := tm_vtB
  unfold tmChkB tmPatB nLI
  apply tmN_up
  · tm_go
  · tm_ineq

theorem tm_Cout : tmN tmCout tmAC := by
  have hZ := tm_Z; have hc := tm_cap
  unfold tmCout
  apply tmN_up
  · tm_go
  · tm_ineq

theorem tm_tgSB : tmN (fun n => tmTgSB n (par n).m (par n).h (par n).Ka (tmLc2 n) (tmRt n) (par n).Ntr (tmCout n))
    tmAC := by
  have hm := tm_m; have hKa := tm_Ka; have hLc := tm_Lc2; have hR := tm_Rt; have hN := tm_Ntr; have hC := tm_Cout
  unfold tmTgSB
  apply tmN_up
  · tm_go
  · tm_ineq

theorem tm_tgVB : tmN (fun n => tmTgVB n (n * tmFmax n)) tmAC := by
  have hLM := tm_LM; have hl := tm_logLM; have hd := tm_dcF
  unfold tmTgVB
  apply tmN_up
  · tm_go
  · tm_ineq

theorem tm_tg : tmN tmTg (tmAC + e45) := by
  have hc := tm_chkB; have hs := tm_tgSB; have hv := tm_tgVB; have hF := tm_Fmax
  unfold tmTg tmTgTB
  apply tmN_up
  · tm_go
  · tm_ineq

theorem tm_main : tmN tmMain (tmAC + e45) := by
  have hKp := tm_Kp; have hh := tm_half; have hc0 := tm_cap0; have hKv := tm_Kv; have hK0 := tm_K0
  have hR0 := tm_R0; have hNv := tm_Nv; have ht := tm_tg
  unfold tmMain
  apply tmN_up
  · tm_go
  · tm_ineq

/-- The whole-run bound has rate `tmAC + 2^(-45)` when the init routine has rate `0.4999`. -/
theorem tm_T (B N0 : ℕ) (Ci : ℕ → ℕ) (hCi : tmN Ci (4999 / 10000)) : tmN (tmT B N0 Ci) (tmAC + e45) := by
  have hm := tm_main
  have hCi' : tmN Ci tmAC := tmN_le (by unfold tmAC; norm_num) hCi
  have h : tmN (fun n => B + 23 * n + Ci n + tmMain n) (tmAC + e45) := by
    apply tmN_up
    · tm_go
    · tm_ineq
  refine tmN_mono_ev ?_ h
  filter_upwards [eventually_ge_atTop N0] with n hn
  unfold tmT; rw [if_neg (by omega : ¬ n < N0)]

theorem tm_rat_den : (49995 / 100000 : ℚ).den = 20000 := by norm_num

theorem tm_rat_num : (49995 / 100000 : ℚ).num.toNat = 9999 := by
  have : (49995 / 100000 : ℚ).num = 9999 := by
    rw [show (49995 / 100000 : ℚ) = ((9999 : ℤ) : ℚ) / ((20000 : ℤ) : ℚ) by norm_num]
    rw [Rat.num_div_eq_of_coprime] <;> norm_num
  rw [this]; rfl

/-- **The time bound**: `T n ^ 20000 ≤ K 2^(9999 n)`, i.e. `BigO T 0.49995`. -/
theorem tm_bigO (B N0 : ℕ) (Ci : ℕ → ℕ) (hCi : tmN Ci (4999 / 10000)) :
    BigOSpeedrun.SubsetSum.BigO (tmT B N0 Ci) (49995 / 100000) := by
  obtain ⟨K, hK⟩ := tm_bigO_of 9999 20000 (by norm_num) (tm_T B N0 Ci hCi) (by
    have := tmA_lt; push_cast; linarith)
  refine ⟨K, fun n _ => ?_⟩
  rw [tm_rat_den, tm_rat_num]
  exact hK n

/-- An init routine of cost `C (n+1)^k 2^(n/4) + C` qualifies. -/
theorem tm_init_ok (Ci : ℕ → ℕ) (C k : ℕ) (h : ∀ n, Ci n ≤ C * (n + 1) ^ k * 2 ^ (n / 4) + C) :
    tmN Ci (4999 / 10000) := by
  have h4 := tmN_two_pow_lin (fun n => n / 4) 4 1 0 0 (by norm_num) (fun n => by omega)
  have hp : tmN (fun n => (n + 1) ^ k) 0 := by
    refine tmN_mono (fun n => ?_) (tmN_add' (tmN_cpow (2 ^ k) k) (tmN_c 1))
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · calc (n + 1) ^ k ≤ (2 * n) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 2 ^ k * n ^ k := mul_pow _ _ _
        _ ≤ _ := Nat.le_add_right _ _
  refine tmN_mono h ?_
  apply tmN_up
  · tm_go
  · norm_num

/-! ## The alias-side cap `Z` (Alias/Balance) -/

theorem tm_bal_lo (n m h k : ℕ) (hk : k ≤ h) (hhm : h ≤ m) (hnm : 2 * m ≤ n) :
    n - m ≤ 2 * bal n m h k + m := by
  have hs := bal_spec n m h k (hk.trans hhm) hnm
  have h1 : 1 ≤ m.choose (h - k) := Nat.choose_pos (by omega)
  have h2 : m.choose k ≤ 2 ^ m := Nat.choose_le_two_pow m k
  have h4 : (4 : ℕ) ^ bal n m h k = 2 ^ (2 * bal n m h k) := by rw [pow_mul]; norm_num
  have : 2 ^ (n - m) ≤ 2 ^ (2 * bal n m h k + m) := by
    calc 2 ^ (n - m) ≤ 2 ^ (n - m) * m.choose (h - k) := Nat.le_mul_of_pos_right _ h1
      _ ≤ 4 ^ bal n m h k * m.choose k := hs
      _ ≤ 2 ^ (2 * bal n m h k) * 2 ^ m := by rw [h4]; exact Nat.mul_le_mul_left _ h2
      _ = _ := by rw [← pow_add]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

theorem tm_bal_hi (n m h k : ℕ) (hk : k ≤ h) (hhm : h ≤ m) (hmn : m ≤ n) : 2 * bal n m h k ≤ n + 1 := by
  by_cases hb : bal n m h k = 0
  · omega
  · have hm := bal_min n m h k (by omega)
    have h1 : 1 ≤ m.choose k := Nat.choose_pos (hk.trans hhm)
    have h2 : m.choose (h - k) ≤ 2 ^ m := Nat.choose_le_two_pow m (h - k)
    have h4 : (4 : ℕ) ^ (bal n m h k - 1) = 2 ^ (2 * (bal n m h k - 1)) := by rw [pow_mul]; norm_num
    have : 2 ^ (2 * (bal n m h k - 1)) < 2 ^ n := by
      calc 2 ^ (2 * (bal n m h k - 1)) ≤ 4 ^ (bal n m h k - 1) * m.choose k := by
            rw [h4]; exact Nat.le_mul_of_pos_right _ h1
        _ < 2 ^ (n - m) * m.choose (h - k) := hm
        _ ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ h2
        _ ≤ 2 ^ n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    omega

/-- **`Z` covers both sides of every trial**: the `hZ` hypothesis of `outFA_spec` for `Z = tmZ n`. -/
theorem tm_hZ (n : ℕ) : ∀ k ≤ (par n).h,
    2 ^ ((par n).m + (bal n (par n).m (par n).h k - bal n (par n).m (par n).h k / 2)) ≤ tmZ n ∧
    2 ^ ((par n).m + (n - bal n (par n).m (par n).h k - (n - bal n (par n).m (par n).h k) / 2)) ≤ tmZ n := by
  intro k hk
  have hhm : (par n).h ≤ (par n).m := by rw [par_h, par_m]; omega
  have hnm : 2 * (par n).m ≤ n := by rw [par_m]; omega
  have hlo := tm_bal_lo n (par n).m (par n).h k hk hhm hnm
  have hhi := tm_bal_hi n (par n).m (par n).h k hk hhm (by omega)
  unfold tmZ tmZe
  constructor <;> exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## The high-digit bound `HB` -/

theorem tm_P_le (n P : ℕ) (hP : P ∈ primeSet (par n).L0 (par n).k0) : P ≤ 2 ^ ((par n).L0 + (par n).k0) := by
  unfold primeSet primesIn Nat.primesLE Nat.primesBelow at hP
  simp only [Finset.mem_filter, Finset.mem_range] at hP
  omega

theorem tm_eB_bounds (n : ℕ) (pt : Pat (par n).q (par n).d) (hv : SS.Fast.Checksum.Valid pt) :
    11 * n / 10000 ≤ eB (par n).s pt ∧ eB (par n).s pt ≤ 4999 * n / 10000 + 1 := by
  obtain ⟨h1, h2⟩ := eB_bounds (s := (par n).s) pt hv
  rw [nn_par] at h1 h2
  have hα := mul_nonneg (αq_nonneg (s := (par n).s) pt) (TD_sub_TA pt hv)
  constructor
  · have hc : ((11 * n / 10000 : ℕ) : ℚ) ≤ (11 * n : ℚ) / 10000 := by
      have := Nat.cast_div_le (α := ℚ) (m := 11 * n) (n := 10000); push_cast at this ⊢; exact this
    have : ((11 * n / 10000 : ℕ) : ℚ) ≤ (eB (par n).s pt : ℚ) := by
      refine hc.trans (le_trans ?_ h1)
      have : (ηq - τq : ℚ) = 11 / 10000 := by norm_num [ηq, τq]
      rw [this]
      have : (0 : ℚ) ≤ αq (par n).s pt * ((TD pt : ℚ) - TA pt) / 2 ^ 20 := by positivity
      linarith
    exact_mod_cast this
  · have hl : 4999 * n < (4999 * n / 10000) * 10000 + 10000 := Nat.lt_div_mul_add (by norm_num)
    have hl' : ((4999 * n : ℕ) : ℚ) < ((4999 * n / 10000) * 10000 + 10000 : ℕ) := by exact_mod_cast hl
    push_cast at hl'
    have ht : (τq : ℚ) = 4999 / 10000 := rfl
    rw [ht] at h2
    have : (eB (par n).s pt : ℚ) < ((4999 * n / 10000 + 1 + 1 : ℕ) : ℚ) := by push_cast; linarith
    have := (Nat.cast_lt (α := ℚ)).mp this
    omega

/-- **`HB` bounds the high digits**: the `zH` field of `GH` for `HB = tmHB n`. -/
theorem tm_zH (n P : ℕ) (hP : P ∈ primeSet (par n).L0 (par n).k0) (pt : Pat (par n).q (par n).d) (hv : SS.Fast.Checksum.Valid pt) :
    Hc P (Bz (par n).s pt) + Bz (par n).s pt ≤ tmHB n := by
  obtain ⟨hlo, hhi⟩ := tm_eB_bounds n pt hv
  have hPl := tm_P_le n P hP
  set e := eB (par n).s pt
  set E := (par n).L0 + (par n).k0
  have hB : Bz (par n).s pt = 2 ^ e := rfl
  have hBpos : 0 < 2 ^ e := by positivity
  have hBle : 2 ^ e ≤ 2 ^ (4999 * n / 10000 + 1) := Nat.pow_le_pow_right (by norm_num) hhi
  have hH : Hc P (2 ^ e) ≤ 2 ^ (E - 11 * n / 10000) := by
    unfold Hc
    by_cases he : e ≤ E
    · have hsplit : 2 ^ E = 2 ^ (E - e) * 2 ^ e := by rw [← pow_add]; congr 1; omega
      have : (P + 2 ^ e - 1) / 2 ^ e < 2 ^ (E - e) + 1 := by
        rw [Nat.div_lt_iff_lt_mul hBpos]
        have : (2 ^ (E - e) + 1) * 2 ^ e = 2 ^ E + 2 ^ e := by rw [hsplit]; ring
        omega
      have : 2 ^ (E - e) ≤ 2 ^ (E - 11 * n / 10000) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hEe : 2 ^ E < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have : (P + 2 ^ e - 1) / 2 ^ e < 2 := by
        rw [Nat.div_lt_iff_lt_mul hBpos]; omega
      have : 1 ≤ 2 ^ (E - 11 * n / 10000) := Nat.one_le_two_pow
      omega
  have hT : tmHB n = 2 ^ (4999 * n / 10000 + 1) + 2 ^ (E - 11 * n / 10000) + 1 := rfl
  rw [hB, hT]
  omega

end SS.Fast.Numbers
