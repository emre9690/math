import Submission.Fast.Numbers.NkChk

/-!
# The output stage `outFA_spec` side conditions at `par n`

* `nk_bal_lo`, `nk_bal_hi`: `n - 2m ≤ 2 bal ≤ n + 1` for every `k ≤ h`.
* `nkZ n = 2^(m + n/4 + m/2 + 2)` meets `hZ`; this keeps the output cost at `2^(0.2515 n)`.
* `W = P (2n) + (2^(L'+k') + n C)` with `C` a bound on `|c i|` and `|t|` meets `hWT`, `hcW`, `hWw`, `hW3`, `hTw`,
  `htw`, `hKw`.
-/

open Finset SS.Fast.Checksum SS.Fast.Impl.HL

namespace SS.Fast.Numbers

theorem nk_bal_hi (n m h k : ℕ) (hk : k ≤ m) (hmn : m ≤ n) : 2 * bal n m h k ≤ n + 1 := by
  by_cases hb : bal n m h k = 0
  · omega
  have h1 := bal_min n m h k (by omega)
  have hc1 : 1 ≤ m.choose k := Nat.choose_pos hk
  have hc2 : m.choose (h - k) ≤ 2 ^ m := Nat.choose_le_two_pow m (h - k)
  have h3 : 2 ^ (n - m) * m.choose (h - k) ≤ 2 ^ n := by
    calc 2 ^ (n - m) * m.choose (h - k) ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hc2
      _ = 2 ^ n := by rw [← pow_add, show n - m + m = n by omega]
  have h2 : 4 ^ (bal n m h k - 1) < 2 ^ n :=
    calc 4 ^ (bal n m h k - 1) ≤ 4 ^ (bal n m h k - 1) * m.choose k := Nat.le_mul_of_pos_right _ hc1
      _ < _ := lt_of_lt_of_le h1 h3
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at h2
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
  omega

theorem nk_bal_lo (n m h k : ℕ) (hk : k ≤ h) (hhm : h ≤ m) (hnm : 2 * m ≤ n) : n ≤ 2 * bal n m h k + 2 * m := by
  have h1 := bal_spec n m h k (by omega) hnm
  have hc1 : 1 ≤ m.choose (h - k) := Nat.choose_pos (by omega)
  have hc2 : m.choose k ≤ 2 ^ m := Nat.choose_le_two_pow m k
  have : 2 ^ (n - m) ≤ 2 ^ (2 * bal n m h k + m) := by
    calc 2 ^ (n - m) ≤ 2 ^ (n - m) * m.choose (h - k) := Nat.le_mul_of_pos_right _ hc1
      _ ≤ 4 ^ bal n m h k * m.choose k := h1
      _ ≤ 4 ^ bal n m h k * 2 ^ m := Nat.mul_le_mul_left _ hc2
      _ = 2 ^ (2 * bal n m h k + m) := by rw [pow_add, pow_mul]; norm_num
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  omega

/-- The output bound `Z`. -/
def nkZ (n : ℕ) : ℕ := 2 ^ ((par n).m + (n / 4 + (par n).m / 2 + 2))

theorem nk_hZ (n : ℕ) (hn : 2 ^ 20 ≤ n) : ∀ k ≤ (par n).h,
    2 ^ ((par n).m + (bal n (par n).m (par n).h k - bal n (par n).m (par n).h k / 2)) ≤ nkZ n ∧
    2 ^ ((par n).m + (n - bal n (par n).m (par n).h k - (n - bal n (par n).m (par n).h k) / 2)) ≤ nkZ n := by
  intro k hk
  have hm : (par n).m = 2 * (n / 2000) := par_m n
  have hh : (par n).h = n / 2000 := par_h n
  have h1 := nk_bal_hi n (par n).m (par n).h k (by omega) (by omega)
  have h2 := nk_bal_lo n (par n).m (par n).h k hk (by omega) (by omega)
  unfold nkZ
  constructor <;> exact Nat.pow_le_pow_right (by norm_num) (by omega)

section
variable (n : ℕ)

theorem nk_Z_le (hn : 2 ^ 100 ≤ n) : nkZ n ≤ 2 ^ (2516 * n / 10000) := by
  unfold nkZ; apply Nat.pow_le_pow_right (by norm_num); rw [par_m]; omega

theorem nk_Lk (hn : 2 ^ 100 ≤ n) : (par n).L' + (par n).k' ≤ n / 1000 := by
  have := nk_logn n hn; rw [par_Lp, par_kp]; omega

theorem nk_cap_le : (par n).cap ≤ 2 ^ (4999 * n / 10000 + 1) := by rw [par_cap]

theorem nk_Ntr (hn : 2 ^ 100 ≤ n) : (par n).Ntr ≤ 2 ^ (n / 1000) := by
  rw [par_Ntr]
  have := nk_logn n hn
  exact nk_mono (nk_pow_le 6 (nk_log n)) (by omega)

/-- The coefficient bound `C = (n Nv + 1) 2^b ≤ 2^(b + n/1000)`. -/
theorem nk_Cw (hn : 2 ^ 100 ≤ n) (b : ℕ) : (n * (par n).Nv + 1) * 2 ^ b ≤ 2 ^ (n / 1000 + b) := by
  rw [par_Nv]
  have := nk_logn n hn
  have h1 : n * (30 * n) + 1 ≤ 2 ^ (2 * (Nat.log2 n + 1) + 5) := by
    have := nk_mul (nk_log n) (nk_log n)
    rw [show 2 * (Nat.log2 n + 1) + 5 = Nat.log2 n + 1 + (Nat.log2 n + 1) + 5 by ring, pow_add]
    have h1 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  exact nk_mul (nk_mono h1 (by omega)) (le_refl _)

variable {n}

/-- The word-size conditions of `outFA_spec` that do not involve `W`. -/
theorem nk_outFA_plain (hn : 2 ^ 100 ≤ n) {w A : ℕ} (hw : 4 * n + 4 ≤ w) (hA : A ≤ 2 ^ 12) :
    3 ≤ w ∧ n < w ∧ 2 ^ n + 1 < 2 ^ w ∧ A * (n + 1) ≤ 2 ^ (w - 1) ∧ (par n).h < 2 ^ w ∧
    A * ((par n).h + 1) ≤ 2 ^ (w - 1) ∧ 2 ^ ((par n).L' + (par n).k') < 2 ^ w ∧
    A * (4 * (par n).cap + 4) ≤ 2 ^ (w - 1) ∧
    (par n).Ntr * (par n).cap + 1 < 2 ^ w ∧ A * ((par n).Ntr * (par n).cap + 1) ≤ 2 ^ (w - 1) ∧
    A * (4 * nkZ n + 4) ≤ 2 ^ (w - 1) ∧
    (2 ^ ((par n).L' + (par n).k') + 1) * (nkZ n + 1) < 2 ^ w ∧ (par n).cap + 1 + nkZ n < 2 ^ w := by
  have hnn := nk_self n
  have hLk := nk_Lk n hn
  have hcap := nk_cap_le n
  have hZ := nk_Z_le n hn
  have hNt := nk_Ntr n hn
  have hh : (par n).h ≤ 2 ^ n := le_trans (by rw [par_h]; omega) hnn
  have h4 : ∀ x e, x ≤ 2 ^ e → 4 * x + 4 ≤ 2 ^ (2 + (e + 1)) := fun x e hx => by
    rw [show 4 * x + 4 = 2 ^ 2 * (x + 1) by ring]; exact nk_mul (le_refl _) (nk_succ hx)
  have hF : (par n).Ntr * (par n).cap ≤ 2 ^ (n / 1000 + (4999 * n / 10000 + 1)) := nk_mul hNt hcap
  have e1 : n + 1 < w := by omega
  refine ⟨by omega, by omega, nk_pw (nk_succ (le_refl (2 ^ n))) e1, nk_pwA hA (nk_succ hnn) (by omega),
    nk_pw hh (by omega), nk_pwA hA (nk_succ hh) (by omega),
    nk_pw (le_refl (2 ^ ((par n).L' + (par n).k'))) (by omega),
    nk_pwA hA (h4 _ _ hcap) (by omega), nk_pw (nk_succ hF) (by omega), nk_pwA hA (nk_succ hF) (by omega),
    nk_pwA hA (h4 _ _ hZ) (by omega),
    nk_pw (nk_mul (nk_succ (le_refl (2 ^ ((par n).L' + (par n).k')))) (nk_succ hZ)) (by omega),
    nk_pw (show (par n).cap + 1 + nkZ n ≤ 2 ^ (4999 * n / 10000 + 1 + 1 + 1) from
      nk_add (nk_succ hcap) (nk_mono hZ (by omega))) (by omega)⟩

/-- The conditions of `outFA_spec` that involve `W = P (2n) + (2^(L'+k') + n C)`. -/
theorem nk_outFA_W (hn : 2 ^ 100 ≤ n) {w : ℕ} (b : ℕ) (hw : 4 * n + 4 * b + 4 ≤ w)
    {P0 C : ℕ} (hP0 : P0 ≤ 2 ^ (5004 * n / 10000)) (hC : C ≤ 2 ^ (n / 1000 + b))
    (c : Fin n → ℤ) (t T : ℤ) (hc : ∀ i, |c i| ≤ C) (hbr : ∀ i, |bred c (P0 : ℤ) i| ≤ P0)
    (hT : |T| ≤ n * P0) (ht : |t| ≤ C) :
    let W := P0 * (2 * n) + (2 ^ ((par n).L' + (par n).k') + n * C)
    |T| + ∑ i, |bred c (P0 : ℤ) i| + 2 ^ ((par n).L' + (par n).k') ≤ (W : ℤ) ∧
    (2 ^ ((par n).L' + (par n).k') + 1) * W < 2 ^ w ∧ W ≤ 2 ^ (w - 3) ∧ ∑ i, |c i| ≤ (W : ℤ) ∧
    |T| + W < 2 ^ (w - 1) ∧ |t| + ∑ i, |c i| < 2 ^ (w - 1) ∧
    ((2 * W + 1) * (2 * W + 1) + 1) * ((par n).cap + 1) < 2 ^ w := by
  intro W
  have hnn := nk_self n
  have hLk := nk_Lk n hn
  have hcap := nk_cap_le n
  have hlog := nk_logn n hn
  have hsb : ∑ i, |bred c (P0 : ℤ) i| ≤ n * P0 := by
    calc ∑ i, |bred c (P0 : ℤ) i| ≤ ∑ _i : Fin n, (P0 : ℤ) := sum_le_sum fun i _ => hbr i
      _ = n * P0 := by simp
  have hsc : ∑ i, |c i| ≤ n * C := by
    calc ∑ i, |c i| ≤ ∑ _i : Fin n, (C : ℤ) := sum_le_sum fun i _ => hc i
      _ = n * C := by simp
  set e := 5004 * n / 10000 + n / 1000 + b + n / 1000 + 4 with he
  have hn2 : n ≤ 2 ^ (Nat.log2 n + 1) := nk_log n
  have hW1 : P0 * (2 * n) ≤ 2 ^ e := nk_mono (nk_mul hP0 (show 2 * n ≤ 2 ^ (Nat.log2 n + 2) by
      rw [pow_succ]; omega)) (by omega)
  have hW2 : 2 ^ ((par n).L' + (par n).k') ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hW3 : n * C ≤ 2 ^ e := nk_mono (nk_mul hn2 hC) (by omega)
  have hWe : W ≤ 2 ^ (e + 2) := by
    show P0 * (2 * n) + (2 ^ ((par n).L' + (par n).k') + n * C) ≤ 2 ^ (e + 2)
    rw [pow_add 2 e 2]; omega
  have hCe : C + n * C ≤ 2 ^ (e + 2) := by rw [pow_add 2 e 2]; have : C ≤ 2 ^ e := nk_mono hC (by omega); omega
  have hw1 : e + 2 + 2 < w - 1 := by omega
  refine ⟨?_, ?_, nk_mono hWe (by omega), ?_, ?_, ?_, ?_⟩
  · have : (P0 : ℤ) * (2 * n) = n * P0 + n * P0 := by ring
    show _ ≤ ((P0 * (2 * n) + (2 ^ ((par n).L' + (par n).k') + n * C) : ℕ) : ℤ)
    push_cast; nlinarith [abs_nonneg T]
  · exact nk_pw (nk_mul (nk_succ (le_refl (2 ^ ((par n).L' + (par n).k')))) hWe) (by omega)
  · show _ ≤ ((P0 * (2 * n) + (2 ^ ((par n).L' + (par n).k') + n * C) : ℕ) : ℤ)
    push_cast; have : (0 : ℤ) ≤ P0 * (2 * n) := by positivity
    have : (0 : ℤ) ≤ 2 ^ ((par n).L' + (par n).k') := by positivity
    linarith
  · have hTn : |T| ≤ ((2 ^ (e + 2) : ℕ) : ℤ) := by
      have : n * P0 ≤ W := by
        show _ ≤ P0 * (2 * n) + _
        have : n * P0 ≤ P0 * (2 * n) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        exact le_trans this (Nat.le_add_right _ _)
      have : (n : ℤ) * P0 ≤ ((2 ^ (e + 2) : ℕ) : ℤ) := by exact_mod_cast le_trans this hWe
      linarith
    have hWc : (W : ℤ) ≤ ((2 ^ (e + 2) : ℕ) : ℤ) := by exact_mod_cast hWe
    have : 2 ^ (e + 2) + 2 ^ (e + 2) < 2 ^ (w - 1) := by
      rw [← two_mul, ← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have : ((2 ^ (e + 2) + 2 ^ (e + 2) : ℕ) : ℤ) < ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this hTn hWc ⊢; linarith
  · have h1 : |t| + ∑ i, |c i| ≤ ((C + n * C : ℕ) : ℤ) := by push_cast; linarith
    have h2 : ((C + n * C : ℕ) : ℤ) < ((2 ^ (w - 1) : ℕ) : ℤ) := by
      exact_mod_cast nk_pw hCe (by omega)
    push_cast at h2; linarith
  · have h1 : 2 * W + 1 ≤ 2 ^ (e + 4) := by
      have := nk_succ (nk_add hWe hWe)
      exact nk_mono (by rw [show 2 * W = W + W by ring]; exact this) (by omega)
    have := nk_mul (nk_succ (nk_mul h1 h1)) (nk_succ hcap)
    exact nk_pw this (by omega)

/-! ### The bounds that `nk_outFA_W` takes, from the input bounds -/

theorem nk_cOf {n N b : ℕ} (a : Fin n → ℤ) (u : Fin n → Fin (N + 1)) (ha : ∀ i, 0 ≤ a i ∧ a i < 2 ^ b)
    (i : Fin n) : |cOf N a u i| ≤ (((n * N + 1) * 2 ^ b : ℕ) : ℤ) := by
  unfold cOf Cw
  have hu : ((u i : ℕ) : ℤ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (u i).isLt
  obtain ⟨h0, h1⟩ := ha i
  have h1' : a i ≤ 2 ^ b - 1 := by omega
  have hC : (0 : ℤ) ≤ n * N + 1 := by positivity
  rw [abs_of_nonneg (by positivity)]
  push_cast
  have : ((n : ℤ) * N + 1) * a i ≤ ((n : ℤ) * N + 1) * (2 ^ b - 1) := mul_le_mul_of_nonneg_left h1' hC
  have hN : (N : ℤ) ≤ n * N + 1 ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · right; exact h
    · left; have : (N : ℤ) ≤ n * N := by nlinarith
      linarith
  rcases hN with hN | hN
  · nlinarith
  · exact absurd i.isLt (by omega)

theorem nk_tOf {n N b : ℕ} (s : ℤ) (j : ℕ) (hs : 0 ≤ s ∧ s < 2 ^ b) (hj : j ≤ n * N) :
    |tOf n N s j| ≤ (((n * N + 1) * 2 ^ b : ℕ) : ℤ) := by
  unfold tOf Cw
  have hC : (0 : ℤ) ≤ n * N + 1 := by positivity
  rw [abs_of_nonneg (by have := hs.1; positivity)]
  push_cast
  have h1' : s ≤ 2 ^ b - 1 := by omega
  have : ((n : ℤ) * N + 1) * s ≤ ((n : ℤ) * N + 1) * (2 ^ b - 1) := mul_le_mul_of_nonneg_left h1' hC
  have : (j : ℤ) ≤ n * N := by exact_mod_cast hj
  nlinarith

theorem nk_bred {n : ℕ} (c : Fin n → ℤ) {P0 : ℕ} (hP : 0 < P0) (i : Fin n) : |bred c (P0 : ℤ) i| ≤ P0 := by
  unfold bred
  have h0 := Int.emod_nonneg (c i) (show (P0 : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (c i) (show (0 : ℤ) < P0 by omega)
  rw [abs_of_nonneg h0]; linarith

theorem nk_T {n : ℕ} (t : ℤ) {P0 r : ℕ} (hP : 0 < P0) (hr : r < n) : |t % (P0 : ℤ) + r * P0| ≤ n * P0 := by
  have h0 := Int.emod_nonneg t (show (P0 : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos t (show (0 : ℤ) < P0 by omega)
  rw [abs_of_nonneg (by positivity)]
  have : (r : ℤ) + 1 ≤ n := by exact_mod_cast hr
  nlinarith

end

end SS.Fast.Numbers
