import Submission.Fast.Numbers.TimeBase
import Submission.Fast.Det.Enum

/-!
# The cost terms as functions of `n`, and their growth rates

The remaining machine parameters are chosen here as functions of `n` alone (no dependence on `b` or `w`):
`L = log₂ n + 6`, `F = 2L + 10`, `Kb = 2n + 10`, `Lc = 2n`, `HB = 2^(⌊0.4999n⌋+1) + 2^(L0+k0-⌊0.0011n⌋) + 1`,
`Lc2 = L' + k' + n`, `R = 2^((L'+k')/2+1)` (trials), `R0 = 2^((L0+k0)/2+1)` (prime), `Fmax = Ntr·cap`,
`Z = 2^(m + (n+2m)/4 + 3)`, `Cout = 2Z(700n+800) + cap(600n+1000) + 200n + 3000`.

`tmN f a`: the ℕ-valued `f` has rate `a` (`tmE` of its cast).
-/

open Filter Topology SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Numbers

/-! ## The `tmN` calculus -/

def tmN (f : ℕ → ℕ) (a : ℝ) : Prop := tmE (fun n => (f n : ℝ)) a

theorem tmN_add {f g : ℕ → ℕ} {a b : ℝ} (hf : tmN f a) (hg : tmN g b) : tmN (fun n => f n + g n) (max a b) := by
  have := tmE_add hf hg
  unfold tmN; refine tmE_mono (fun n => ?_) this; push_cast; rfl

theorem tmN_mul {f g : ℕ → ℕ} {a b : ℝ} (hf : tmN f a) (hg : tmN g b) : tmN (fun n => f n * g n) (a + b) := by
  have := tmE_mul (fun n => by positivity) hf hg
  unfold tmN; refine tmE_mono (fun n => ?_) this; push_cast; rfl

theorem tmN_c (c : ℕ) : tmN (fun _ => c) 0 := tmE_const _

theorem tmN_id : tmN (fun n => n) 0 := by
  have := tmE_poly 1 1
  unfold tmN; refine tmE_mono (fun n => ?_) this; simp

theorem tmN_npow (k : ℕ) : tmN (fun n => n ^ k) 0 := by
  have := tmE_poly 1 k
  unfold tmN; refine tmE_mono (fun n => ?_) this; simp

theorem tmN_mono_ev {f g : ℕ → ℕ} {a : ℝ} (h : ∀ᶠ n in atTop, f n ≤ g n) (hg : tmN g a) : tmN f a := by
  unfold tmN; refine tmE_mono_ev ?_ hg
  filter_upwards [h] with n hn; exact_mod_cast hn

theorem tmN_mono {f g : ℕ → ℕ} {a : ℝ} (h : ∀ n, f n ≤ g n) (hg : tmN g a) : tmN f a :=
  tmN_mono_ev (Eventually.of_forall h) hg

theorem tmN_le {f : ℕ → ℕ} {a b : ℝ} (hab : a ≤ b) (hf : tmN f a) : tmN f b := tmE_le_exp hab hf

theorem tmN_log {X : ℕ → ℕ} {a : ℝ} (ha : 0 ≤ a) (hX : tmN X a) : tmN (fun n => Nat.log 2 (X n)) 0 :=
  tmE_log ha hX

/-- `log₂ n ≤ c n` eventually. -/
theorem tm_log2_ev {c : ℝ} (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, (Nat.log2 n : ℝ) ≤ c * n := by
  filter_upwards [tm_pow_ev 1 hc, eventually_ge_atTop 1] with n h1 h2
  have hl := Nat.log2_self_le (show n ≠ 0 by omega)
  have : (2 : ℝ) ^ ((Nat.log2 n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (c * n) := by
    rw [Real.rpow_natCast]
    calc (2 : ℝ) ^ (Nat.log2 n) = ((2 ^ Nat.log2 n : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (n : ℝ) := by exact_mod_cast hl
      _ = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := h1
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp this

/-- `2^(x n)` where `K x ≤ A n + B log₂ n + C`: rate `A/K`. -/
theorem tmN_two_pow_lin (x : ℕ → ℕ) (K A B C : ℕ) (hK : 0 < K)
    (h : ∀ n, K * x n ≤ A * n + B * Nat.log2 n + C) : tmN (fun n => 2 ^ x n) ((A : ℝ) / K) := by
  intro ε hε
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : 0 < ε * K / (2 * (B + 1)) := by positivity
  have hb := tm_log2_ev hc
  have := tmE_npow x (a := (A : ℝ) / K + ε / 2) (b := (C : ℝ) / K) (by
    filter_upwards [hb] with n hn
    have h1 : ((K * x n : ℕ) : ℝ) ≤ ((A * n + B * Nat.log2 n + C : ℕ) : ℝ) := by exact_mod_cast h n
    push_cast at h1
    have hB0 : (0 : ℝ) ≤ B := by positivity
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hBl : (B : ℝ) * Nat.log2 n ≤ ε / 2 * K * n := by
      calc (B : ℝ) * Nat.log2 n ≤ B * (ε * K / (2 * (B + 1)) * n) := mul_le_mul_of_nonneg_left hn hB0
        _ = ε / 2 * K * n * (B / (B + 1)) := by field_simp
        _ ≤ ε / 2 * K * n * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one (by positivity)]; linarith
        _ = _ := by ring
    have h2 : (x n : ℝ) ≤ (A * n + ε / 2 * K * n + C) / K := by
      rw [le_div_iff₀ hK']; linarith
    calc (x n : ℝ) ≤ (A * n + ε / 2 * K * n + C) / K := h2
      _ = ((A : ℝ) / K + ε / 2) * n + C / K := by field_simp) (ε / 2) (half_pos hε)
  filter_upwards [this] with n hn
  refine le_trans ?_ (hn.trans (le_of_eq (by ring_nf)))
  exact le_refl _

/-- Rate-zero work per growing block stays rate zero when the blocks fit in the input. -/
theorem tmN_blocks {f q d : ℕ → ℕ} (hf : tmN f 0)
    (hd : Tendsto d atTop atTop) (hqd : ∀ n, q n * d n ≤ n) :
    tmN (fun n => f (d n) ^ q n) 0 := by
  intro ε hε
  filter_upwards [hd.eventually (hf ε hε)] with n hn
  simp only [zero_add] at hn ⊢
  have hqd' : (d n : ℝ) * q n ≤ n := by
    exact_mod_cast (by simpa [mul_comm] using hqd n)
  calc ((f (d n) ^ q n : ℕ) : ℝ) = (f (d n) : ℝ) ^ q n := by push_cast; rfl
    _ ≤ ((2 : ℝ) ^ (ε * d n)) ^ q n :=
      pow_le_pow_left₀ (by positivity) hn _
    _ = (2 : ℝ) ^ (ε * ((d n : ℝ) * q n)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hqd' hε.le)

/-! ## Chosen parameters -/

def tmL (n : ℕ) : ℕ := Nat.log2 n + 6
def tmF (n : ℕ) : ℕ := 2 * tmL n + 10
def tmKb (n : ℕ) : ℕ := 2 * n + 10
def tmLc (n : ℕ) : ℕ := 2 * n
def tmHB (n : ℕ) : ℕ := 2 ^ (4999 * n / 10000 + 1) + 2 ^ ((par n).L0 + (par n).k0 - 11 * n / 10000) + 1
def tmLc2 (n : ℕ) : ℕ := (par n).L' + (par n).k' + n
def tmRt (n : ℕ) : ℕ := 2 ^ (((par n).L' + (par n).k') / 2 + 1)
def tmR0 (n : ℕ) : ℕ := 2 ^ (((par n).L0 + (par n).k0) / 2 + 1)
def tmFmax (n : ℕ) : ℕ := (par n).Ntr * (par n).cap
def tmZe (n : ℕ) : ℕ := (par n).m + (n + 2 * (par n).m) / 4 + 3
def tmZ (n : ℕ) : ℕ := 2 ^ tmZe n
def tmCout (n : ℕ) : ℕ := 2 * (tmZ n * (700 * n + 800)) + (par n).cap * (600 * n + 1000) + 200 * n + 3000

/-! ## Copies of the machine cost bounds (equal by `rfl` to `cvB`, `vtB`, `patB`, `chkB`, `tgSB`, `tgVB`,
`tgTB` of `HL`) -/

def tmCvB (q d n L : ℕ) : ℕ :=
  q * (d * 103 + 260) + q * (Rmax d * (d * 506 + 723) + 70) + (n + 1) * (103 * L + 163) + 150

def tmVtB (q d n L N K Kb Lc CL HB : ℕ) : ℕ :=
  q * 403 + HB * (q * (Rmax d * (d * 253 + 363) + 23) + 40 * q + 50) + 80 * (q + 1) * (CL + 1) +
    350 * (CL * (Nat.log 2 CL + 1) + 1) + CL * (86 * Kb + 60) + N * (23 * K + 43) + 15 * Lc +
    (N + CL) * (86 * Kb + tmCvB q d n L + 120) + 2000

def tmPatB (q d n L N K Kb Lc CL HB : ℕ) : ℕ :=
  q * 203 + 410 + tmVtB q d n L N K Kb Lc CL HB + N * (23 * K + 43) + 15 * Lc + 100

def tmChkB (q d n L N K Kb Lc CL HB : ℕ) : ℕ :=
  n * (23 * K + 43) + 15 * Lc + nLI q d * (q * 203 + 15 * Lc + 23 * K + 1503) +
    nPat q d * (tmPatB q d n L N K Kb Lc CL HB + 7) + 100

def tmTgSB (n m _h K Lc R N Cout : ℕ) : ℕ :=
  N * ((m * (50 * n + 23 * K + 203) + 40 * n + 2 * (15 * Lc + 23 * K + 40) + K * (40 * R + 63) + 200) +
    Cout + 7) + 10

def tmDcF (m : ℕ) : ℕ := 2 * (Nat.log 2 (m + 2) + 1) + 12

def tmTgVB (n LM : ℕ) : ℕ :=
  350 * (LM * (Nat.log 2 LM + 1) + 1) + LM * (26 * n + 103 * tmDcF LM + 70) + tmDcF LM * (33 * tmDcF LM + 110) + 410

def tmTgTB (q d n L N K Kb Lc CL HB m h Ka Lc2 R Ntr Cout Fmax : ℕ) : ℕ :=
  tmChkB q d n L N K Kb Lc CL HB + n * (tmTgSB n m h Ka Lc2 R Ntr Cout + Fmax * 15 + 33) + tmTgVB n (n * Fmax) + 60

/-- The per-target bound `tgTB` with every parameter set from `n`. -/
def tmTg (n : ℕ) : ℕ :=
  tmTgTB (par n).q (par n).d n (tmL n) (par n).Nc (par n).Kc (tmKb n) (tmLc n) (par n).capL (tmHB n) (par n).m
    (par n).h (par n).Ka (tmLc2 n) (tmRt n) (par n).Ntr (tmCout n) (tmFmax n)

/-- The cost of `sp_main` (main_code with the setup and the per-target step plugged in). -/
def tmMain (n : ℕ) : ℕ :=
  (17 * n + 10 * (par n).Kp + 40) * (n / 2) + 6 * n + 10 + ((58 * (par n).cap0 + 27) * n * 2 + 36 * (par n).cap0 + 42) +
    4 + ((10 * (par n).Kv + 13) * n + 5) + 2 + ((par n).K0 * (40 * tmR0 n + 63) + (38 * n + 21) +
      (n * (par n).Nv + 1) * ((8 + tmTg n) + 9) + 40)

/-- The brute-force fallback for small `n`. -/
def tmFB (n : ℕ) : ℕ := 2 ^ n * (23 * n + 17) + 10

/-- **The whole-run bound**: `B` covers the prologue, the input load (`brT n = B + 23 n`) and the dispatch, `Ci` is
the init routine, and the fallback runs below the threshold `N0`. -/
def tmT (B N0 : ℕ) (Ci : ℕ → ℕ) (n : ℕ) : ℕ := B + 23 * n + Ci n + (if n < N0 then tmFB n else tmMain n)

/-! ## The rates used -/

/-- The rate of the list caps, and of the whole run: `0.4999 + 5/2^20`. The pattern count and the per-block
rounding factor `2^q` have rate `0` (`tmN_blocks`), so neither adds to it. -/
noncomputable def tmAC : ℝ := 4999 / 10000 + 5 / 2 ^ 20

theorem tmAC_nonneg : 0 ≤ tmAC := by unfold tmAC; norm_num

/-- The overall rate: `tmAC < 0.49995`. -/
theorem tmA_lt : tmAC < 9999 / 20000 := by unfold tmAC; norm_num

end SS.Fast.Numbers
