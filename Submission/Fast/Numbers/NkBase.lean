import Submission.Fast.Numbers.Caps
import Submission.Fast.HL.SuAll

/-!
# Word-size side conditions: basic tools

Every side condition `x < 2^w`, `A x ≤ 2^(w-1)` reduces to `x ≤ 2^e` with `e` a little below `4n`,
since `w = wordLength n b ≥ 4n + 4b + 7`. For `2^100 ≤ n` the block size `d = 2^55 (log₂ n + 1)` satisfies
`2^35 d ≤ n`, so `Rmax d = 2^(2d)` and the pattern count are tiny powers of two.
-/

open Finset SS.Fast.Checksum SS.Fast.Impl.HL BigOSpeedrun.SubsetSum

namespace SS.Fast.Numbers

theorem nk_pw {x e w : ℕ} (h : x ≤ 2 ^ e) (he : e < w) : x < 2 ^ w :=
  lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) he)

theorem nk_pw2 {x e w : ℕ} (h : x ≤ 2 ^ e) (he : e + 2 < w) : x < 2 ^ (w - 2) :=
  nk_pw h (by omega)

theorem nk_pwA {A x e w : ℕ} (hA : A ≤ 2 ^ 12) (h : x ≤ 2 ^ e) (he : e + 13 ≤ w) :
    A * x ≤ 2 ^ (w - 1) := by
  calc A * x ≤ 2 ^ 12 * 2 ^ e := Nat.mul_le_mul hA h
    _ = 2 ^ (12 + e) := by rw [pow_add]
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem nk_mul {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem nk_add {x y a : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ a) : x + y ≤ 2 ^ (a + 1) := by
  rw [pow_succ]; omega

theorem nk_succ {x a : ℕ} (hx : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  nk_add hx Nat.one_le_two_pow

theorem nk_mono {x a b : ℕ} (hx : x ≤ 2 ^ a) (h : a ≤ b) : x ≤ 2 ^ b :=
  le_trans hx (Nat.pow_le_pow_right (by norm_num) h)

theorem nk_self (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

theorem nk_pow_le {x a : ℕ} (k : ℕ) (hx : x ≤ 2 ^ a) : x ^ k ≤ 2 ^ (a * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

/-- `x ≤ 2^(log₂ x + 1)`. -/
theorem nk_log (x : ℕ) : x ≤ 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self.le

/-- The word length. -/
theorem nk_wl (n b : ℕ) (hn : 1 ≤ n) : 4 * n + 4 * b + 7 ≤ wordLength n b := by
  unfold wordLength
  have h80 : 2 ^ 6 ≤ (n + 2) ^ 4 - 1 := by
    have : 3 ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    norm_num at this ⊢; omega
  have := (Nat.le_log2 (by omega)).mpr h80
  omega

section
variable (n : ℕ)

theorem nk_L (hn : 2 ^ 100 ≤ n) : 100 ≤ Nat.log2 n := (Nat.le_log2 (by positivity)).mpr hn

/-- `2^35 d ≤ 2^(log₂ n) ≤ n`. -/
theorem nk_d (hn : 2 ^ 100 ≤ n) : 2 ^ 35 * (par n).d ≤ n := by
  have hL := nk_L n hn
  set L := Nat.log2 n with hLd
  have hd : (par n).d = 2 ^ 55 * (L + 1) := by rw [par_d]; rfl
  have hj : L - 97 + 1 ≤ 2 ^ (L - 97) := Nat.lt_two_pow_self
  have h1 : L + 1 ≤ 2 ^ (L - 90) := by
    have : 2 ^ (L - 90) = 2 ^ 7 * 2 ^ (L - 97) := by rw [← pow_add]; congr 1; omega
    rw [this]; omega
  have h2 : 2 ^ 35 * (par n).d ≤ 2 ^ L := by
    rw [hd, ← mul_assoc, ← pow_add]
    calc 2 ^ (35 + 55) * (L + 1) ≤ 2 ^ (35 + 55) * 2 ^ (L - 90) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ L := by rw [← pow_add]; congr 1; omega
  exact le_trans h2 (Nat.log2_self_le (by positivity))

theorem nk_d_pos : 1 ≤ (par n).d := hd0_par n

theorem nk_q (hn : 2 ^ 100 ≤ n) : 2 ^ 35 * (par n).q ≤ n := by
  have hqd := qd_le n
  have hd : 2 ^ 35 ≤ (par n).d := by
    have := d_ge n
    have h55 : ((2 ^ 55 : ℕ) : ℝ) ≤ (par n).d := by exact_mod_cast this
    have h55' : 2 ^ 55 ≤ (par n).d := by exact_mod_cast h55
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) h55'
  calc 2 ^ 35 * (par n).q ≤ (par n).d * (par n).q := Nat.mul_le_mul_right _ hd
    _ ≤ n := by rw [mul_comm]; exact hqd

/-- `Cc d ≤ 2^(d/2^22)`, a crude bound. -/
theorem nk_Cc (hn : 2 ^ 100 ≤ n) : Cc (par n).d ≤ 2 ^ ((par n).d / 2 ^ 22) := by
  set L := Nat.log2 n
  have hd : (par n).d = 2 ^ 55 * (L + 1) := by rw [par_d]; rfl
  have hLL : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hdiv : (par n).d / 2 ^ 22 = 2 ^ 33 * (L + 1) := by
    rw [hd, show (2 : ℕ) ^ 55 = 2 ^ 33 * 2 ^ 22 by rw [← pow_add], mul_comm (2 ^ 33) (2 ^ 22), mul_assoc,
      Nat.mul_div_cancel_left _ (by positivity)]
  rw [hdiv]
  have h1 : Cc (par n).d ≤ 2 ^ (82 + L) := by
    unfold Cc; rw [hd]
    have := aux26 (2 ^ 55 * (L + 1)) (Nat.one_le_iff_ne_zero.mpr (by positivity))
    calc 2 ^ 26 * (2 ^ 55 * (L + 1)) + 1 ≤ 2 ^ 27 * (2 ^ 55 * (L + 1)) := this
      _ ≤ 2 ^ 27 * (2 ^ 55 * 2 ^ L) := by gcongr
      _ = 2 ^ (82 + L) := by rw [← pow_add, ← pow_add, ← add_assoc]
  exact nk_mono h1 (by omega)

/-- `M3 d ≤ 2^(d/2^20)`. -/
theorem nk_M3 (hn : 2 ^ 100 ≤ n) : M3 (par n).d ≤ 2 ^ ((par n).d / 2 ^ 20) := by
  have h := nk_Cc n hn
  have h3 : M3 (par n).d ≤ 2 ^ ((par n).d / 2 ^ 22 + ((par n).d / 2 ^ 22 + (par n).d / 2 ^ 22)) := by
    unfold M3; exact nk_mul h (nk_mul h h)
  exact nk_mono h3 (by omega)

/-- The pattern count `nPat ≤ 2^(n/2^20)`. -/
theorem nk_nPat (hn : 2 ^ 100 ≤ n) : Det.nPat (par n).q (par n).d ≤ 2 ^ (n / 2 ^ 20) := by
  have h := nk_pow_le (par n).q (nk_M3 n hn)
  have hq : (par n).d / 2 ^ 20 * (par n).q ≤ n / 2 ^ 20 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    calc (par n).d / 2 ^ 20 * (par n).q * 2 ^ 20 = (par n).d / 2 ^ 20 * 2 ^ 20 * (par n).q := by ring
      _ ≤ (par n).d * (par n).q := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ n := by rw [mul_comm]; exact qd_le n
  unfold Det.nPat; exact nk_mono (by unfold M3 at h; exact h) hq

theorem nk_Rmax (hn : 2 ^ 100 ≤ n) : Rmax (par n).d ≤ 2 ^ (n / 2 ^ 34) := by
  unfold Rmax; apply Nat.pow_le_pow_right (by norm_num)
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have := nk_d n hn
  calc 2 * (par n).d * 2 ^ 34 = 2 ^ 35 * (par n).d := by ring
    _ ≤ n := this

theorem nk_nLI (hn : 2 ^ 100 ≤ n) : Det.nLI (par n).q (par n).d ≤ 2 ^ (n / 2 ^ 20 + (n / 2 ^ 34 + n)) := by
  unfold Det.nLI
  exact nk_mul (nk_nPat n hn) (nk_mul (nk_Rmax n hn) (le_trans (qd_le n) (nk_self n)))

/-- The checksum cap `capL = capD ≤ 2^(n/2 + 8)`. -/
theorem nk_capL (hn : 2 ^ 100 ≤ n) : (par n).capL ≤ 2 ^ (n / 2 + 8) := by
  have hP := nk_nPat n hn
  have hq := nk_q n hn
  rw [par_capL, ← par_q, ← par_d]
  have hP' : (Cc (par n).d * (Cc (par n).d * Cc (par n).d)) ^ (par n).q ≤ 2 ^ (n / 2 ^ 20) := hP
  have := nk_mul (nk_mul hP' (le_refl (2 ^ (n / 2 ^ 20 + 1))))
    (le_refl (2 ^ (4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + (par n).q + 2)))
  refine nk_mono this ?_
  norm_num at hq ⊢; omega

theorem nk_capD (hn : 2 ^ 100 ≤ n) : (par n).capD ≤ 2 ^ (n / 2 + 8) := by
  rw [par_capD, ← par_capL]; exact nk_capL n hn

/-- `log₂ n` is tiny: `2^90 (log₂ n + 1) ≤ n`. -/
theorem nk_logn (hn : 2 ^ 100 ≤ n) : 2 ^ 90 * (Nat.log2 n + 1) ≤ n := by
  have h := nk_d n hn
  have hd : (par n).d = 2 ^ 55 * (Nat.log2 n + 1) := by rw [par_d]; rfl
  rw [hd, ← mul_assoc, ← pow_add] at h; exact h

/-- Main primes: `P ≤ 2^(L0+k0)` with `L0 + k0 ≤ 5004 n / 10000`. -/
theorem nk_P (hn : 2 ^ 100 ≤ n) {P : ℕ} (hP : P ∈ primeSet (par n).L0 (par n).k0) :
    P ≤ 2 ^ (5004 * n / 10000) := by
  refine nk_mono (mem_primeSet hP).2.2 ?_
  have hL := nk_logn n hn
  rw [par_L0, par_k0]; omega

end

end SS.Fast.Numbers
