import Submission.Fast.Assembly.Full
import Submission.Fast.Numbers.Asym

/-!
# The parameters as functions of `n`

Block size `d = 2^55 (log₂ n + 1)` grows with `n`, so the pattern count is `2^(n/2^45)` at most while the bias
term `4^n exp(-2^(ε d)/2)` vanishes.
-/

open Filter Topology Finset SS.Fast.Checksum

namespace SS.Fast.Numbers

def dN (n : ℕ) : ℕ := 2 ^ 55 * (Nat.log2 n + 1)

def par (n : ℕ) : Par where
  Kp := n
  cap0 := 2 ^ (n - n / 2 - n / 111)
  Nv := 30 * n
  Lv := Nat.log2 (30 * n) + 1
  Kv := n
  L0 := 5003 * n / 10000 + 1
  k0 := Nat.log2 n + 3
  K0 := n ^ 2
  q := n / dN n
  d := dN n
  s := n % dN n
  Kc := n
  Nc := 2 ^ (4873 * n / 10000 + 1)
  MM := 2 ^ (2 * n)
  m := 2 * (n / 2000)
  h := n / 2000
  L' := 47 * (2 * (n / 2000)) / 100
  k' := Nat.log2 n + 3
  Ka := n ^ 2
  cap := 2 ^ (4999 * n / 10000 + 1)
  Ntr := n ^ 6
  capL := (Cc (dN n) * (Cc (dN n) * Cc (dN n))) ^ (n / dN n) * 2 ^ (n / 2 ^ 20 + 1) *
    2 ^ (4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + n / dN n + 2)
  capD := (Cc (dN n) * (Cc (dN n) * Cc (dN n))) ^ (n / dN n) * 2 ^ (n / 2 ^ 20 + 1) *
    2 ^ (4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + n / dN n + 2)

theorem par_Kp (n : ℕ) : (par n).Kp = n := rfl
theorem par_cap0 (n : ℕ) : (par n).cap0 = 2 ^ (n - n / 2 - n / 111) := rfl
theorem par_Nv (n : ℕ) : (par n).Nv = 30 * n := rfl
theorem par_Lv (n : ℕ) : (par n).Lv = Nat.log2 (30 * n) + 1 := rfl
theorem par_Kv (n : ℕ) : (par n).Kv = n := rfl
theorem par_L0 (n : ℕ) : (par n).L0 = 5003 * n / 10000 + 1 := rfl
theorem par_k0 (n : ℕ) : (par n).k0 = Nat.log2 n + 3 := rfl
theorem par_K0 (n : ℕ) : (par n).K0 = n ^ 2 := rfl
theorem par_q (n : ℕ) : (par n).q = n / dN n := rfl
theorem par_d (n : ℕ) : (par n).d = dN n := rfl
theorem par_s (n : ℕ) : (par n).s = n % dN n := rfl
theorem par_Kc (n : ℕ) : (par n).Kc = n := rfl
theorem par_Nc (n : ℕ) : (par n).Nc = 2 ^ (4873 * n / 10000 + 1) := rfl
theorem par_MM (n : ℕ) : (par n).MM = 2 ^ (2 * n) := rfl
theorem par_m (n : ℕ) : (par n).m = 2 * (n / 2000) := rfl
theorem par_h (n : ℕ) : (par n).h = n / 2000 := rfl
theorem par_Lp (n : ℕ) : (par n).L' = 47 * (2 * (n / 2000)) / 100 := rfl
theorem par_kp (n : ℕ) : (par n).k' = Nat.log2 n + 3 := rfl
theorem par_Ka (n : ℕ) : (par n).Ka = n ^ 2 := rfl
theorem par_cap (n : ℕ) : (par n).cap = 2 ^ (4999 * n / 10000 + 1) := rfl
theorem par_Ntr (n : ℕ) : (par n).Ntr = n ^ 6 := rfl
theorem par_capL (n : ℕ) : (par n).capL = (Cc (dN n) * (Cc (dN n) * Cc (dN n))) ^ (n / dN n) *
    2 ^ (n / 2 ^ 20 + 1) * 2 ^ (4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + n / dN n + 2) := rfl
theorem par_capD (n : ℕ) : (par n).capD = (Cc (dN n) * (Cc (dN n) * Cc (dN n))) ^ (n / dN n) *
    2 ^ (n / 2 ^ 20 + 1) * 2 ^ (4999 * n / 10000 + 1 + (4 * n / 2 ^ 20 + 1) + n / dN n + 2) := rfl

theorem dN_pos (n : ℕ) : 0 < dN n := by unfold dN; positivity

theorem nn_par (n : ℕ) : nn (q := (par n).q) (d := (par n).d) (par n).s = n := by
  simp only [nn, par]; exact Nat.div_add_mod' n (dN n)

theorem qd_le (n : ℕ) : (par n).q * (par n).d ≤ n := by simp only [par]; exact Nat.div_mul_le_self n _

theorem s_lt (n : ℕ) : (par n).s < (par n).d := by simp only [par]; exact Nat.mod_lt _ (dN_pos n)

theorem log2_pos_two_pow (n : ℕ) (hn : n ≠ 0) : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn

/-- `2^55`, kept opaque so that no tactic evaluates `2^(2^55)`. -/
irreducible_def E55 : ℕ := 2 ^ 55

/-- `2^d ≤ (2n)^(2^55)`. -/
theorem two_pow_dN_le (n : ℕ) (hn : n ≠ 0) : 2 ^ dN n ≤ (2 * n) ^ E55 := by
  unfold dN; rw [E55_def]
  rw [mul_comm, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [pow_succ]; have := Nat.log2_self_le hn; omega

theorem two_pow_dN_le_real (n : ℕ) (hn : n ≠ 0) (k : ℕ) :
    (2 : ℝ) ^ (k * (par n).d) ≤ (2 : ℝ) ^ (k * E55) * (n : ℝ) ^ (k * E55) := by
  have h := two_pow_dN_le n hn
  rw [show (par n).d = dN n from rfl]
  have h' : ((2 ^ dN n : ℕ) : ℝ) ≤ (((2 * n) ^ E55 : ℕ) : ℝ) := Nat.cast_le.mpr h
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at h'
  rw [pow_mul', pow_mul', pow_mul', ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by rw [← mul_pow]; exact h') k

theorem card_Pat_eq (q d : ℕ) : Fintype.card (Pat q d) = (Cc d * (Cc d * Cc d)) ^ q := by
  simp [Pat, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]

theorem aux26 (X : ℕ) (h : 1 ≤ X) : 2 ^ 26 * X + 1 ≤ 2 ^ 27 * X := by
  have : 2 ^ 27 * X = 2 ^ 26 * X + 2 ^ 26 * X := by ring
  rw [this]; have : 1 ≤ 2 ^ 26 * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem aux45 (L : ℕ) : 3 * (82 + L) * 2 ^ 45 ≤ 2 ^ 55 * (L + 1) := by
  have e : (2 : ℕ) ^ 55 = 2 ^ 45 * 1024 := by rw [show (55 : ℕ) = 45 + 10 by rfl, pow_add]; rfl
  rw [e]
  have : 3 * (82 + L) ≤ 1024 * (L + 1) := by omega
  calc 3 * (82 + L) * 2 ^ 45 ≤ 1024 * (L + 1) * 2 ^ 45 := Nat.mul_le_mul_right _ this
    _ = _ := by ring

/-- `2^(-45)`, kept opaque. -/
noncomputable irreducible_def e45 : ℝ := (2 : ℝ) ^ (-45 : ℝ)

theorem e45_eq : e45 = 1 / 2 ^ 45 := by rw [e45_def, Real.rpow_neg (by norm_num)]; norm_num

theorem e45_pos : 0 < e45 := by rw [e45_eq]; positivity

theorem e45_le : e45 ≤ 1 / 1000 := by rw [e45_eq]; norm_num

/-- `|Pat| ≤ 2^(n/2^45)`. -/
theorem card_Pat_le (n : ℕ) (hn : n ≠ 0) :
    (Fintype.card (Pat (par n).q (par n).d) : ℝ) ≤ (2 : ℝ) ^ (e45 * n) := by
  set L := Nat.log2 n
  have hd : (par n).d = 2 ^ 55 * (L + 1) := rfl
  have hq : (par n).q * (2 ^ 55 * (L + 1)) ≤ n := by rw [← hd]; exact qd_le n
  have hL : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hCc : Cc (par n).d ≤ 2 ^ (82 + L) := by
    rw [hd]; unfold Cc
    have : 2 ^ (82 + L) = 2 ^ 27 * 2 ^ 55 * 2 ^ L := by rw [pow_add, show (82 : ℕ) = 27 + 55 by rfl, pow_add]
    rw [this]
    have h2 : 2 ^ 26 * (2 ^ 55 * (L + 1)) + 1 ≤ 2 ^ 27 * (2 ^ 55 * (L + 1)) :=
      aux26 _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
    calc _ ≤ 2 ^ 27 * (2 ^ 55 * (L + 1)) := h2
      _ ≤ 2 ^ 27 * (2 ^ 55 * 2 ^ L) := by gcongr
      _ = _ := by ring
  have hcard : Fintype.card (Pat (par n).q (par n).d) ≤ 2 ^ (3 * (par n).q * (82 + L)) := by
    rw [card_Pat_eq]
    calc (Cc _ * (Cc _ * Cc _)) ^ (par n).q ≤ (2 ^ (82 + L) * (2 ^ (82 + L) * 2 ^ (82 + L))) ^ (par n).q := by
          gcongr
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_mul]; ring_nf
  have hexp : (3 * (par n).q * (82 + L) : ℝ) ≤ e45 * n := by
    have h1 : (3 * (par n).q * (82 + L)) * 2 ^ 45 ≤ n := by
      calc (3 * (par n).q * (82 + L)) * 2 ^ 45 ≤ (par n).q * (2 ^ 55 * (L + 1)) := by
            have := Nat.mul_le_mul_left (par n).q (aux45 L)
            calc (3 * (par n).q * (82 + L)) * 2 ^ 45 = (par n).q * (3 * (82 + L) * 2 ^ 45) := by ring
              _ ≤ _ := this
        _ ≤ n := hq
    have h1' : ((3 * (par n).q * (82 + L)) * 2 ^ 45 : ℝ) ≤ n := by exact_mod_cast h1
    rw [e45_eq]
    have : (0 : ℝ) < 2 ^ 45 := by positivity
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ this]
    exact h1'
  calc (Fintype.card (Pat (par n).q (par n).d) : ℝ) ≤ ((2 ^ (3 * (par n).q * (82 + L)) : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = (2 : ℝ) ^ ((3 * (par n).q * (82 + L) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hexp)

attribute [irreducible] par

end SS.Fast.Numbers
