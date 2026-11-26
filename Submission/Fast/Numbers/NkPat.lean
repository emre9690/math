import Submission.Fast.Numbers.NkBase

/-!
# Per-pattern exponents

For a valid pattern the label probability satisfies `α (TD - TA) ≤ Γ 2^20 n`, so the base exponent is
`0.0011 n ≤ eB ≤ 0.4999 n + 1`. Hence `Hc P Bz + Bz ≤ 2^(⌊0.4999 n⌋ + 3)`.
-/

open Finset SS.Fast.Checksum SS.Fast.Impl.HL

namespace SS.Fast.Numbers

section
variable {q d : ℕ} (s : ℕ)

theorem nk_TA_le {pt : Pat q d} (hV : Checksum.Valid pt) : TA pt ≤ TD pt :=
  sum_le_sum fun j _ => (hV j).1

theorem nk_TE_le {pt : Pat q d} (hV : Checksum.Valid pt) : TE pt ≤ TD pt :=
  sum_le_sum fun j _ => (hV j).2.1

theorem nk_α_nonneg (pt : Pat q d) : 0 ≤ αq s pt := by
  unfold αq; split_ifs with h
  · norm_num
  · push_neg at h
    have h0 : (0 : ℚ) ≤ Γq * 2 ^ 20 * nn (q := q) (d := d) s := by unfold Γq; positivity
    exact div_nonneg h0 (by linarith)

theorem nk_α_TD {pt : Pat q d} (hV : Checksum.Valid pt) :
    0 ≤ αq s pt * ((TD pt : ℚ) - TA pt) ∧
      αq s pt * ((TD pt : ℚ) - TA pt) ≤ Γq * 2 ^ 20 * nn (q := q) (d := d) s := by
  have h1 : (TA pt : ℚ) ≤ TD pt := by exact_mod_cast nk_TA_le hV
  have h2 : (TE pt : ℚ) ≤ TD pt := by exact_mod_cast nk_TE_le hV
  have hW : (Wz pt : ℚ) = 2 * TD pt - TA pt - TE pt := by unfold Wz; push_cast; ring
  refine ⟨mul_nonneg (nk_α_nonneg s pt) (by linarith), ?_⟩
  unfold αq; split_ifs with h
  · rw [hW] at h; linarith
  · push_neg at h
    have h0 : (0 : ℚ) ≤ Γq * 2 ^ 20 * nn (q := q) (d := d) s := by unfold Γq; positivity
    have hWp : (0 : ℚ) < Wz pt := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hWp]
    exact mul_le_mul_of_nonneg_left (by rw [hW]; linarith) h0

theorem nk_eB_le {pt : Pat q d} (hV : Checksum.Valid pt) :
    eB s pt ≤ 4999 * nn (q := q) (d := d) s / 10000 + 1 := by
  obtain ⟨_, h2⟩ := nk_α_TD s hV
  unfold eB
  rw [Int.toNat_le, Int.ceil_le]
  simp only [Int.cast_sub, Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast]
  set N := nn (q := q) (d := d) s
  have hN : 4999 * N < 10000 * (4999 * N / 10000 + 1) := by omega
  have hN' : (4999 : ℚ) * N < 10000 * ((4999 * N / 10000 + 1 : ℕ) : ℚ) := by exact_mod_cast hN
  generalize ((4999 * N / 10000 + 1 : ℕ) : ℚ) = X at *
  unfold ηq τq Γq at *
  have : αq s pt * ((TD pt : ℚ) - TA pt) / 2 ^ 20 ≤ 4988 / 10000 * N := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

theorem nk_eB_ge {pt : Pat q d} (hV : Checksum.Valid pt) :
    11 * nn (q := q) (d := d) s / 10000 ≤ eB s pt := by
  obtain ⟨h1, _⟩ := nk_α_TD s hV
  set N := nn (q := q) (d := d) s
  have hN : ((11 * N / 10000 : ℕ) : ℚ) * 10000 ≤ 11 * N := by
    have : 11 * N / 10000 * 10000 ≤ 11 * N := Nat.div_mul_le_self _ _
    exact_mod_cast this
  unfold eB
  try simp only [Int.cast_sub, Nat.cast_pow, Nat.cast_ofNat]
  have hv : ((11 * N / 10000 : ℕ) : ℚ) ≤ (ηq - τq) * N + αq s pt * ((TD pt : ℚ) - TA pt) / 2 ^ 20 := by
    unfold ηq τq
    have : 0 ≤ αq s pt * ((TD pt : ℚ) - TA pt) / 2 ^ 20 := by positivity
    linarith
  have hc := le_trans hv (Int.le_ceil _)
  have h0 : (0 : ℤ) ≤ ⌈(ηq - τq) * N + αq s pt * ((TD pt : ℚ) - TA pt) / 2 ^ 20⌉ := by
    have : (0 : ℚ) ≤ ((11 * N / 10000 : ℕ) : ℚ) := by positivity
    exact_mod_cast le_trans this hc
  rw [Int.le_toNat h0]
  have : (((11 * N / 10000 : ℕ) : ℤ) : ℚ) ≤ ((⌈(ηq - τq) * N + αq s pt * ((TD pt : ℚ) - TA pt) / 2 ^ 20⌉ : ℤ) : ℚ) := by
    rw [Int.cast_natCast]; exact hc
  exact Int.cast_le.mp this

/-- `Hc P (2^e) ≤ 2^(a - e) + 1` for `P ≤ 2^a`. -/
theorem nk_Hc {P a e : ℕ} (hP : P ≤ 2 ^ a) : Hc P (2 ^ e) ≤ 2 ^ (a - e) + 1 := by
  unfold Hc
  have hB : 0 < 2 ^ e := by positivity
  have h1 : (P + 2 ^ e - 1) / 2 ^ e ≤ P / 2 ^ e + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hB]
    have := Nat.lt_div_mul_add (a := P) hB
    generalize 2 ^ e = B at *
    generalize P / B = Q at *
    have e1 : B * (Q + 1) = Q * B + B := by ring
    rw [e1]; generalize Q * B = X at *; omega
  have h2 : P / 2 ^ e ≤ 2 ^ (a - e) := by
    rcases le_total e a with h | h
    · calc P / 2 ^ e ≤ 2 ^ a / 2 ^ e := Nat.div_le_div_right hP
        _ = 2 ^ (a - e) := Nat.pow_div h (by norm_num)
    · calc P / 2 ^ e ≤ 2 ^ a / 2 ^ e := Nat.div_le_div_right hP
        _ ≤ 2 ^ e / 2 ^ e := Nat.div_le_div_right (Nat.pow_le_pow_right (by norm_num) h)
        _ = 1 := Nat.div_self hB
        _ ≤ 2 ^ (a - e) := Nat.one_le_two_pow
  omega

theorem nk_Hc_mul {P B : ℕ} (hB : 0 < B) : Hc P B * B ≤ P + B := by
  unfold Hc; exact le_trans (Nat.div_mul_le_self _ _) (by omega)

theorem nk_prodRz (pt : Pat q d) : ∏ j, Rz s pt j ≤ 2 ^ (2 * (q * d)) := by
  have : ∏ j, Rz s pt j ≤ ∏ _j : Fin q, 2 ^ (2 * d) :=
    prod_le_prod' fun j _ => Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul] at this
  exact le_trans this (le_of_eq (by ring_nf))

end

/-- The high-digit bound used for `HB`. -/
def nkHB (n : ℕ) : ℕ := 2 ^ (4999 * n / 10000 + 3)

section
variable (n : ℕ)

theorem nk_eB_par (hn : 2 ^ 100 ≤ n) (pt : Pat (par n).q (par n).d) (hV : Checksum.Valid pt) :
    11 * n / 10000 ≤ eB (par n).s pt ∧ eB (par n).s pt ≤ 4999 * n / 10000 + 1 := by
  have a := nk_eB_ge (par n).s hV
  have b := nk_eB_le (par n).s hV
  rw [nn_par] at a b; exact ⟨a, b⟩

theorem nk_zH (hn : 2 ^ 100 ≤ n) {P : ℕ} (hP : P ∈ primeSet (par n).L0 (par n).k0)
    (pt : Pat (par n).q (par n).d) (hV : Checksum.Valid pt) :
    Hc P (Bz (par n).s pt) + Bz (par n).s pt ≤ nkHB n := by
  obtain ⟨h1, h2⟩ := nk_eB_par n hn pt hV
  have hH := nk_Hc (e := eB (par n).s pt) (nk_P n hn hP)
  have hB : Bz (par n).s pt ≤ 2 ^ (4999 * n / 10000 + 1) := Nat.pow_le_pow_right (by norm_num) h2
  have hE : 2 ^ (5004 * n / 10000 - eB (par n).s pt) ≤ 2 ^ (4999 * n / 10000 + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold nkHB Bz at *
  have : 2 ^ (4999 * n / 10000 + 3) = 4 * 2 ^ (4999 * n / 10000 + 1) := by
    rw [show 4999 * n / 10000 + 3 = 4999 * n / 10000 + 1 + 2 by omega, pow_add]; ring
  rw [this]; have := Nat.one_le_two_pow (n := 4999 * n / 10000 + 1); omega

theorem nk_zB (hn : 2 ^ 100 ≤ n) {P w : ℕ} (hw : 4 * n + 4 ≤ w) (hP : P ∈ primeSet (par n).L0 (par n).k0)
    (pt : Pat (par n).q (par n).d) (hV : Checksum.Valid pt) : P + 2 ^ eB (par n).s pt < 2 ^ w := by
  obtain ⟨_, h2⟩ := nk_eB_par n hn pt hV
  have := nk_add (nk_mono (nk_P n hn hP) (le_refl (5004 * n / 10000)))
    (nk_mono (le_refl (2 ^ eB (par n).s pt)) (show eB (par n).s pt ≤ 5004 * n / 10000 by omega))
  exact nk_pw this (by omega)

theorem nk_zK (hn : 2 ^ 100 ≤ n) {P w : ℕ} (hw : 4 * n + 4 ≤ w) (hP : P ∈ primeSet (par n).L0 (par n).k0)
    (pt : Pat (par n).q (par n).d) (hV : Checksum.Valid pt) :
    Hc P (Bz (par n).s pt) * Rmax (par n).d ^ (par n).q * Bz (par n).s pt < 2 ^ w := by
  have hB : 0 < Bz (par n).s pt := by unfold Bz; positivity
  have h1 := nk_Hc_mul (P := P) hB
  have h2 : P + Bz (par n).s pt ≤ 2 ^ (5004 * n / 10000 + 1) := by
    have := nk_zB n hn (le_refl _) hP pt hV
    obtain ⟨_, h2⟩ := nk_eB_par n hn pt hV
    unfold Bz
    exact nk_add (nk_P n hn hP) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : Rmax (par n).d ^ (par n).q ≤ 2 ^ (2 * n) := by
    unfold Rmax; rw [← pow_mul]; apply Nat.pow_le_pow_right (by norm_num)
    have := qd_le n; nlinarith
  have : Hc P (Bz (par n).s pt) * Rmax (par n).d ^ (par n).q * Bz (par n).s pt ≤
      2 ^ (5004 * n / 10000 + 1 + 2 * n) := by
    calc _ = Hc P (Bz (par n).s pt) * Bz (par n).s pt * Rmax (par n).d ^ (par n).q := by ring
      _ ≤ _ := nk_mul (le_trans h1 h2) h3
  exact nk_pw this (by omega)

theorem nk_zR {w : ℕ} (hw : 4 * n + 4 ≤ w) (pt : Pat (par n).q (par n).d) :
    ∏ j, Rz (par n).s pt j < 2 ^ (w - 2) := by
  have h := nk_prodRz (par n).s pt
  have := qd_le n
  exact nk_pw2 h (by omega)

end

end SS.Fast.Numbers
