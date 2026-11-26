import Submission.Fast.HL.SuAll
import Submission.Fast.Numbers.NkBase
import Submission.Fast.Numbers.Hyp
import Submission.Fast.Det.OutM

/-!
# The checksum output's accuracy

`er_hout`: the machine's checksum output `spOutC` meets `full_err_low`'s `hout` with any `η` that bounds
`out_err`'s right side.  `er_acc`: at the fixed-point precision `F = L = erL n = 5n/2` that bound is `≤ 1/8`
at `par n` (for `2^100 ≤ n`).  At the low precision `F = 2(log n + 6)`, `L = log n + 6` it is far above `1/8`,
since `MM = 2^(2n)` and `2^n/P ≈ 2^(0.4997 n)` multiply the per-term rounding error.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det SS.Fast.Impl.HL

namespace SS.Fast.Numbers

theorem er_Mc (n : ℕ) (hn : 2 ^ 20 ≤ n) (P : ℕ) [NeZero P]
    (hP : (P : ℝ) ≤ (2 : ℝ) ^ ((ηq : ℝ) * nn (q := (par n).q) (d := (par n).d) (par n).s + 1))
    (b φ : Co (par n).q (par n).d (par n).s → ZMod P) (ω : LI (par n).q (par n).d → Option (ZMod P))
    (hG : Good b φ ω) (pt : Pat (par n).q (par n).d) (hv : Checksum.Valid (q := _) (d := _) pt) (ht : TabOK pt) :
    Mc1 b φ ω pt ≤ 2 ^ (21 * n / 20) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (2 ^ 20 : ℝ) ≤ n := by exact_mod_cast hn
  rw [nn_par] at hP
  have hM := (hG pt hv).2.2
  have hMc : (Mc b φ ω pt : ℝ) ≤ capM P (par n).q (par n).d (par n).s pt := by
    unfold Mc; rw [card_Mt]; exact hM
  -- the cap
  have hα0 := αq_nonneg (s := (par n).s) pt
  have hα1 := αq_le_one (s := (par n).s) pt
  have hU : -((Uz pt : ℝ)) ≤ 567045 * (par n).d * (par n).q := by
    have : -(Uz pt) ≤ 567045 * (par n).d * (par n).q := by
      unfold Uz TD TA TE
      rw [← sum_add_distrib, ← sum_sub_distrib]
      have : ∑ j, (SD pt j - (SA pt j + SE pt j)) ≤ ∑ _j : Fin (par n).q, (567045 * (par n).d : ℤ) :=
        sum_le_sum fun j _ => by have := ht j; linarith
      rw [sum_const, card_univ, Fintype.card_fin] at this
      simp only [nsmul_eq_mul] at this
      have e : -∑ j, (SA pt j + SE pt j - SD pt j) = ∑ j, (SD pt j - (SA pt j + SE pt j)) := by
        rw [← sum_neg_distrib]; congr 1; ext j; ring
      rw [e]; push_cast at this ⊢; linarith
    exact_mod_cast this
  have hqd := qd_le n
  have hqdR : ((par n).q : ℝ) * (par n).d ≤ n := by exact_mod_cast hqd
  have hq := q_le n
  have hαU : -((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) ≤ 567045 / 2 ^ 20 * n := by
    have ha0 : (0 : ℝ) ≤ αq (par n).s pt := by exact_mod_cast hα0
    have ha1 : (αq (par n).s pt : ℝ) ≤ 1 := by exact_mod_cast hα1
    rcases le_or_gt 0 (Uz pt : ℝ) with h | h
    · have : 0 ≤ (αq (par n).s pt : ℝ) * (Uz pt : ℝ) := mul_nonneg ha0 h
      have : (0 : ℝ) ≤ n := by linarith
      have : 0 ≤ 567045 / 2 ^ 20 * (n : ℝ) := by positivity
      have : (0 : ℝ) ≤ (αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20 := by positivity
      linarith
    · have h2 : -((αq (par n).s pt : ℝ) * (Uz pt : ℝ)) ≤ -(Uz pt : ℝ) := by nlinarith
      have h3 : -(Uz pt : ℝ) ≤ 567045 * n := by nlinarith
      have : -((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) = -((αq (par n).s pt : ℝ) * (Uz pt : ℝ)) / 2 ^ 20 := by
        ring
      rw [this, div_le_iff₀ (by norm_num)]; nlinarith
  have hcard := card_Pat_le n hn0
  have he45 : e45 ≤ 1 / 1000 := e45_le
  have he0 := e45_pos
  have hcap : capM P (par n).q (par n).d (par n).s pt ≤ (2 : ℝ) ^ (21 * n / 20) := by
    unfold capM
    rw [nn_par, εq_real]
    have hexp : -((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) + 4 * ((εq : ℚ) : ℝ) * (par n).q * (par n).d +
        (par n).q ≤ 567045 / 2 ^ 20 * n + 4 / 2 ^ 20 * n + 1 / 2 ^ 20 * n := by
      rw [εq_real]
      have : (0 : ℝ) ≤ (par n).q := Nat.cast_nonneg _
      nlinarith
    have hP2 : (2 : ℝ) * P ≤ 2 ^ ((501 / 1000 : ℝ) * n + 2) := by
      have : (ηq : ℝ) = 501 / 1000 := by norm_num [ηq]
      rw [this] at hP
      rw [Real.rpow_add (by norm_num), Real.rpow_two]
      have h2 : (2 : ℝ) ^ ((501 / 1000 : ℝ) * n + 1) = 2 ^ ((501 / 1000 : ℝ) * n) * 2 := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
      rw [h2] at hP; nlinarith
    have hE : (2 : ℝ) ^ (-((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) + 4 * ((εq : ℚ) : ℝ) * (par n).q *
        (par n).d + (par n).q) ≤ 2 ^ (567045 / 2 ^ 20 * (n : ℝ) + 4 / 2 ^ 20 * n + 1 / 2 ^ 20 * n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hε : (2 : ℝ) ^ (1 / 2 ^ 20 * (n : ℝ)) = (2 : ℝ) ^ (1 / 2 ^ 20 * (n : ℝ)) := rfl
    calc (Fintype.card (Pat (par n).q (par n).d) : ℝ) * (2 : ℝ) ^ (1 / 2 ^ 20 * (n : ℝ)) *
          (2 * P * 2 ^ (-((αq (par n).s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) + 4 * (1 / 2 ^ 20) * (par n).q *
            (par n).d + (par n).q))
        ≤ (2 : ℝ) ^ (e45 * n) * (2 : ℝ) ^ (1 / 2 ^ 20 * (n : ℝ)) *
          (2 ^ ((501 / 1000 : ℝ) * n + 2) * 2 ^ (567045 / 2 ^ 20 * (n : ℝ) + 4 / 2 ^ 20 * n + 1 / 2 ^ 20 * n)) := by
          rw [εq_real] at hE
          apply mul_le_mul (mul_le_mul_of_nonneg_right hcard (by positivity))
            (mul_le_mul hP2 hE (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((e45 + 1 / 2 ^ 20 + 501 / 1000 + 567050 / 2 ^ 20) * n + 2) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (21 * n / 20) := by
          rw [show ((2 : ℝ) ^ (21 * n / 20)) = (2 : ℝ) ^ ((21 * n / 20 : ℕ) : ℝ) from
            (Real.rpow_natCast 2 (21 * n / 20)).symm]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have h20 : (21 * (n : ℝ)) / 20 - 1 ≤ ((21 * n / 20 : ℕ) : ℝ) := by
            have : 21 * n < 20 * (21 * n / 20 + 1) := by omega
            have : (21 * (n : ℝ)) < 20 * (((21 * n / 20 : ℕ) : ℝ) + 1) := by exact_mod_cast this
            linarith
          nlinarith
  have hMcR : (Mc b φ ω pt : ℝ) ≤ (2 : ℝ) ^ (21 * n / 20) := hMc.trans hcap
  have hMcN : Mc b φ ω pt ≤ 2 ^ (21 * n / 20) := by exact_mod_cast hMcR
  unfold Mc1
  exact max_le hMcN (Nat.one_le_two_pow)


theorem er_hout {n : ℕ} (p : Par) (e : Fin n ≃ Co p.q p.d p.s) (F L : ℕ) (a : Fin n → ℤ) (s : ℤ)
    (hN : 0 < p.Nc) (M : ℕ) (hM1 : 0 < M)
    (hMc : ∀ u (P : ℕ) [NeZero P], P ∈ primeSet p.L0 p.k0 → ∀ (φ : Co p.q p.d p.s → ZMod P) ω,
      Good (bCo e (cOf p.Nv a u)) φ ω → ∀ pt, Checksum.Valid (q := _) (d := _) pt → TabOK pt →
        Mc1 (bCo e (cOf p.Nv a u)) φ ω pt ≤ M)
    (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F) (hD : ((n : ℝ) + 1) * Dz' F L ≤ 1) (η : ℝ)
    (hacc : ∀ P ∈ primeSet p.L0 p.k0, (Fintype.card (Pat p.q p.d) : ℝ) *
      ((2 : ℝ) ^ n / P * (M * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F))) ≤ η) :
    ∀ u (P : ℕ) [NeZero P], P ∈ primeSet p.L0 p.k0 → ∀ j ≤ n * p.Nv,
      ∃ en : ∀ (φ : Co p.q p.d p.s → ZMod P) ω pt,
          Mt (bCo e (cOf p.Nv a u)) φ ω pt ≃ Fin (Mc (bCo e (cOf p.Nv a u)) φ ω pt),
        ∀ φ ω idx, Good (bCo e (cOf p.Nv a u)) φ ω → ∃ z, spOutC p e F L a s u P j φ ω idx = some z ∧
          ‖z - est (bCo e (cOf p.Nv a u)) φ ω ((tOf n p.Nv s j : ℤ) : ZMod P) p.Nc p.MM (en φ ω) idx‖ ≤ η := by
  intro u P _ hP j _
  refine ⟨fun φ ω => enM (bCo e (cOf p.Nv a u)) φ ω, fun φ ω idx hG => ?_⟩
  unfold spOutC
  rw [dif_neg (NeZero.ne P)]
  refine ⟨_, rfl, ?_⟩
  exact (out_errM e F L p.Nc p.MM (bCo e (cOf p.Nv a u)) φ ω _ M idx hN hM1 (hMc u P hP φ ω hG) hF hL hD).trans
    (hacc P hP)

/-- The fixed-point precision (both `F` and `L`) that the error bound needs. -/
def erL (n : ℕ) : ℕ := 8 * n / 5

theorem er_Q {n : ℕ} (hn : 2 ^ 100 ≤ n) :
    (n + 1) * (30 * erL n + 11) + 4 ≤ 2 ^ (2 * Nat.log2 n + 10) := by
  have hlg := nk_log n
  set l := Nat.log2 n
  have h1 : n + 1 ≤ 2 ^ (l + 1) + 2 ^ (l + 1) := by have := Nat.one_le_two_pow (n := l + 1); omega
  have h2 : 30 * erL n + 11 + 4 ≤ 2 ^ (l + 1) * 2 ^ 7 := by unfold erL; omega
  have h3 : (n + 1) * (30 * erL n + 11 + 4) ≤ (2 ^ (l + 1) + 2 ^ (l + 1)) * (2 ^ (l + 1) * 2 ^ 7) :=
    Nat.mul_le_mul h1 h2
  have e : (2 ^ (l + 1) + 2 ^ (l + 1)) * (2 ^ (l + 1) * 2 ^ 7) = 2 ^ (2 * l + 10) := by
    rw [← two_mul, ← pow_succ', ← pow_add, ← pow_add]; congr 1; ring
  have h4 : (n + 1) * (30 * erL n + 11) + 4 ≤ (n + 1) * (30 * erL n + 11 + 4) := by nlinarith
  omega

/-- The natural-number core of `er_acc`. -/
theorem er_accN {n : ℕ} (hn : 2 ^ 100 ≤ n) {P : ℕ} (hP : P ∈ primeSet (par n).L0 (par n).k0) :
    8 * (Det.nPat (par n).q (par n).d * 2 ^ (n + 21 * n / 20) * ((n + 1) * (30 * erL n + 11) + 4)) ≤ P * 2 ^ erL n := by
  have hC := nk_nPat n hn
  have hl := nk_logn n hn
  have hQ := er_Q hn
  set l := Nat.log2 n
  have hPl := (mem_primeSet hP).2.1
  rw [par_L0] at hPl
  have hL : 8 * (Det.nPat (par n).q (par n).d * 2 ^ (n + 21 * n / 20) * ((n + 1) * (30 * erL n + 11) + 4)) ≤
      2 ^ (3 + (n / 2 ^ 20 + (n + 21 * n / 20) + (2 * l + 10))) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, pow_add 2 3]
    exact Nat.mul_le_mul_left _ (nk_mul (nk_mul hC le_rfl) hQ)
  refine hL.trans ?_
  have hR : 2 ^ (5003 * n / 10000 + 1 + erL n) ≤ P * 2 ^ erL n := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ hPl.le
  refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hR
  norm_num at hl
  unfold erL
  omega

/-- **The checksum output's error bound is `≤ 1/8` at precision `erL n`, with `M = 2^(21n/20)`.** -/
theorem er_acc {n : ℕ} (hn : 2 ^ 100 ≤ n) (P : ℕ) (hP : P ∈ primeSet (par n).L0 (par n).k0) :
    (Fintype.card (Pat (par n).q (par n).d) : ℝ) *
      ((2 : ℝ) ^ n / P * (((2 ^ (21 * n / 20) : ℕ) : ℝ) *
        (((n : ℝ) + 1) * Dz' (erL n) (erL n) + 4 / 2 ^ erL n))) ≤ 1 / 8 := by
  have h := er_accN hn hP
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (mem_primeSet hP).1.pos
  rw [Det.card_Pat_eq]
  have hR : (8 : ℝ) * ((Det.nPat (par n).q (par n).d : ℝ) * 2 ^ (n + 21 * n / 20) *
      (((n : ℝ) + 1) * (30 * (erL n : ℝ) + 11) + 4)) ≤ P * 2 ^ erL n := by exact_mod_cast h
  have hX : (0 : ℝ) < 2 ^ erL n := by positivity
  have e : (Det.nPat (par n).q (par n).d : ℝ) * ((2 : ℝ) ^ n / P * (((2 ^ (21 * n / 20) : ℕ) : ℝ) *
      (((n : ℝ) + 1) * Dz' (erL n) (erL n) + 4 / 2 ^ erL n))) =
      ((Det.nPat (par n).q (par n).d : ℝ) * 2 ^ (n + 21 * n / 20) *
        (((n : ℝ) + 1) * (30 * (erL n : ℝ) + 11) + 4)) / (P * 2 ^ erL n) := by
    unfold Dz'
    push_cast
    rw [pow_add]
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  linarith

theorem er_F8 {n : ℕ} (hn : 2 ^ 100 ≤ n) : 8 ≤ erL n := by unfold erL; omega

theorem er_L30 {n : ℕ} (hn : 2 ^ 100 ≤ n) : 30 * erL n ≤ 2 ^ erL n := by
  have h := nk_self (erL n - 5)
  have : 2 ^ erL n = 2 ^ 5 * 2 ^ (erL n - 5) := by rw [← pow_add]; congr 1; have := er_F8 hn; omega
  rw [this]; have : 100 ≤ erL n := by unfold erL; omega
  omega

theorem er_hD {n : ℕ} (hn : 2 ^ 100 ≤ n) : ((n : ℝ) + 1) * Dz' (erL n) (erL n) ≤ 1 := by
  have hQ := er_Q hn
  have hl := nk_logn n hn
  have h2 : 2 ^ (2 * Nat.log2 n + 10) ≤ 2 ^ erL n :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num at hl; unfold erL; omega)
  have h : (n + 1) * (30 * erL n + 11) ≤ 2 ^ erL n := by omega
  have hR : ((n : ℝ) + 1) * (30 * (erL n : ℝ) + 11) ≤ 2 ^ erL n := by exact_mod_cast h
  have hX : (0 : ℝ) < 2 ^ erL n := by positivity
  have e : ((n : ℝ) + 1) * Dz' (erL n) (erL n) = ((n : ℝ) + 1) * (30 * (erL n : ℝ) + 11) / 2 ^ erL n := by
    unfold Dz'; field_simp; ring
  rw [e, div_le_one hX]; exact hR

end SS.Fast.Numbers
