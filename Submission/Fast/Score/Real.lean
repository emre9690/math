import Submission.Fast.Score.Check
import Submission.Fast.Score.Rows
import Submission.Fast.Score.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The score tables over the reals

`sF b = kF b / T`, `sG b = kG b / T`; arc `j` uses the weight `wt j b = 2^{min(sF(b+j), sF(b+j+1)) + sG b}` on
arc `b`, normalised over `ZMod P` to the density `pj j`. The certificate bounds the entropy and the expected
scores of `pj j` for every `P ≥ 2^40`.
-/

open Finset Real SS.Fast.Filter

namespace SS.Fast.Score

noncomputable def sF (b : ℕ) : ℝ := (kF.getD (b % 512) 0 : ℝ) / 4096
noncomputable def sG (b : ℕ) : ℝ := (kG.getD (b % 512) 0 : ℝ) / 4096
noncomputable def mFr (j b : ℕ) : ℝ := min (sF (b + j)) (sF (b + (j + 1)))
noncomputable def tauR (j b : ℕ) : ℝ := mFr j b + sG b
noncomputable def wt (j b : ℕ) : ℝ := (2 : ℝ) ^ tauR j b

theorem wt_pos (j b : ℕ) : 0 < wt j b := rpow_pos_of_pos (by norm_num) _

theorem kF_len : kF.length = 512 := lens_ok.1
theorem kG_len : kG.length = 512 := lens_ok.2.1
theorem loF_len : loF.length = 512 := lens_ok.2.2.1
theorem loG_len : loG.length = 512 := lens_ok.2.2.2.1

theorem nsum_eq (j : ℕ) (g : ℤ × ℤ × ℕ × ℕ × ℤ × ℕ → ℕ) :
    nsum (row j) g = ∑ b ∈ range 512, g (entry j b) :=
  nsum_row kF_len loF_len kG_len loG_len j g

theorem two_rpow_min (x y : ℝ) : (2 : ℝ) ^ min x y = min ((2 : ℝ) ^ x) (2 ^ y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (rpow_le_rpow_of_exponent_le (by norm_num) h)]
  · rw [min_eq_right h, min_eq_right (rpow_le_rpow_of_exponent_le (by norm_num) h)]

theorem powF (i : ℕ) (hi : i < 512) :
    (loF.getD i 0 : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ ((kF.getD i 0 : ℤ) / 4096 : ℝ) ∧
      (2 : ℝ) ^ ((kF.getD i 0 : ℤ) / 4096 : ℝ) ≤ ((loF.getD i 0 + 1 : ℕ) : ℝ) / 2 ^ 40 := by
  have h := powAt_ok i hi
  simp only [powAt, Bool.and_eq_true] at h
  exact powOk_spec _ _ h.1.1.1

theorem powG (i : ℕ) (hi : i < 512) :
    (loG.getD i 0 : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ ((kG.getD i 0 : ℤ) / 4096 : ℝ) ∧
      (2 : ℝ) ^ ((kG.getD i 0 : ℤ) / 4096 : ℝ) ≤ ((loG.getD i 0 + 1 : ℕ) : ℝ) / 2 ^ 40 := by
  have h := powAt_ok i hi
  simp only [powAt, Bool.and_eq_true] at h
  exact powOk_spec _ _ h.1.1.2

theorem sF_entry1 (j b : ℕ) : sF (b + j) = ((entry j b).1 : ℝ) / 4096 := rfl
theorem sF_entry2 (j b : ℕ) : sF (b + (j + 1)) = ((entry j b).2.1 : ℝ) / 4096 := rfl
theorem sG_entry (j b : ℕ) (hb : b < 512) : sG b = ((entry j b).2.2.2.2.1 : ℝ) / 4096 := by
  rw [sG, Nat.mod_eq_of_lt hb]; rfl

theorem mFr_eq (j b : ℕ) : mFr j b = (mF (entry j b) : ℝ) / 4096 := by
  rw [mFr, sF_entry1, sF_entry2, mF]; push_cast; rw [min_div_div_right (by norm_num)]

theorem tauR_eq (j b : ℕ) (hb : b < 512) : tauR j b = (tau (entry j b) : ℝ) / 4096 := by
  rw [tauR, mFr_eq, sG_entry j b hb, tau]; push_cast; ring

/-- The weight on arc `b` lies between `wlo/2^80` and `whi/2^80`. -/
theorem wt_bounds (j b : ℕ) (hb : b < 512) :
    (wlo (entry j b) : ℝ) / 2 ^ 80 ≤ wt j b ∧ wt j b ≤ (whi (entry j b) : ℝ) / 2 ^ 80 := by
  have i1 : (b + j) % 512 < 512 := Nat.mod_lt _ (by norm_num)
  have i2 : (b + (j + 1)) % 512 < 512 := Nat.mod_lt _ (by norm_num)
  obtain ⟨a1, a2⟩ := powF _ i1
  obtain ⟨c1, c2⟩ := powF _ i2
  obtain ⟨g1, g2⟩ := powG _ hb
  have e : wt j b = min ((2 : ℝ) ^ ((kF.getD ((b + j) % 512) 0 : ℤ) / 4096 : ℝ))
      ((2 : ℝ) ^ ((kF.getD ((b + (j + 1)) % 512) 0 : ℤ) / 4096 : ℝ)) *
      (2 : ℝ) ^ ((kG.getD b 0 : ℤ) / 4096 : ℝ) := by
    rw [wt, tauR, rpow_add (by norm_num), mFr, two_rpow_min, sG, Nat.mod_eq_of_lt hb]; rfl
  have p1 : (0 : ℝ) ≤ (loF.getD ((b + j) % 512) 0 : ℝ) / 2 ^ 40 := by positivity
  have p2 : (0 : ℝ) ≤ (loF.getD ((b + (j + 1)) % 512) 0 : ℝ) / 2 ^ 40 := by positivity
  have p3 : (0 : ℝ) ≤ (loG.getD b 0 : ℝ) / 2 ^ 40 := by positivity
  rw [e]
  simp only [wlo, whi, entry]
  push_cast
  constructor
  · rw [show (min (loF.getD ((b + j) % 512) 0 : ℝ) (loF.getD ((b + (j + 1)) % 512) 0) *
        (loG.getD b 0 : ℝ)) / 2 ^ 80 = min ((loF.getD ((b + j) % 512) 0 : ℝ) / 2 ^ 40)
        ((loF.getD ((b + (j + 1)) % 512) 0 : ℝ) / 2 ^ 40) * ((loG.getD b 0 : ℝ) / 2 ^ 40) by
      rw [min_div_div_right (by positivity)]; ring]
    exact mul_le_mul (min_le_min a1 c1) g1 p3 (le_min (rpow_pos_of_pos (by norm_num) _).le
      (rpow_pos_of_pos (by norm_num) _).le)
  · push_cast at a2 c2 g2
    rw [show (min ((loF.getD ((b + j) % 512) 0 : ℝ) + 1) ((loF.getD ((b + (j + 1)) % 512) 0 : ℝ) + 1) *
        ((loG.getD b 0 : ℝ) + 1)) / 2 ^ 80 = min (((loF.getD ((b + j) % 512) 0 : ℝ) + 1) / 2 ^ 40)
        (((loF.getD ((b + (j + 1)) % 512) 0 : ℝ) + 1) / 2 ^ 40) * (((loG.getD b 0 : ℝ) + 1) / 2 ^ 40) by
      rw [min_div_div_right (by positivity)]; ring]
    exact mul_le_mul (min_le_min a2 c2) g2 (rpow_pos_of_pos (by norm_num) _).le
      (le_min (by positivity) (by positivity))

/-! Sandwich bounds for weighted averages over `ZMod P`. -/

variable {P : ℕ} [NeZero P]

theorem cavg_wg_le (hP : 2 ^ 40 ≤ P) (j : ℕ) (g : ℤ × ℤ × ℕ × ℕ × ℤ × ℕ → ℕ) :
    cavg (fun w : ZMod P => wt j (arc 512 w) * (g (entry j (arc 512 w)) : ℝ)) ≤
      (1 + ρ) / 512 * ((nsum (row j) fun e => whi e * g e : ℕ) : ℝ) / 2 ^ 80 := by
  have h := cavg_arc_le hP (fun b => wt j b * (g (entry j b) : ℝ))
    (fun b => mul_nonneg (wt_pos j b).le (Nat.cast_nonneg _))
  refine h.trans ?_
  rw [nsum_eq, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold ρ; positivity)
  push_cast
  rw [sum_div]
  refine sum_le_sum fun b hb => ?_
  have := (wt_bounds j b (mem_range.mp hb)).2
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)) (by ring)

theorem le_cavg_wg (hP : 2 ^ 40 ≤ P) (j : ℕ) (g : ℤ × ℤ × ℕ × ℕ × ℤ × ℕ → ℕ) :
    (1 - ρ) / 512 * ((nsum (row j) fun e => wlo e * g e : ℕ) : ℝ) / 2 ^ 80 ≤
      cavg (fun w : ZMod P => wt j (arc 512 w) * (g (entry j (arc 512 w)) : ℝ)) := by
  have h := le_cavg_arc hP (fun b => wt j b * (g (entry j b) : ℝ))
    (fun b => mul_nonneg (wt_pos j b).le (Nat.cast_nonneg _))
  refine le_trans ?_ h
  rw [nsum_eq, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold ρ; norm_num)
  push_cast
  rw [sum_div]
  refine sum_le_sum fun b hb => ?_
  have := (wt_bounds j b (mem_range.mp hb)).1
  exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _))

/-- The normaliser of arc `j`. -/
noncomputable def Z (j : ℕ) : ℝ := cavg fun w : ZMod P => wt j (arc 512 w)

/-- The change-of-law density of arc `j`. -/
noncomputable def pj (j : ℕ) (w : ZMod P) : ℝ := wt j (arc 512 w) / Z (P := P) j

theorem Z_pos (j : ℕ) : 0 < Z (P := P) j := cavg_pos _ fun w => wt_pos j _

theorem pj_pos (j : ℕ) (w : ZMod P) : 0 < pj j w := div_pos (wt_pos j _) (Z_pos j)

theorem cavg_pj (j : ℕ) : cavg (pj (P := P) j) = 1 := by
  unfold pj; rw [cavg_div_right]; exact div_self (Z_pos j).ne'

theorem Z_le (hP : 2 ^ 40 ≤ P) (j : ℕ) :
    Z (P := P) j ≤ (1 + ρ) / 512 * (nsum (row j) whi : ℝ) / 2 ^ 80 := by
  have h := cavg_wg_le hP j fun _ => 1
  simp only [Nat.cast_one, mul_one] at h
  exact h

theorem le_Z (hP : 2 ^ 40 ≤ P) (j : ℕ) :
    (1 - ρ) / 512 * (nsum (row j) wlo : ℝ) / 2 ^ 80 ≤ Z (P := P) j := by
  have h := le_cavg_wg hP j fun _ => 1
  simp only [Nat.cast_one, mul_one] at h
  exact h

theorem ratio_up {Xp Xm Z A B ZL ZH : ℝ} (hXp : 0 ≤ Xp) (hZL : 0 < ZL) (h1 : ZL ≤ Z) (h2 : Z ≤ ZH)
    (hA : Xp ≤ A) (hB : B ≤ Xm) (hB0 : 0 ≤ B) : (Xp - Xm) / Z ≤ A / ZL - B / ZH := by
  have hZ : 0 < Z := hZL.trans_le h1
  rw [sub_div]
  have e1 : Xp / Z ≤ A / ZL := div_le_div₀ (hXp.trans hA) hA hZL h1
  have e2 : B / ZH ≤ Xm / Z := div_le_div₀ (hB0.trans hB) hB hZ h2
  linarith

theorem ratio_lo {Xp Xm Z A B ZL ZH : ℝ} (hXm : 0 ≤ Xm) (hZL : 0 < ZL) (h1 : ZL ≤ Z) (h2 : Z ≤ ZH)
    (hA : A ≤ Xp) (hA0 : 0 ≤ A) (hB : Xm ≤ B) : A / ZH - B / ZL ≤ (Xp - Xm) / Z := by
  have hZ : 0 < Z := hZL.trans_le h1
  rw [sub_div]
  have e1 : A / ZH ≤ Xp / Z := div_le_div₀ (hA0.trans hA) hA hZ h2
  have e2 : Xm / Z ≤ B / ZL := div_le_div₀ (hXm.trans hB) hB hZL h1
  linarith

theorem toNat_split (z : ℤ) : (z : ℝ) = (z.toNat : ℝ) - ((-z).toNat : ℝ) := by
  have := Int.toNat_sub_toNat_neg z
  exact_mod_cast this.symm

noncomputable def cpR : ℝ := (1 + ρ) / (1 - ρ)

theorem cavg_pz_split (j : ℕ) (z : ℤ × ℤ × ℕ × ℕ × ℤ × ℕ → ℤ) :
    cavg (fun w : ZMod P => pj j w * ((z (entry j (arc 512 w)) : ℝ) / 4096)) =
      (cavg (fun w : ZMod P => wt j (arc 512 w) * ((z (entry j (arc 512 w))).toNat : ℝ)) -
        cavg (fun w : ZMod P => wt j (arc 512 w) * ((-z (entry j (arc 512 w))).toNat : ℝ))) /
        (4096 * Z (P := P) j) := by
  rw [← cavg_sub]
  have e : ∀ w : ZMod P, pj j w * ((z (entry j (arc 512 w)) : ℝ) / 4096) =
      (wt j (arc 512 w) * ((z (entry j (arc 512 w))).toNat : ℝ) -
        wt j (arc 512 w) * ((-z (entry j (arc 512 w))).toNat : ℝ)) / (4096 * Z (P := P) j) := by
    intro w; rw [pj, toNat_split]; field_simp
  simp_rw [e]
  rw [cavg_div_right]

theorem cavg_pz_le (hP : 2 ^ 40 ≤ P) (j : ℕ) (z : ℤ × ℤ × ℕ × ℕ × ℤ × ℕ → ℤ)
    (hSL : 0 < nsum (row j) wlo) :
    cavg (fun w : ZMod P => pj j w * ((z (entry j (arc 512 w)) : ℝ) / 4096)) ≤
      ((nsum (row j) fun e => whi e * (z e).toNat : ℕ) : ℝ) / 4096 * cpR / (nsum (row j) wlo : ℝ) -
      ((nsum (row j) fun e => wlo e * (-z e).toNat : ℕ) : ℝ) / 4096 / cpR / (nsum (row j) whi : ℝ) := by
  rw [cavg_pz_split]
  have hρ : ρ < 1 := by unfold ρ; norm_num
  have hρ0 : 0 < ρ := by unfold ρ; norm_num
  have hSL' : (0 : ℝ) < nsum (row j) wlo := by exact_mod_cast hSL
  have hZL : 0 < 4096 * ((1 - ρ) / 512 * (nsum (row j) wlo : ℝ) / 2 ^ 80) := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have h := ratio_up (Xp := cavg (fun w : ZMod P => wt j (arc 512 w) * ((z (entry j (arc 512 w))).toNat : ℝ)))
    (Xm := cavg (fun w : ZMod P => wt j (arc 512 w) * ((-z (entry j (arc 512 w))).toNat : ℝ)))
    (cavg_nonneg _ fun w => mul_nonneg (wt_pos j _).le (Nat.cast_nonneg _)) hZL
    (mul_le_mul_of_nonneg_left (le_Z hP j) (by norm_num))
    (mul_le_mul_of_nonneg_left (Z_le hP j) (by norm_num))
    (cavg_wg_le hP j fun e => (z e).toNat) (le_cavg_wg hP j fun e => (-z e).toNat)
    (by have : 0 < 1 - ρ := by linarith
        positivity)
  refine h.trans (le_of_eq ?_)
  have hSH : (0 : ℝ) < nsum (row j) whi := by
    have := (le_Z hP j).trans (Z_le hP j)
    have h0 : 0 < (1 - ρ) / 512 * (nsum (row j) wlo : ℝ) / 2 ^ 80 := by
      have : 0 < 1 - ρ := by linarith
      positivity
    by_contra hc; push_neg at hc
    have : (1 + ρ) / 512 * (nsum (row j) whi : ℝ) / 2 ^ 80 ≤ 0 := by
      have : 0 ≤ (1 + ρ) / 512 := by positivity
      have := mul_nonpos_of_nonneg_of_nonpos this hc
      linarith [div_nonpos_of_nonpos_of_nonneg this (by positivity : (0 : ℝ) ≤ 2 ^ 80)]
    linarith
  have h1 : 1 - ρ ≠ 0 := by linarith
  unfold cpR
  field_simp

theorem le_cavg_pz (hP : 2 ^ 40 ≤ P) (j : ℕ) (z : ℤ × ℤ × ℕ × ℕ × ℤ × ℕ → ℤ)
    (hSL : 0 < nsum (row j) wlo) :
    ((nsum (row j) fun e => wlo e * (z e).toNat : ℕ) : ℝ) / 4096 / cpR / (nsum (row j) whi : ℝ) -
      ((nsum (row j) fun e => whi e * (-z e).toNat : ℕ) : ℝ) / 4096 * cpR / (nsum (row j) wlo : ℝ) ≤
    cavg (fun w : ZMod P => pj j w * ((z (entry j (arc 512 w)) : ℝ) / 4096)) := by
  rw [cavg_pz_split]
  have hρ : ρ < 1 := by unfold ρ; norm_num
  have hρ0 : 0 < ρ := by unfold ρ; norm_num
  have hSL' : (0 : ℝ) < nsum (row j) wlo := by exact_mod_cast hSL
  have hZL : 0 < 4096 * ((1 - ρ) / 512 * (nsum (row j) wlo : ℝ) / 2 ^ 80) := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have h := ratio_lo (Xp := cavg (fun w : ZMod P => wt j (arc 512 w) * ((z (entry j (arc 512 w))).toNat : ℝ)))
    (Xm := cavg (fun w : ZMod P => wt j (arc 512 w) * ((-z (entry j (arc 512 w))).toNat : ℝ)))
    (cavg_nonneg _ fun w => mul_nonneg (wt_pos j _).le (Nat.cast_nonneg _)) hZL
    (mul_le_mul_of_nonneg_left (le_Z hP j) (by norm_num))
    (mul_le_mul_of_nonneg_left (Z_le hP j) (by norm_num))
    (le_cavg_wg hP j fun e => (z e).toNat)
    (by have : 0 < 1 - ρ := by linarith
        positivity)
    (cavg_wg_le hP j fun e => (-z e).toNat)
  refine le_trans (le_of_eq ?_) h
  have hSH : (0 : ℝ) < nsum (row j) whi := by
    have := (le_Z hP j).trans (Z_le hP j)
    have h0 : 0 < (1 - ρ) / 512 * (nsum (row j) wlo : ℝ) / 2 ^ 80 := by
      have : 0 < 1 - ρ := by linarith
      positivity
    by_contra hc; push_neg at hc
    have : (1 + ρ) / 512 * (nsum (row j) whi : ℝ) / 2 ^ 80 ≤ 0 := by
      have : 0 ≤ (1 + ρ) / 512 := by positivity
      have := mul_nonpos_of_nonneg_of_nonpos this hc
      linarith [div_nonpos_of_nonpos_of_nonneg this (by positivity : (0 : ℝ) ≤ 2 ^ 80)]
    linarith
  have h1 : 1 - ρ ≠ 0 := by linarith
  unfold cpR
  field_simp

/-! The certificate rows, over the reals. -/

noncomputable def Dt (j : ℕ) : ℝ := (Dtn.getD j 0 : ℝ) / 2 ^ 20
noncomputable def At (j : ℕ) : ℝ := (Atn.getD j 0 : ℝ) / 2 ^ 20
noncomputable def Et (j : ℕ) : ℝ := (Etn.getD j 0 : ℝ) / 2 ^ 20

theorem ρn_cast : ((ρn : ℚ) : ℝ) = ρ := by unfold ρn ρ; push_cast; rfl
theorem cp_cast : ((cp : ℚ) : ℝ) = cpR := by unfold cp cpR; push_cast; rw [ρn_cast]

theorem row_facts (j : ℕ) (hj : j < 512) :
    0 < nsum (row j) wlo ∧
    (hiL.getD j 0 : ℝ) / 2 ^ 40 ≤ (1 - ρ) * (nsum (row j) wlo : ℝ) / 2 ^ 80 / 512 ∧
    ((nsum (row j) fun e => whi e * (tau e).toNat : ℕ) : ℝ) / 4096 * cpR / (nsum (row j) wlo : ℝ) -
      ((nsum (row j) fun e => wlo e * (-tau e).toNat : ℕ) : ℝ) / 4096 / cpR / (nsum (row j) whi : ℝ) -
      (lj.getD j 0 : ℝ) / 4096 ≤ Dt j ∧
    At j ≤ ((nsum (row j) fun e => wlo e * (mF e).toNat : ℕ) : ℝ) / 4096 / cpR / (nsum (row j) whi : ℝ) -
      ((nsum (row j) fun e => whi e * (-mF e).toNat : ℕ) : ℝ) / 4096 * cpR / (nsum (row j) wlo : ℝ) ∧
    Et j ≤ ((nsum (row j) fun e => wlo e * e.2.2.2.2.1.toNat : ℕ) : ℝ) / 4096 / cpR /
        (nsum (row j) whi : ℝ) -
      ((nsum (row j) fun e => whi e * (-e.2.2.2.2.1).toNat : ℕ) : ℝ) / 4096 * cpR /
        (nsum (row j) wlo : ℝ) ∧
    0 ≤ Dt j ∧ At j ≤ Dt j ∧ Et j ≤ Dt j ∧ powHi (lj.getD j 0) (hiL.getD j 0) = true ∧
    10 * ((11 : ℝ) / 10000 - (At j + Et j - Dt j)) ≤ (R1.getD j 0 : ℝ) / 4096 ∧
    10 * ((11 : ℝ) / 4988 * (2 * Dt j - At j - Et j) - (At j + Et j - Dt j)) ≤ (R2.getD j 0 : ℝ) / 4096 := by
  have h := rowAt_ok j hj
  simp only [rowAt, rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have c2 := (Rat.cast_le (K := ℝ)).2 h2
  have c3 := (Rat.cast_le (K := ℝ)).2 h3
  have c4 := (Rat.cast_le (K := ℝ)).2 h4
  have c5 := (Rat.cast_le (K := ℝ)).2 h5
  have c10 := (Rat.cast_le (K := ℝ)).2 h10
  have c11 := (Rat.cast_le (K := ℝ)).2 h11
  simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_add, cp_cast, ρn_cast, Sc, T, Kb, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Rat.cast_one] at c2 c3 c4 c5 c10 c11
  unfold Dt At Et
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h9, ?_, ?_⟩
  · convert c2 using 2
  · convert c3 using 2
  · exact c4
  · exact c5
  · have : (0 : ℝ) ≤ Dtn.getD j 0 := by exact_mod_cast h6
    positivity
  · have : (Atn.getD j 0 : ℝ) ≤ Dtn.getD j 0 := by exact_mod_cast h7
    linarith [div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2 ^ 20)]
  · have : (Etn.getD j 0 : ℝ) ≤ Dtn.getD j 0 := by exact_mod_cast h8
    linarith [div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2 ^ 20)]
  · convert c10 using 2; ring
  · convert c11 using 2; ring

/-! (D), (A), (E): entropy and expected scores of the density of arc `j`. -/

theorem logb_Z (hP : 2 ^ 40 ≤ P) (j : ℕ) (hj : j < 512) : (lj.getD j 0 : ℝ) / 4096 ≤ logb 2 (Z (P := P) j) := by
  obtain ⟨_, h2, -, -, -, -, -, -, h9, -⟩ := row_facts j hj
  have e1 := powHi_spec _ _ h9
  have e2 := le_Z (P := P) hP j
  have : (2 : ℝ) ^ ((lj.getD j 0 : ℤ) / 4096 : ℝ) ≤ Z (P := P) j := by
    refine e1.trans (h2.trans (le_of_eq_of_le ?_ e2)); ring
  rw [le_logb_iff_rpow_le (by norm_num) (Z_pos j)]
  exact this

theorem logb_pj (j : ℕ) (w : ZMod P) : logb 2 (pj j w) = tauR j (arc 512 w) - logb 2 (Z (P := P) j) := by
  rw [pj, logb_div (wt_pos j _).ne' (Z_pos j).ne', wt, logb_rpow (by norm_num) (by norm_num)]

theorem tauR_arc (j : ℕ) (w : ZMod P) : tauR j (arc 512 w) = (tau (entry j (arc 512 w)) : ℝ) / 4096 :=
  tauR_eq j _ (arc_lt 512 (by norm_num) w)

/-- (D) The entropy of the density of arc `j` is at most `Dt j`. -/
theorem D_bound (hP : 2 ^ 40 ≤ P) (j : ℕ) (hj : j < 512) :
    cavg (fun w : ZMod P => pj j w * logb 2 (pj j w)) ≤ Dt j := by
  obtain ⟨h1, -, h3, -⟩ := row_facts j hj
  have e : ∀ w : ZMod P, pj j w * logb 2 (pj j w) =
      pj j w * ((tau (entry j (arc 512 w)) : ℝ) / 4096) - logb 2 (Z (P := P) j) * pj j w := by
    intro w; rw [logb_pj, tauR_arc]; ring
  simp_rw [e]
  rw [cavg_sub, cavg_mul_left, cavg_pj, mul_one]
  have := cavg_pz_le (P := P) hP j tau h1
  have := logb_Z (P := P) hP j hj
  linarith

/-- (A) For `x` on arc `j`, the expected `F`-score under the density of arc `j` is at least `At j`. -/
theorem A_bound (hP : 2 ^ 40 ≤ P) (j : ℕ) (hj : j < 512) (x : ZMod P) (hx : arc 512 x = j) :
    At j ≤ cavg (fun w : ZMod P => pj j w * sF (arc 512 (x + w))) := by
  obtain ⟨h1, -, -, h4, -⟩ := row_facts j hj
  refine h4.trans ((le_cavg_pz (P := P) hP j mF h1).trans (cavg_le _ _ fun w => ?_))
  refine mul_le_mul_of_nonneg_left ?_ (pj_pos j w).le
  rw [← mFr_eq, mFr]
  rcases arc_add 512 (by norm_num) x w with h | h <;> rw [h, hx]
  · refine (min_le_left _ _).trans (le_of_eq ?_)
    unfold sF; rw [Nat.mod_mod, add_comm]
  · refine (min_le_right _ _).trans (le_of_eq ?_)
    unfold sF; rw [Nat.mod_mod]; congr 3; omega

/-- (E) The expected `G`-score under the density of arc `j` is at least `Et j`. -/
theorem E_bound (hP : 2 ^ 40 ≤ P) (j : ℕ) (hj : j < 512) :
    Et j ≤ cavg (fun w : ZMod P => pj j w * sG (arc 512 w)) := by
  obtain ⟨h1, -, -, -, h5, -⟩ := row_facts j hj
  refine h5.trans ((le_cavg_pz (P := P) hP j (fun e => e.2.2.2.2.1) h1).trans (le_of_eq ?_))
  congr 1; funext w
  rw [sG_entry j _ (arc_lt 512 (by norm_num) w)]

/-- (O) -/
theorem O_bound (j : ℕ) (hj : j < 512) : 0 ≤ Dt j ∧ At j ≤ Dt j ∧ Et j ≤ Dt j := by
  obtain ⟨-, -, -, -, -, h6, h7, h8, -⟩ := row_facts j hj
  exact ⟨h6, h7, h8⟩

/-! (N) normalisation, (B) boundedness, (Mo) the two moments. -/

theorem sum_map_succ (l : List ℕ) :
    (l.map (· + 1)).sum = ∑ b ∈ range l.length, (l.getD b 0 + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, sum_range_succ', ih]
    simp [add_comm]

theorem N_F (hP : 2 ^ 40 ≤ P) : cavg (fun y : ZMod P => (2 : ℝ) ^ sF (arc 512 y)) ≤ 1 := by
  refine (cavg_arc_le hP (fun b => (2 : ℝ) ^ sF b) fun b => (rpow_pos_of_pos (by norm_num) _).le).trans ?_
  have hs : ∑ b ∈ range 512, (2 : ℝ) ^ sF b ≤ ∑ b ∈ range 512, ((loF.getD b 0 + 1 : ℕ) : ℝ) / 2 ^ 40 :=
    sum_le_sum fun b hb => by
      have := (powF b (mem_range.mp hb)).2
      rw [sF, Nat.mod_eq_of_lt (mem_range.mp hb)]; exact this
  have hN : ((2 : ℝ) ^ 31 + 1) * ∑ b ∈ range 512, ((loF.getD b 0 + 1 : ℕ) : ℝ) ≤ 512 * 2 ^ 40 * 2 ^ 31 := by
    have := sumF_ok
    rw [sum_map_succ, loF_len, Kb] at this
    exact_mod_cast this
  rw [← sum_div] at hs
  unfold ρ
  have h0 : (0 : ℝ) ≤ (1 + 1 / 2 ^ 31) / 512 := by positivity
  calc (1 + 1 / 2 ^ 31) / 512 * ∑ b ∈ range 512, (2 : ℝ) ^ sF b
      ≤ (1 + 1 / 2 ^ 31) / 512 * ((∑ b ∈ range 512, ((loF.getD b 0 + 1 : ℕ) : ℝ)) / 2 ^ 40) :=
        mul_le_mul_of_nonneg_left hs h0
    _ ≤ 1 := by
        rw [div_mul_div_comm, div_le_one (by positivity)]
        nlinarith

theorem N_G (hP : 2 ^ 40 ≤ P) : cavg (fun y : ZMod P => (2 : ℝ) ^ sG (arc 512 y)) ≤ 1 := by
  refine (cavg_arc_le hP (fun b => (2 : ℝ) ^ sG b) fun b => (rpow_pos_of_pos (by norm_num) _).le).trans ?_
  have hs : ∑ b ∈ range 512, (2 : ℝ) ^ sG b ≤ ∑ b ∈ range 512, ((loG.getD b 0 + 1 : ℕ) : ℝ) / 2 ^ 40 :=
    sum_le_sum fun b hb => by
      have := (powG b (mem_range.mp hb)).2
      rw [sG, Nat.mod_eq_of_lt (mem_range.mp hb)]; exact this
  have hN : ((2 : ℝ) ^ 31 + 1) * ∑ b ∈ range 512, ((loG.getD b 0 + 1 : ℕ) : ℝ) ≤ 512 * 2 ^ 40 * 2 ^ 31 := by
    have := sumG_ok
    rw [sum_map_succ, loG_len, Kb] at this
    exact_mod_cast this
  rw [← sum_div] at hs
  unfold ρ
  have h0 : (0 : ℝ) ≤ (1 + 1 / 2 ^ 31) / 512 := by positivity
  calc (1 + 1 / 2 ^ 31) / 512 * ∑ b ∈ range 512, (2 : ℝ) ^ sG b
      ≤ (1 + 1 / 2 ^ 31) / 512 * ((∑ b ∈ range 512, ((loG.getD b 0 + 1 : ℕ) : ℝ)) / 2 ^ 40) :=
        mul_le_mul_of_nonneg_left hs h0
    _ ≤ 1 := by
        rw [div_mul_div_comm, div_le_one (by positivity)]
        nlinarith

def kBd (l : List ℤ) : Bool := l.all fun k => decide (-32768 ≤ k ∧ k ≤ 32768)
theorem kF_bd : kBd kF = true := by decide +kernel
theorem kG_bd : kBd kG = true := by decide +kernel

theorem getD_bd (l : List ℤ) (h : kBd l = true) (i : ℕ) :
    -32768 ≤ l.getD i 0 ∧ l.getD i 0 ≤ 32768 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : l[i]? with _ | k
  · simp
  · have hm := List.mem_of_getElem? hi
    simp only [kBd, List.all_eq_true, decide_eq_true_eq] at h
    simpa using h k hm

/-- (B) The scores lie in `[-8, 8]`. -/
theorem sF_bd (b : ℕ) : |sF b| ≤ 8 := by
  obtain ⟨h1, h2⟩ := getD_bd kF kF_bd (b % 512)
  have h1' : (-32768 : ℝ) ≤ kF.getD (b % 512) 0 := by exact_mod_cast h1
  have h2' : (kF.getD (b % 512) 0 : ℝ) ≤ 32768 := by exact_mod_cast h2
  rw [sF, abs_le]; constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)]] <;>
    linarith

theorem sG_bd (b : ℕ) : |sG b| ≤ 8 := by
  obtain ⟨h1, h2⟩ := getD_bd kG kG_bd (b % 512)
  have h1' : (-32768 : ℝ) ≤ kG.getD (b % 512) 0 := by exact_mod_cast h1
  have h2' : (kG.getD (b % 512) 0 : ℝ) ≤ 32768 := by exact_mod_cast h2
  rw [sG, abs_le]; constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)]] <;>
    linarith

theorem tauR_bd (j b : ℕ) : |tauR j b| ≤ 16 := by
  have a := sF_bd (b + j); have c := sF_bd (b + (j + 1)); have g := sG_bd b
  rw [abs_le] at a c g ⊢
  unfold tauR mFr
  constructor
  · have := le_min (a.1) (c.1); linarith
  · have := min_le_left (sF (b + j)) (sF (b + (j + 1))); linarith

theorem logb_Z_bd (j : ℕ) : |logb 2 (Z (P := P) j)| ≤ 16 := by
  have hlo : (2 : ℝ) ^ (-16 : ℝ) ≤ Z (P := P) j := by
    have := cavg_le (fun _ : ZMod P => (2 : ℝ) ^ (-16 : ℝ)) (fun w => wt j (arc 512 w)) fun w =>
      rpow_le_rpow_of_exponent_le (by norm_num) (abs_le.1 (tauR_bd j _)).1
    rwa [cavg_const] at this
  have hhi : Z (P := P) j ≤ (2 : ℝ) ^ (16 : ℝ) := by
    have := cavg_le (fun w => wt j (arc 512 w)) (fun _ : ZMod P => (2 : ℝ) ^ (16 : ℝ)) fun w =>
      rpow_le_rpow_of_exponent_le (by norm_num) (abs_le.1 (tauR_bd j _)).2
    rwa [cavg_const] at this
  rw [abs_le]; constructor
  · rw [le_logb_iff_rpow_le (by norm_num) (Z_pos j)]; exact hlo
  · rw [logb_le_iff_le_rpow (by norm_num) (Z_pos j)]; exact hhi

theorem logb_pj_bd (j : ℕ) (w : ZMod P) : |logb 2 (pj j w)| ≤ 32 := by
  rw [logb_pj]
  have a := tauR_bd j (arc 512 w); have b := logb_Z_bd (P := P) j
  rw [abs_le] at a b ⊢; constructor <;> linarith

theorem zip_eq : (List.range 512).zip (h1.zip h2) =
    (List.range 512).map fun j => (j, h1.getD j 0, h2.getD j 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l1, l2⟩ := lens_ok
  apply List.ext_getElem
  · simp [l1, l2]
  · intro b hb1 hb2
    have hb : b < 512 := by simpa using hb2
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    rw [getD_eq _ _ _ (by rw [l1]; exact hb), getD_eq _ _ _ (by rw [l2]; exact hb)]

theorem moment_facts :
    (∑ j ∈ range 512, 4 * ((CU (yL 512 j) : ℚ) : ℝ) ^ 2 * (h1.getD j 0 : ℝ)) * (1 + ρ) ≤ 512 * lm ∧
    (∑ j ∈ range 512, 4 * ((CU (yL 512 j) : ℚ) : ℝ) ^ 2 * (h2.getD j 0 : ℝ)) * (1 + ρ) ≤ 512 * lm ∧
    lm ^ 4096 ≤ 2 ^ ((2000 : ℤ) + 40 * 4096).toNat := by
  have h := moment_ok
  simp only [momentOk, Bool.and_eq_true, decide_eq_true_eq, zip_eq, List.map_map] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  rw [map_range_sum] at a b
  have a' := (Rat.cast_le (K := ℝ)).2 a
  have b' := (Rat.cast_le (K := ℝ)).2 b
  push_cast [ρn_cast] at a' b'
  refine ⟨?_, ?_, ?_⟩
  · convert a' using 3; simp
  · convert b' using 3; simp
  · simpa [T, Kb] using c

theorem moment_gen (hP : 2 ^ 40 ≤ P) (hh : List ℕ) (R : List ℤ) (e : ℕ → ℝ)
    (hpow : ∀ j < 512, powHi (R.getD j 0) (hh.getD j 0) = true)
    (he : ∀ j < 512, e j ≤ (R.getD j 0 : ℝ) / 4096)
    (hs : (∑ j ∈ range 512, 4 * ((CU (yL 512 j) : ℚ) : ℝ) ^ 2 * (hh.getD j 0 : ℝ)) * (1 + ρ) ≤ 512 * lm) :
    cavg (fun x : ZMod P => (2 * cos (π * x.val / P)) ^ 2 * (2 : ℝ) ^ e (arc 512 x)) ≤
      (2 : ℝ) ^ ((2000 : ℝ) / 4096) := by
  set V : ℕ → ℝ := fun j => 4 * ((CU (yL 512 j) : ℚ) : ℝ) ^ 2 * ((hh.getD j 0 : ℝ) / 2 ^ 40) with hV
  have hV0 : ∀ j, 0 ≤ V j := fun j => by positivity
  have hpt : ∀ x : ZMod P, (2 * cos (π * x.val / P)) ^ 2 * (2 : ℝ) ^ e (arc 512 x) ≤ V (arc 512 x) := by
    intro x
    have hj := arc_lt (P := P) 512 (by norm_num) x
    have c1 := cos_sq_arc (P := P) 512 (by norm_num) x
    have c2 : (2 : ℝ) ^ e (arc 512 x) ≤ (hh.getD (arc 512 x) 0 : ℝ) / 2 ^ 40 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (he _ hj)).trans (powHi_spec _ _ (hpow _ hj))
    exact mul_le_mul c1 c2 (rpow_pos_of_pos (by norm_num) _).le (by positivity)
  refine (cavg_le _ _ hpt).trans ((cavg_arc_le hP V hV0).trans ?_)
  have hlm : (lm : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ (((2000 : ℤ) : ℝ) / 4096) := lo_le 2000 lm moment_facts.2.2 (by norm_num)
  push_cast at hlm
  refine le_trans ?_ hlm
  have e : ∑ j ∈ range 512, V j =
      (∑ j ∈ range 512, 4 * ((CU (yL 512 j) : ℚ) : ℝ) ^ 2 * (hh.getD j 0 : ℝ)) / 2 ^ 40 := by
    rw [sum_div]; refine sum_congr rfl fun j _ => ?_; rw [hV]; ring
  rw [e, show ∀ S : ℝ, (1 + ρ) / 512 * (S / 2 ^ 40) = S * (1 + ρ) / 512 / 2 ^ 40 from fun S => by ring]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- (Mo1) the first moment: `avg_x |1 + e(x/P)|² 2^{c(Δ - u)} ≤ 2^{m*}`, `c = 10`, `m* = 2000/4096`. -/
theorem moment1 (hP : 2 ^ 40 ≤ P) :
    cavg (fun x : ZMod P => (2 * cos (π * x.val / P)) ^ 2 *
      (2 : ℝ) ^ (10 * ((11 : ℝ) / 10000 - (At (arc 512 x) + Et (arc 512 x) - Dt (arc 512 x))))) ≤
      (2 : ℝ) ^ ((2000 : ℝ) / 4096) :=
  moment_gen hP h1 R1 (fun j => 10 * ((11 : ℝ) / 10000 - (At j + Et j - Dt j)))
    (fun j hj => by have h := powAt_ok j hj; simp only [powAt, Bool.and_eq_true] at h; exact h.1.2)
    (fun j hj => (row_facts j hj).2.2.2.2.2.2.2.2.2.1) moment_facts.1

/-- (Mo2) the second moment: `avg_x |1 + e(x/P)|² 2^{c(a v - u)} ≤ 2^{m*}`, `a = Δ/Γ = 11/4988`. -/
theorem moment2 (hP : 2 ^ 40 ≤ P) :
    cavg (fun x : ZMod P => (2 * cos (π * x.val / P)) ^ 2 *
      (2 : ℝ) ^ (10 * ((11 : ℝ) / 4988 * (2 * Dt (arc 512 x) - At (arc 512 x) - Et (arc 512 x)) -
        (At (arc 512 x) + Et (arc 512 x) - Dt (arc 512 x))))) ≤ (2 : ℝ) ^ ((2000 : ℝ) / 4096) :=
  moment_gen hP h2 R2 (fun j => 10 * ((11 : ℝ) / 4988 * (2 * Dt j - At j - Et j) - (At j + Et j - Dt j)))
    (fun j hj => by have h := powAt_ok j hj; simp only [powAt, Bool.and_eq_true] at h; exact h.2)
    (fun j hj => (row_facts j hj).2.2.2.2.2.2.2.2.2.2) moment_facts.2.1

end SS.Fast.Score
