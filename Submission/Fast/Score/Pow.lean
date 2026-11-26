import Submission.Fast.Score.Data
import Submission.Fast.Filter.Step
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Generic real-number facts behind the score certificate: powers of two from `T`-th power checks, and the
sandwich `avg_y V(arc y) ≈ (1/M) Σ_b V b` for `P ≥ 2^40`, `M = 512`. -/

open Finset Real SS.Fast.Filter

namespace SS.Fast.Score

theorem two_rpow_pow (k : ℤ) : ((2 : ℝ) ^ ((k : ℝ) / 4096)) ^ (4096 : ℕ) = (2 : ℝ) ^ (k : ℝ) := by
  rw [← rpow_natCast, ← rpow_mul (by norm_num)]; congr 1; push_cast; ring

theorem two_zpow_split (k : ℤ) (h : 0 < k + 40 * 4096) :
    (2 : ℝ) ^ (k : ℝ) = (2 : ℝ) ^ ((k + 40 * 4096).toNat) / (2 ^ 40) ^ 4096 := by
  have e : ((k + 40 * 4096).toNat : ℝ) = (k : ℝ) + 40 * 4096 := by
    have := Int.toNat_of_nonneg h.le
    exact_mod_cast this
  rw [← rpow_natCast 2 (k + 40 * 4096).toNat, e, rpow_add (by norm_num), ← pow_mul]
  rw [show ((40 : ℝ) * 4096) = ((40 * 4096 : ℕ) : ℝ) by norm_num, rpow_natCast]
  field_simp

/-- From `lo^T ≤ 2^(k+40T)`: `lo / 2^40 ≤ 2^{k/T}`. -/
theorem lo_le (k : ℤ) (lo : ℕ) (h1 : lo ^ 4096 ≤ 2 ^ (k + 40 * 4096).toNat) (h0 : 0 < k + 40 * 4096) :
    (lo : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ ((k : ℝ) / 4096) := by
  have hy : 0 ≤ (2 : ℝ) ^ ((k : ℝ) / 4096) := (rpow_pos_of_pos (by norm_num) _).le
  refine (pow_le_pow_iff_left₀ (by positivity) hy (by norm_num : (4096 : ℕ) ≠ 0)).1 ?_
  rw [two_rpow_pow, two_zpow_split k h0, div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast h1

/-- From `2^(k+40T) ≤ hi^T`: `2^{k/T} ≤ hi / 2^40`. -/
theorem le_hi (k : ℤ) (hi : ℕ) (h1 : 2 ^ (k + 40 * 4096).toNat ≤ hi ^ 4096) (h0 : 0 < k + 40 * 4096) :
    (2 : ℝ) ^ ((k : ℝ) / 4096) ≤ (hi : ℝ) / 2 ^ 40 := by
  refine (pow_le_pow_iff_left₀ (rpow_pos_of_pos (by norm_num) _).le (by positivity)
    (by norm_num : (4096 : ℕ) ≠ 0)).1 ?_
  rw [two_rpow_pow, two_zpow_split k h0, div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast h1

theorem powOk_spec (k : ℤ) (lo : ℕ) (h : powOk k lo = true) :
    (lo : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ ((k : ℝ) / 4096) ∧ (2 : ℝ) ^ ((k : ℝ) / 4096) ≤ ((lo + 1 : ℕ) : ℝ) / 2 ^ 40 := by
  simp only [powOk, T, Kb, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3' : 0 < k + 40 * 4096 := by have := of_decide_eq_true h3; simpa using this
  have h1' : lo ^ 4096 ≤ 2 ^ (k + 40 * 4096).toNat := by have := of_decide_eq_true h1; simpa using this
  have h2' : 2 ^ (k + 40 * 4096).toNat ≤ (lo + 1) ^ 4096 := by
    have := (of_decide_eq_true h2).le; simpa using this
  exact ⟨lo_le k lo h1' h3', le_hi k (lo + 1) h2' h3'⟩

theorem powHi_spec (k : ℤ) (hi : ℕ) (h : powHi k hi = true) :
    (2 : ℝ) ^ ((k : ℝ) / 4096) ≤ (hi : ℝ) / 2 ^ 40 := by
  simp only [powHi, T, Kb, Bool.and_eq_true] at h
  obtain ⟨h1, h3⟩ := h
  exact le_hi k hi (by have := of_decide_eq_true h1; simpa using this)
    (by have := of_decide_eq_true h3; simpa using this)

/-! The arc sandwich. -/

variable {P : ℕ} [NeZero P]

noncomputable def ρ : ℝ := 1 / 2 ^ 31

omit [NeZero P] in
theorem M_div_P (hP : 2 ^ 40 ≤ P) : (512 : ℝ) / P ≤ ρ := by
  have : (2 : ℝ) ^ 40 ≤ P := by exact_mod_cast hP
  rw [ρ, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem cavg_arc_le (hP : 2 ^ 40 ≤ P) (V : ℕ → ℝ) (hV : ∀ b, 0 ≤ V b) :
    cavg (fun y : ZMod P => V (arc 512 y)) ≤ (1 + ρ) / 512 * ∑ b ∈ range 512, V b := by
  have h := sum_step_le (P := P) 512 (by norm_num) V hV
  have hPr : (0 : ℝ) < P := cast_P_pos
  have hS : 0 ≤ ∑ b ∈ range 512, V b := sum_nonneg fun b _ => hV b
  have hm := M_div_P hP
  unfold cavg
  rw [div_le_iff₀ hPr]
  have e : (512 : ℝ) / P * P = 512 := by field_simp
  push_cast at h
  nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hPr.le hS)]

theorem le_cavg_arc (hP : 2 ^ 40 ≤ P) (V : ℕ → ℝ) (hV : ∀ b, 0 ≤ V b) :
    (1 - ρ) / 512 * ∑ b ∈ range 512, V b ≤ cavg (fun y : ZMod P => V (arc 512 y)) := by
  have h := le_sum_step (P := P) 512 (by norm_num) V hV
  have hPr : (0 : ℝ) < P := cast_P_pos
  have hS : 0 ≤ ∑ b ∈ range 512, V b := sum_nonneg fun b _ => hV b
  have hm := M_div_P hP
  unfold cavg
  rw [le_div_iff₀ hPr]
  have e : (512 : ℝ) / P * P = 512 := by field_simp
  push_cast at h
  nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hPr.le hS)]

end SS.Fast.Score
