import Mathlib
import Submission.Cube
import Submission.Basis
import Submission.Grading

/-!
# Sensitive edges of a threshold function

For a nowhere-vanishing cube function `q` of Fourier degree at most `d`, the number of ordered
sensitive edges of its sign is at most four times the total of any dual certificate.
-/

open OAI.LeanBlast.GotsmanLinial Matrix
open scoped BigOperators

namespace AvgSens

variable {n : ℕ}

lemma chi_sq (a x : Cube n) : chi a x * chi a x = 1 := by
  rw [chi_mul, bxor_eq_none.2 rfl, chi_none]

lemma thresholdSign_cases (t : ℝ) : thresholdSign t = 1 ∨ thresholdSign t = -1 := by
  unfold thresholdSign; split_ifs <;> simp

lemma abs_mul_thresholdSign (t : ℝ) : |t| * thresholdSign t = t := by
  unfold thresholdSign
  split_ifs with h
  · rw [abs_of_nonneg h, mul_one]
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem core {d : ℕ} {q : Cube n → ℝ} (hq : q ∈ Poly n d) (hq0 : ∀ x, q x ≠ 0)
    (A : Cube n → ℝ)
    (hA : ∀ a b : Cube n, n ≤ deg a + deg b + d → (lam a + lam b) ^ 2 ≤ A a + A b) :
    ∑ x, ∑ i, (if thresholdSign (q x) = thresholdSign (q (OAI.LeanBlast.GotsmanLinial.flip i x))
      then (0 : ℝ) else 1) ≤ 4 * ∑ a, A a := by
  set s : Cube n → ℝ := fun x => Real.sqrt |q x| with hs_def
  have hs : ∀ x, s x ≠ 0 := fun x => by
    have : 0 < |q x| := abs_pos.2 (hq0 x)
    exact (Real.sqrt_pos.2 this).ne'
  have hss : ∀ x, s x * s x = |q x| := fun x => Real.mul_self_sqrt (abs_nonneg _)
  set Q : Mat n := gradedMatrix s with hQ_def
  have hQ : Q * Qᵀ = 1 := gradedMatrix_orth hs
  have hZ : ∀ (i : Fin n) (a b : Cube n), deg b + 1 < deg a → (Q * zmat i * Qᵀ) a b = 0 := by
    intro i a b hab
    obtain ⟨φ, hφ, e⟩ := gradedMatrix_form s b
    have h1 : (Q * zmat i * Qᵀ) a b = ∑ x, Q a x * (s x * (cubeCoord x i * φ x)) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [zmat, Matrix.mul_diagonal, Matrix.transpose_apply, hQ_def, e]
      ring
    rw [h1]
    exact gradedMatrix_perp s a hab (coord_mul_mem_Poly i hφ)
  set h : Cube n → ℝ := fun x => thresholdSign (q x) * chi full x with hh_def
  have hχ : ∀ x : Cube n, chi full x = 1 ∨ chi full x = -1 := fun x =>
    mul_self_eq_one_iff.1 (chi_sq full x)
  have hh : ∀ x, h x = 1 ∨ h x = -1 := by
    intro x
    simp only [hh_def]
    rcases thresholdSign_cases (q x) with e | e <;> rcases hχ x with e' | e' <;> rw [e, e'] <;> simp
  have hent : ∀ a b : Cube n, (Q * diagonal h * Qᵀ) a b ≠ 0 → n ≤ deg a + deg b + d := by
    intro a b hne
    by_contra hlt
    apply hne
    obtain ⟨φ, hφ, e⟩ := gradedMatrix_form s a
    obtain ⟨ψ, hψ, e'⟩ := gradedMatrix_form s b
    have h1 : (Q * diagonal h * Qᵀ) a b = ∑ x, φ x * ψ x * q x * chi full x := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, hQ_def, e, e']
      simp only [hh_def]
      have := abs_mul_thresholdSign (q x)
      have h2 := hss x
      linear_combination φ x * ψ x * chi full x * this +
        φ x * ψ x * chi full x * thresholdSign (q x) * h2
    rw [h1]
    exact sum_mul_full (by omega) hφ hψ hq
  have hedge : ∀ x i, (if thresholdSign (q x) =
      thresholdSign (q (OAI.LeanBlast.GotsmanLinial.flip i x)) then (0 : ℝ) else 1) =
      (if h x = h (OAI.LeanBlast.GotsmanLinial.flip i x) then (1 : ℝ) else 0) := by
    intro x i
    simp only [hh_def]
    rw [chi_flip]
    simp only [full, if_true]
    rcases thresholdSign_cases (q x) with e | e <;>
      rcases thresholdSign_cases (q (OAI.LeanBlast.GotsmanLinial.flip i x)) with e' | e' <;>
      rcases hχ x with e'' | e'' <;> rw [e, e', e''] <;> norm_num
  simp only [hedge]
  have h1 := edges_le hQ hZ h hh
  have h2 := hs_anti_le hQ h hh A fun a b hne => hA a b (hent a b hne)
  linarith

end AvgSens
