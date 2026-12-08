import Mathlib
import Submission.Cube

/-!
# The mean absolute deviation of the centred degree

The sum of `|lam a|` over the cube is `n * choose (n - 1) (n / 2)`, and Wallis' product bounds the
central binomial coefficient.
-/

open OAI.LeanBlast.GotsmanLinial
open scoped BigOperators

namespace AvgSens

variable {n : ℕ}

/-- Indices correspond to subsets of the coordinates. -/
def suppEquiv (n : ℕ) : Cube n ≃ Finset (Fin n) where
  toFun a := Finset.univ.filter fun i => a i = true
  invFun s := fun i => decide (i ∈ s)
  left_inv a := by funext i; simp
  right_inv s := by ext i; simp

lemma sum_deg (F : ℕ → ℝ) :
    ∑ a : Cube n, F (deg a) = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * F k := by
  have h1 : ∑ a : Cube n, F (deg a) = ∑ s : Finset (Fin n), F s.card :=
    Fintype.sum_equiv (suppEquiv n) _ _ fun a => rfl
  have h2 := Finset.sum_powerset_apply_card F (x := (Finset.univ : Finset (Fin n)))
  rw [Finset.powerset_univ] at h2
  rw [h1, h2]
  simp [nsmul_eq_mul]

lemma sum_lam : ∑ a : Cube n, lam a = 0 := by
  have h := Equiv.sum_comp (complEquiv (n := n)) lam
  have h2 : ∑ a : Cube n, lam (complEquiv a) = -∑ a : Cube n, lam a := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => lam_compl a
  linarith

lemma telescope (N m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((N + 1).choose k : ℝ) * ((N + 1 : ℝ) - 2 * k) =
      (N + 1 : ℝ) * N.choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h : ((N + 1 : ℕ) : ℝ) * (N.choose m : ℝ) = ((N + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq N m
    have h2 : ((N + 1).choose (m + 1) : ℝ) = N.choose m + N.choose (m + 1) := by
      exact_mod_cast Nat.choose_succ_succ N m
    push_cast at h ⊢
    rw [h2] at h ⊢
    linear_combination (2 : ℝ) * h

/-- The total absolute deviation of the centred degree. -/
theorem sum_abs_lam (N : ℕ) :
    ∑ a : Cube (N + 1), |lam a| = (N + 1 : ℝ) * N.choose ((N + 1) / 2) := by
  have h1 : ∑ a : Cube (N + 1), |lam a| = ∑ a : Cube (N + 1), (|lam a| - lam a) := by
    rw [Finset.sum_sub_distrib, sum_lam, sub_zero]
  have h2 : ∀ a : Cube (N + 1), |lam a| - lam a =
      (fun k : ℕ => max ((N + 1 : ℝ) - 2 * k) 0) (deg a) := by
    intro a
    unfold lam
    push_cast
    rcases le_total 0 ((deg a : ℝ) - (N + 1 : ℝ) / 2) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
  rw [h1, Finset.sum_congr rfl fun a _ => h2 a,
    sum_deg (n := N + 1) (fun k : ℕ => max ((N + 1 : ℝ) - 2 * k) 0), ← telescope N ((N + 1) / 2)]
  symm
  have hsub : Finset.range ((N + 1) / 2 + 1) ⊆ Finset.range (N + 1 + 1) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : 2 * k ≤ N + 1 := by
      simp only [Finset.mem_range] at hk
      omega
    have : (2 : ℝ) * k ≤ N + 1 := by exact_mod_cast hk'
    rw [max_eq_left (by linarith)]
  · intro k _ hk
    have hk' : N + 1 ≤ 2 * k := by
      simp only [Finset.mem_range] at hk
      omega
    have : (N + 1 : ℝ) ≤ 2 * k := by exact_mod_cast hk'
    rw [max_eq_right (by linarith), mul_zero]

/-- Wallis' bound for the central binomial coefficient. -/
theorem centralBinom_sq_le (m : ℕ) :
    (m.centralBinom : ℝ) ^ 2 * (2 * m + 1) ^ 2 * Real.pi ≤ 16 ^ m * (4 * (m + 1)) := by
  have h1 := Real.Wallis.le_W m
  rw [Real.Wallis.W_eq_factorial_ratio] at h1
  have hf : (m.centralBinom : ℝ) * (m.factorial : ℝ) ^ 2 = ((2 * m).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
    rw [← this]; push_cast; ring
  have hm : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hc : (0 : ℝ) < (m.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  rw [← hf] at h1
  have e : (2 : ℝ) ^ (4 * m) * (m.factorial : ℝ) ^ 4 /
      (((m.centralBinom : ℝ) * (m.factorial : ℝ) ^ 2) ^ 2 * (2 * m + 1)) =
      16 ^ m / ((m.centralBinom : ℝ) ^ 2 * (2 * m + 1)) := by
    rw [pow_mul]
    norm_num
    field_simp
  rw [e, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)] at h1
  nlinarith [h1]

end AvgSens
