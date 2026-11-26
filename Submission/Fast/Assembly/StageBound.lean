import Submission.Fast.Assembly.ChkBound

/-!
# One carry stage's error, averaged over the main prime

`stage_ES`: `stage_fail_avg` with the distinction failures bounded by `dist_prob` and the cap overflows by
`avg_overP_le`. The size hypotheses all follow from one bound on the weights and the target.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

variable {w : ℕ}

theorem tq_dvd (t : ℤ) (r : ℕ) (P : ℕ) : (P : ℤ) ∣ (t % P + r * P) - t := by
  have := Int.mul_ediv_add_emod t P
  exact ⟨r - t / P, by linear_combination this⟩

theorem abs_sum_le_total {n : ℕ} (f : Fin n → ℤ) (U : Finset (Fin n)) : |∑ i ∈ U, f i| ≤ ∑ i, |f i| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ => abs_nonneg _)

theorem abs_wt_le {n : ℕ} (F : Finset (Fin n)) (f : Fin n → ℤ) (r : Finset (Fin n) × Finset (Fin n)) :
    |wt F f r| ≤ 2 * ∑ i, |f i| := by
  unfold wt
  have h1 := abs_sum_le_total (sgn F f) r.1
  have h2 := abs_sum_le_total (sgn F f) r.2
  have h3 : ∑ i, |sgn F f i| = ∑ i, |f i| := by
    refine sum_congr rfl fun i _ => ?_; unfold sgn; split_ifs <;> simp
  rw [h3] at h1 h2
  calc |∑ i ∈ r.1, sgn F f i + ∑ i ∈ r.2, sgn F f i| ≤ |∑ i ∈ r.1, sgn F f i| + |∑ i ∈ r.2, sgn F f i| :=
        abs_add_le _ _
    _ ≤ 2 * ∑ i, |f i| := by linarith

theorem natAbs_lt_of {x : ℤ} {B : ℕ} (h : |x| < 2 ^ B) : x.natAbs < 2 ^ B := by
  have : (x.natAbs : ℤ) < 2 ^ B := by rw [Int.natCast_natAbs]; exact h
  exact_mod_cast this

open Classical in
theorem stage_ES {n : ℕ} (c : Fin n → ℤ) (t : ℤ) (r : ℕ) (L0 k0 : ℕ)
    (m h L' k' K cap Ntr B : ℕ) (out : ℕ → Draw n → TOut n)
    (hout : ∀ P ∈ primeSet L0 k0, OutSpec c (P : ℤ) t (t % P + r * P) (balSel n m h) h cap (out P))
    (hhm : h ≤ m) (hnm : 2 * m ≤ n) (x : ℝ) (hx : 0 < x)
    (hdef : avg ((univ : Finset (Fin n)).powersetCard h) (defi c) ≤ x / 2)
    (hw1 : 1 ≤ w) (hwn : ∀ c, c ≤ n → bitsFor c ≤ w) (hwh : bitsFor (h + 1) ≤ w) (hw' : L' + k' ≤ w)
    (hL' : 2 ≤ L') (hk' : 2 * (L' + k') ≤ 2 ^ k') (hL0 : 2 ≤ L0) (hk0 : 2 * (L0 + k0) ≤ 2 ^ k0)
    (hB : 6 * ∑ i, |c i| + |t| < 2 ^ B)
    (Bd : ℕ) (hBd : 2 * (n : ℤ) * 2 ^ (L0 + k0) < 2 ^ Bd)
    (hLB : 0 < coverLB m h L' k' Bd x) (hLB1 : coverLB m h L' k' Bd x ≤ 1)
    (S X : ℝ) (hS : ∀ k ≤ h, ((m.choose k * m.choose (h - k) : ℕ) : ℝ) ≤ S)
    (hX0 : 0 ≤ X) (hX : (4 : ℝ) ^ m + 4 * (2 ^ (n - m) * S) ≤ X ^ 2) (hcap : 0 < cap) :
    avg (primeSet L0 k0) (fun P => E (stage (w := w) n m h L' k' K Ntr (out P))
        (fun o => if stageWrong c (P : ℤ) t (t % P + r * P) o then 1 else 0)) ≤
      (∑ j ∈ range (m + 1), (n.choose j : ℝ)) ^ 2 * (B / (L0 * ((2 : ℝ) ^ L0 - 2))) +
      (2 * X + 2 ^ (n - m) * S * (B / (L0 * ((2 : ℝ) ^ L0 - 2)))) / (2 ^ L' * cap) /
        (coverLB m h L' k' Bd x / 2) +
      2 ^ n * (1 - trialFac m L' k' K * (coverLB m h L' k' Bd x / 2)) ^ Ntr := by
  have hsum0 : 0 ≤ ∑ i, |c i| := sum_nonneg fun _ _ => abs_nonneg _
  have main := stage_fail_avg (w := w) c t (fun P => t % P + r * P) L0 k0 m h L' k' K cap Ntr Bd out hout
    hhm (by omega) x hx hdef hw1 hwn hwh hw' hL' hk' ?_ hLB hLB1
  · have hd := dist_prob L0 k0 B m hL0 hk0 c (fun U V => natAbs_lt_of (by
      have h1 := abs_sum_le_total c U
      have h2 := abs_sum_le_total c V
      have := abs_sub (∑ i ∈ U, c i) (∑ i ∈ V, c i)
      have : (0 : ℤ) ≤ |t| := abs_nonneg _
      linarith))
    rw [Fintype.card_fin] at hd
    have ho := avg_overP_le n m h L' k' L0 k0 B cap c t (fun P => t % P + r * P) (fun P => tq_dvd t r P) hhm hnm
      hL0 hk0 (fun F r1 r2 => natAbs_lt_of (by
        have h1 := abs_wt_le F.1 c r1
        have h2 := abs_wt_le F.1 c r2
        have h3 := abs_sum_le_total c F.1
        have h4 : |wt F.1 c r1 + wt F.1 c r2 - (t - ∑ i ∈ F.1, c i)| ≤
            |wt F.1 c r1| + |wt F.1 c r2| + |t| + |∑ i ∈ F.1, c i| := by
          have := abs_add_le (wt F.1 c r1 + wt F.1 c r2) (-(t - ∑ i ∈ F.1, c i))
          have := abs_add_le (wt F.1 c r1) (wt F.1 c r2)
          have := abs_sub t (∑ i ∈ F.1, c i)
          rw [← sub_eq_add_neg, abs_neg] at *
          linarith
        linarith)) S X hS hX0 hX hcap
    have hLB2 : 0 < coverLB m h L' k' Bd x / 2 := by linarith
    have := div_le_div_of_nonneg_right ho hLB2.le
    linarith
  · intro P hP F U V
    have hPm := mem_primeSet hP
    have hPle : (P : ℤ) ≤ 2 ^ (L0 + k0) := by exact_mod_cast hPm.2.2
    have hP0 : (0 : ℤ) < P := by have := hPm.1.pos; exact_mod_cast this
    have hb : ∀ i, |sgn F (bred c (P : ℤ)) i| < P := by
      intro i
      have h0 := Int.emod_nonneg (c i) hP0.ne'
      have h1 := Int.emod_lt_of_pos (c i) hP0
      have : |bred c (P : ℤ) i| < P := by unfold bred; rw [abs_of_nonneg h0]; exact h1
      unfold sgn; split_ifs <;> simpa [abs_neg] using this
    have htot : ∑ i, |sgn F (bred c (P : ℤ)) i| ≤ n * P := by
      calc ∑ i, |sgn F (bred c (P : ℤ)) i| ≤ ∑ _i : Fin n, (P : ℤ) := sum_le_sum fun i _ => (hb i).le
        _ = n * P := by simp
    apply natAbs_lt_of
    have h1 := abs_sum_le_total (sgn F (bred c (P : ℤ))) U
    have h2 := abs_sum_le_total (sgn F (bred c (P : ℤ))) V
    have := abs_sub (∑ i ∈ U, sgn F (bred c (P : ℤ)) i) (∑ i ∈ V, sgn F (bred c (P : ℤ)) i)
    have hn0 : (0 : ℤ) ≤ n := by positivity
    have : (n : ℤ) * P ≤ n * 2 ^ (L0 + k0) := mul_le_mul_of_nonneg_left hPle hn0
    linarith

end SS.Fast
