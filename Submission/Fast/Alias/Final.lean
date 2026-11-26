import Submission.Fast.Alias.Over

/-!
# The alias stage's error, for one main prime and on average over it

`coverLB`: half of `trial_cover`'s bound (the block deficiency average is at most `x/2`).
`stage_fail_P`: for a prime `P` with sparse distinctions, the stage errs with probability at most
`2^n·(1 - fac·(coverLB - overP))^N`.
`stage_fail_avg`: averaged over the main prime window, the error is at most
`Pr[¬Dist] + (2/coverLB)·avg overP + 2^n·(1 - fac·coverLB/2)^N`.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

variable {w : ℕ}

noncomputable def coverLB (m h L' k' Bd : ℕ) (x : ℝ) : ℝ :=
  (1 / 2) * ((m.choose h : ℝ) / 2 ^ m) * (1 / (h + 1)) *
    (1 / (((h + 1) / (2 : ℝ) ^ ((h : ℝ) - x) + Bd / (L' * ((2 : ℝ) ^ L' - 2))) * 2 ^ (L' + k')))

/-- The stage's error event (as a 0/1 value). -/
def stageWrong {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (o : TOut n) : Prop :=
  ¬ ((o = .yes → ∃ I : Finset (Fin n), ∑ i ∈ I, c i = t) ∧
     (∀ S, o = .found S → ∀ I, I ∈ S ↔ IsAlias c P t T I))

theorem trialFac_nonneg (m L' k' K : ℕ) : 0 ≤ trialFac m L' k' K := by
  unfold trialFac
  have h1 : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  apply mul_nonneg (pow_nonneg (by linarith) _)
  have hc : ((primeSet L' k').card : ℝ) ≤ 2 ^ (L' + k') := by
    have hsub : primeSet L' k' ⊆ (Finset.Ioc (2 ^ L') (2 ^ (L' + k'))) := by
      intro p hp; have hp := mem_primeSet hp; exact mem_Ioc.mpr ⟨hp.2.1, hp.2.2⟩
    have := card_le_card hsub
    rw [Nat.card_Ioc] at this
    exact_mod_cast this.trans (Nat.sub_le _ _)
  have h0 : 0 ≤ ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) := by
    apply div_nonneg (by linarith) (by positivity)
  have h1' : ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (primeSet L' k').card]
  have := pow_le_one₀ h0 h1' (n := K)
  linarith

theorem trialFac_le_one (m L' k' K : ℕ) : trialFac m L' k' K ≤ 1 := by
  unfold trialFac
  have h1 : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
  have ha : (1 - (1 / 2 : ℝ) ^ K) ^ (m + 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have ha0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ K) ^ (m + 2) := pow_nonneg (by linarith) _
  have hc : ((primeSet L' k').card : ℝ) ≤ 2 ^ (L' + k') := by
    have hsub : primeSet L' k' ⊆ (Finset.Ioc (2 ^ L') (2 ^ (L' + k'))) := by
      intro p hp; have hp := mem_primeSet hp; exact mem_Ioc.mpr ⟨hp.2.1, hp.2.2⟩
    have := card_le_card hsub
    rw [Nat.card_Ioc] at this
    exact_mod_cast this.trans (Nat.sub_le _ _)
  have h0 : 0 ≤ ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) := by
    apply div_nonneg (by linarith) (by positivity)
  have hb : 1 - ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) ^ K ≤ 1 := by
    have := pow_nonneg h0 K; linarith
  have h1' : ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (primeSet L' k').card]
  have hb0 : 0 ≤ 1 - ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) ^ K := by
    have := pow_le_one₀ h0 h1' (n := K); linarith
  calc (1 - (1 / 2 : ℝ) ^ K) ^ (m + 2) * (1 - ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) ^ K)
      ≤ 1 * 1 := mul_le_mul ha hb hb0 (by norm_num)
    _ = 1 := by norm_num

theorem card_aliases_le {n : ℕ} (A : Finset (Finset (Fin n))) : (A.card : ℝ) ≤ 2 ^ n := by
  have : A.card ≤ 2 ^ n := by
    calc A.card ≤ (univ : Finset (Finset (Fin n))).card := card_le_univ A
      _ = 2 ^ n := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]
  exact_mod_cast this

open Classical in
theorem stage_fail_P {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (m h L' k' K cap N Bd : ℕ)
    (out : Draw n → TOut n) (hout : OutSpec c P t T (balSel n m h) h cap out)
    (hhm : h ≤ m) (hmn : m ≤ n) (hD : Dist c P m) (x : ℝ) (hx : 0 < x)
    (hdef : avg ((univ : Finset (Fin n)).powersetCard h) (defi c) ≤ x / 2)
    (hw1 : 1 ≤ w) (hwn : ∀ c, c ≤ n → bitsFor c ≤ w) (hwh : bitsFor (h + 1) ≤ w) (hw' : L' + k' ≤ w)
    (hL' : 2 ≤ L') (hk' : 2 * (L' + k') ≤ 2 ^ k')
    (hBd : ∀ F U V : Finset (Fin n), (∑ i ∈ U, sgn F (bred c P) i - ∑ i ∈ V, sgn F (bred c P) i).natAbs < 2 ^ Bd)
    (hq0 : 0 ≤ trialFac m L' k' K * (coverLB m h L' k' Bd x -
        navg n m h L' k' (fun d => if over c P t T (balSel n m h) h cap d then 1 else 0)))
    (hq1 : trialFac m L' k' K * (coverLB m h L' k' Bd x -
        navg n m h L' k' (fun d => if over c P t T (balSel n m h) h cap d then 1 else 0)) ≤ 1) :
    E (stage (w := w) n m h L' k' K N out) (fun o => if stageWrong c P t T o then 1 else 0) ≤
      2 ^ n * (1 - trialFac m L' k' K * (coverLB m h L' k' Bd x -
        navg n m h L' k' (fun d => if over c P t T (balSel n m h) h cap d then 1 else 0))) ^ N := by
  set q := trialFac m L' k' K * (coverLB m h L' k' Bd x -
        navg n m h L' k' (fun d => if over c P t T (balSel n m h) h cap d then 1 else 0))
  have hmain := stage_miss (w := w) c P t T (balSel n m h) m h L' k' K cap N out hout (fun _ => q) ?_
  · have heq : (fun o : TOut n => if stageWrong c P t T o then (1 : ℝ) else 0) =
        fun o => if (o = .yes → ∃ I : Finset (Fin n), ∑ i ∈ I, c i = t) ∧
           (∀ S, o = .found S → ∀ I, I ∈ S ↔ IsAlias c P t T I) then 0 else 1 := by
      funext o; unfold stageWrong; split_ifs <;> simp_all
    rw [heq]
    refine hmain.trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_aliases_le _) (pow_nonneg (by linarith) _)
  · intro I hI
    refine le_trans ?_ (trial_hit (w := w) c P t T (balSel n m h) m h L' k' K cap out hout hmn hw1 hwn hwh hw' hL' hk' I)
    apply mul_le_mul_of_nonneg_left _ (trialFac_nonneg m L' k' K)
    apply sub_le_sub_right
    have hc := trial_cover c P t T (balSel n m h) m h L' k' Bd hhm (by simpa using hmn)
      (fun M k => balSel_sub n m h M k) hD I hI.1 hI.2 x hx hL' hk' hBd
    refine le_trans ?_ hc
    unfold coverLB
    have hrest : 0 ≤ ((m.choose h : ℝ) / 2 ^ m) * (1 / (h + 1)) *
        (1 / (((h + 1) / (2 : ℝ) ^ ((h : ℝ) - x) + Bd / (L' * ((2 : ℝ) ^ L' - 2))) * 2 ^ (L' + k'))) := by
      have h4 : (4 : ℝ) ≤ 2 ^ L' := by
        have : (2 : ℝ) ^ 2 ≤ 2 ^ L' := pow_le_pow_right₀ (by norm_num) hL'
        linarith
      have : 0 ≤ (Bd : ℝ) / (L' * ((2 : ℝ) ^ L' - 2)) := by
        apply div_nonneg (Nat.cast_nonneg _); apply mul_nonneg (Nat.cast_nonneg _); linarith
      positivity
    have hhalf : (1 / 2 : ℝ) ≤ 1 - avg ((univ : Finset (Fin n)).powersetCard h) (defi c) / x := by
      have : avg ((univ : Finset (Fin n)).powersetCard h) (defi c) / x ≤ 1 / 2 := by
        rw [div_le_iff₀ hx]; linarith
      linarith
    calc 1 / 2 * ((m.choose h : ℝ) / 2 ^ m) * (1 / (h + 1)) *
          (1 / (((h + 1) / (2 : ℝ) ^ ((h : ℝ) - x) + Bd / (L' * ((2 : ℝ) ^ L' - 2))) * 2 ^ (L' + k')))
        = 1 / 2 * (((m.choose h : ℝ) / 2 ^ m) * (1 / (h + 1)) *
          (1 / (((h + 1) / (2 : ℝ) ^ ((h : ℝ) - x) + Bd / (L' * ((2 : ℝ) ^ L' - 2))) * 2 ^ (L' + k')))) := by ring
      _ ≤ (1 - avg ((univ : Finset (Fin n)).powersetCard h) (defi c) / x) *
          (((m.choose h : ℝ) / 2 ^ m) * (1 / (h + 1)) *
          (1 / (((h + 1) / (2 : ℝ) ^ ((h : ℝ) - x) + Bd / (L' * ((2 : ℝ) ^ L' - 2))) * 2 ^ (L' + k')))) :=
          mul_le_mul_of_nonneg_right hhalf hrest
      _ = _ := by ring

theorem E_le_one_ind {β : Type} (p : Prog (BitVec w) β) (S : β → Prop) [DecidablePred S] :
    E p (fun o => if S o then (1 : ℝ) else 0) ≤ 1 := by
  calc E p (fun o => if S o then (1 : ℝ) else 0) ≤ E p (fun _ => 1) := E_mono _ fun o => by split_ifs <;> norm_num
    _ = 1 := E_const _ 1

/-- Markov over a finite average. -/
theorem avg_markov {β : Type*} (s : Finset β) (f : β → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) (a : ℝ) (ha : 0 < a) :
    avg s (fun x => if a < f x then 1 else 0) ≤ avg s f / a := by
  rw [le_div_iff₀ ha]
  unfold avg
  rw [div_mul_eq_mul_div, sum_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum; intro x hx
  split_ifs with h
  · linarith
  · simp [hf x hx]

open Classical in
theorem stage_fail_avg {n : ℕ} (c : Fin n → ℤ) (t : ℤ) (Tq : ℕ → ℤ) (L0 k0 : ℕ)
    (m h L' k' K cap N Bd : ℕ) (out : ℕ → Draw n → TOut n)
    (hout : ∀ P ∈ primeSet L0 k0, OutSpec c (P : ℤ) t (Tq P) (balSel n m h) h cap (out P))
    (hhm : h ≤ m) (hmn : m ≤ n) (x : ℝ) (hx : 0 < x)
    (hdef : avg ((univ : Finset (Fin n)).powersetCard h) (defi c) ≤ x / 2)
    (hw1 : 1 ≤ w) (hwn : ∀ c, c ≤ n → bitsFor c ≤ w) (hwh : bitsFor (h + 1) ≤ w) (hw' : L' + k' ≤ w)
    (hL' : 2 ≤ L') (hk' : 2 * (L' + k') ≤ 2 ^ k')
    (hBd : ∀ P ∈ primeSet L0 k0, ∀ F U V : Finset (Fin n),
      (∑ i ∈ U, sgn F (bred c (P : ℤ)) i - ∑ i ∈ V, sgn F (bred c (P : ℤ)) i).natAbs < 2 ^ Bd)
    (hLB : 0 < coverLB m h L' k' Bd x) (hLB1 : coverLB m h L' k' Bd x ≤ 1) :
    avg (primeSet L0 k0) (fun P => E (stage (w := w) n m h L' k' K N (out P))
        (fun o => if stageWrong c (P : ℤ) t (Tq P) o then 1 else 0)) ≤
      avg (primeSet L0 k0) (fun P => if Dist c (P : ℤ) m then (0 : ℝ) else 1) +
      avg (primeSet L0 k0) (fun P => navg n m h L' k' (fun d =>
          if over c (P : ℤ) t (Tq P) (balSel n m h) h cap d then 1 else 0)) / (coverLB m h L' k' Bd x / 2) +
      2 ^ n * (1 - trialFac m L' k' K * (coverLB m h L' k' Bd x / 2)) ^ N := by
  set LB := coverLB m h L' k' Bd x
  set fac := trialFac m L' k' K
  have hf0 := trialFac_nonneg m L' k' K
  have hf1 := trialFac_le_one m L' k' K
  set oP : ℕ → ℝ := fun P => navg n m h L' k' (fun d =>
          if over c (P : ℤ) t (Tq P) (balSel n m h) h cap d then 1 else 0)
  have hoP0 : ∀ P, 0 ≤ oP P := by
    intro P
    have := navg_mono n m h L' k' (fun _ => (0 : ℝ)) (fun d =>
      if over c (P : ℤ) t (Tq P) (balSel n m h) h cap d then 1 else 0) (fun d => by split_ifs <;> norm_num)
    refine le_trans (le_of_eq ?_) this
    unfold navg avg; simp
  have hpt : ∀ P ∈ primeSet L0 k0, E (stage (w := w) n m h L' k' K N (out P))
        (fun o => if stageWrong c (P : ℤ) t (Tq P) o then 1 else 0) ≤
      (if Dist c (P : ℤ) m then (0 : ℝ) else 1) + (if LB / 2 < oP P then 1 else 0) +
        2 ^ n * (1 - fac * (LB / 2)) ^ N := by
    intro P hP
    have hbase0 : 0 ≤ 1 - fac * (LB / 2) := by nlinarith
    have hpos : 0 ≤ (2 : ℝ) ^ n * (1 - fac * (LB / 2)) ^ N := by positivity
    by_cases hD : Dist c (P : ℤ) m
    · by_cases hO : LB / 2 < oP P
      · simp only [hD, hO, if_true, if_false]
        have := E_le_one_ind (w := w) (stage n m h L' k' K N (out P)) (stageWrong c (P : ℤ) t (Tq P))
        linarith
      · simp only [hD, hO, if_true, if_false, zero_add]
        push_neg at hO
        have hq0 : 0 ≤ fac * (LB - oP P) := mul_nonneg hf0 (by linarith)
        have hq1 : fac * (LB - oP P) ≤ 1 := by
          calc fac * (LB - oP P) ≤ 1 * 1 := mul_le_mul hf1 (by linarith [hoP0 P]) (by linarith) (by norm_num)
            _ = 1 := by norm_num
        have := stage_fail_P (w := w) c (P : ℤ) t (Tq P) m h L' k' K cap N Bd (out P) (hout P hP) hhm hmn hD x hx
          hdef hw1 hwn hwh hw' hL' hk' (hBd P hP) hq0 hq1
        refine this.trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by linarith)
        have : fac * (LB / 2) ≤ fac * (LB - oP P) := mul_le_mul_of_nonneg_left (by linarith) hf0
        linarith
    · simp only [hD, if_false]
      have := E_le_one_ind (w := w) (stage n m h L' k' K N (out P)) (stageWrong c (P : ℤ) t (Tq P))
      have : (0 : ℝ) ≤ if LB / 2 < oP P then 1 else 0 := by split_ifs <;> norm_num
      linarith
  have hsum : ∀ (f g : ℕ → ℝ) (r : ℝ), (primeSet L0 k0).Nonempty →
      avg (primeSet L0 k0) (fun P => f P + g P + r) = avg (primeSet L0 k0) f + avg (primeSet L0 k0) g + r := by
    intro f g r hne
    unfold avg
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
    field_simp [(show ((primeSet L0 k0).card : ℝ) ≠ 0 by exact_mod_cast hne.card_pos.ne')]
  rcases (primeSet L0 k0).eq_empty_or_nonempty with he | hne
  · rw [he]; unfold avg
    simp only [sum_empty, card_empty, Nat.cast_zero, div_zero, zero_add]
    have : (0 : ℝ) ≤ 1 - fac * (LB / 2) := by nlinarith
    positivity
  calc avg (primeSet L0 k0) (fun P => E (stage (w := w) n m h L' k' K N (out P))
        (fun o => if stageWrong c (P : ℤ) t (Tq P) o then 1 else 0))
      ≤ avg (primeSet L0 k0) (fun P => (if Dist c (P : ℤ) m then (0 : ℝ) else 1) + (if LB / 2 < oP P then 1 else 0) +
          2 ^ n * (1 - fac * (LB / 2)) ^ N) := avg_le_avg _ _ _ hpt
    _ = _ := hsum _ _ _ hne
    _ ≤ _ := by
        have := avg_markov (primeSet L0 k0) oP (fun P _ => hoP0 P) (LB / 2) (by linarith)
        linarith

end SS.Fast
