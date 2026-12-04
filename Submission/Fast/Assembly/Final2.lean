import Submission.Fast.Assembly.Final
import Submission.Fast.HL.Dp2
import Submission.Fast.Assembly.MainEr

/-!
# `SolvedInTime α` up to one command for small numbers

The main case of the dispatcher is split once more: `s := dpSplit mbS s2` runs the main branch `mbS` when
`5 n ≤ 12 · x.bits` (where `mb_mainE` and `er_main` apply) and a command `s2` otherwise. `solved_split`: if `s2`
decides the instance exactly (`v = true ↔ x.yes`) within `Cd n` steps from the state the input reader leaves,
whenever `2^100 ≤ n` and `12 · x.bits < 5 n`, and `Cd` has rate `0.4999`, then `SolvedInTime α` for rational
`α > tmAC + e45`.
-/

open BigOSpeedrun.SubsetSum SS.Prob SS.Prob.Prog Finset

namespace SS.Fast.Impl.HL

open SS.Fast.Impl SS.Fast.Numbers SS.Fast.Det SS.Fast.Checksum SS.Fast

theorem dp_big_iff {n : ℕ} (x : Instance n) (hn : 1 ≤ n) :
    2 ^ ((5 * n + 11) / 12 - 1) ≤ mxL (dpaN x) x.t n ↔ 5 * n ≤ 12 * x.bits := by
  rw [dp_max]
  have hM : x.maxValue ≠ 0 := by
    have h0 := x.pos ⟨0, hn⟩
    have := (br_foldl_max (List.ofFn x.a) x.t).2 _ (List.mem_ofFn.mpr ⟨⟨0, hn⟩, rfl⟩)
    unfold Instance.maxValue; omega
  rw [← Nat.le_log2 hM]; unfold Instance.bits; omega

/-- The value of the split main case: `er_main`'s random program on large numbers, the answer on small ones. -/
noncomputable def spPm (n : ℕ) (x : Instance n) : Prog (BitVec (wordLength n x.bits)) Bool := by
  classical
  exact if 5 * n ≤ 12 * x.bits then
    fullRun (w := wordLength n x.bits) (par n) (mb_e n) (fun i : Fin n => ((dpaN x i : ℕ) : ℤ))
      (prelimOut n (dpaN x) x.t (par n).cap0)
      (spOutC (par n) (mb_e n) (erL n) (erL n) (fun i : Fin n => ((dpaN x i : ℕ) : ℤ)) (x.t : ℤ))
      (erOutA n (fun i : Fin n => ((dpaN x i : ℕ) : ℤ)) (x.t : ℤ)) (fun P => decR P)
  else .ret (decide x.yes)

open Classical in
/-- **`SolvedInTime α` given a command for small numbers and `α > tmAC + e45`.** -/
theorem solved_split {α : ℚ} (s2 : Stmt) (Cd : ℕ → ℕ)
    (hwf2 : ∀ (n : ℕ) (x : Instance n) ρ, WF (brE (wordLength n x.bits) (brMi x) ρ) s2)
    (hs2 : ∀ (n : ℕ) (x : Instance n), 2 ^ 100 ≤ n → 12 * x.bits < 5 * n →
      ∀ ρ (m : St), m.reg 0 = 0 → m.reg 1 = 1 → m.reg 2000 = n → m.reg 2005 = x.t →
        (∀ k < n, m.arr 2200 k = dpaN x k) → m.pos = 0 →
        ∃ v : Bool, (v = true ↔ x.yes) ∧ Hl (brE (wordLength n x.bits) (brMi x) ρ) s2 m v (Cd n))
    (hCd : tmN Cd (4999 / 10000)) (hα : tmAC + e45 < (α : ℝ)) :
    SolvedInTime α := by
  obtain ⟨N1, hN1⟩ := er_main
  refine solved_of (dpSplit mbS s2) (fun n => 14 * n + 202 + iniCost n + Cd n) spPm
    (fun n x ρ => dpSplit_wf br_tlay (by show 2300 ≤ brA; rw [brA_eq]) (by show bB ≤ brS; rw [brS_eq, bB_eq]; omega)
      (mb_wf (by show 2300 ≤ brA; rw [brA_eq]) (by show bB ≤ brS; rw [brS_eq, bB_eq]; omega) br_tlay) (hwf2 n x ρ)) (fun n x hn ρ m m0 m1 mrn mrt mha mpos => ?_) ⟨N1, fun n hn x hb => ?_⟩ ?_ hα
  · -- the machine
    have hn2 : 2 ≤ n := le_trans (by norm_num) hn
    obtain ⟨w7, wn, wA, wt, wa, -⟩ := dp_words x hn2
    have hwl := nk_wl n x.bits (by omega)
    have h5 : 5 * n + 11 < 2 ^ wordLength n x.bits := by
      have h1 := Nat.lt_two_pow_self (n := n)
      have h2 : 2 ^ (n + 4) ≤ 2 ^ wordLength n x.bits := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (n + 4) = 16 * 2 ^ n := by rw [pow_add]; ring
      omega
    have hEA : 2300 ≤ (brE (wordLength n x.bits) (brMi x) ρ).A := by show 2300 ≤ brA; rw [brA_eq]
    have hES : bB ≤ (brE (wordLength n x.bits) (brMi x) ρ).S := by show bB ≤ brS; rw [brS_eq, bB_eq]; omega
    have hb : x.maxValue < 2 ^ x.bits := Nat.lt_log2_self
    have haN : ∀ i < n, dpaN x i < 2 ^ x.bits := fun i hi => by
      simp only [dpaN, hi, ↓reduceDIte]
      exact lt_of_le_of_lt ((br_foldl_max _ _).2 _ (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩)) hb
    have htB : x.t < 2 ^ x.bits := lt_of_le_of_lt (br_foldl_max _ _).1 hb
    have key := dp_split (E := brE (wordLength n x.bits) (brMi x) ρ) br_tlay hEA hES m n x.t (dpaN x) m0 m1 mrn mrt
      mha w7 h5 wn (by omega) wA wt wa mbS s2 _ (decide x.yes) (iniCost n + tmMainG tmTgNk nkR0 n) (Cd n)
      (fun hbig m' a0 a1 an a5 aa ap =>
        mb_mainE hn (brE (wordLength n x.bits) (brMi x) ρ) ρ (fun _ => rfl) br_tlay brA_eq hES x.bits hwl
          ((dp_big_iff x (by omega)).mp hbig) (dpaN x) (fun i : Fin n => ((dpaN x i : ℕ) : ℤ)) (fun _ => rfl)
          x.t haN htB m' a0 a1 an a5 aa (by rw [ap, mpos]))
      (fun _ m' a0 a1 an a5 aa ap => by
        obtain ⟨v, hv, hl⟩ := hs2 n x hn (by
            have := (dp_big_iff x (by omega)).not.mp ‹_›; omega) ρ m' a0 a1 an a5 aa (by rw [ap, mpos])
        have e : v = decide x.yes := by
          cases v
          · simp only [Bool.false_eq_true, false_iff] at hv; simp [hv]
          · simp only [true_iff] at hv; simp [hv]
        rw [← e]; exact hl)
    refine Hl.mono ?_ (by omega : 14 * n + 200 + (iniCost n + tmMainG tmTgNk nkR0 n + Cd n + 2) ≤
      14 * n + 202 + iniCost n + Cd n + tmMainG tmTgNk nkR0 n)
    convert key using 2
    unfold spPm
    by_cases hc : 5 * n ≤ 12 * x.bits
    · rw [if_pos hc, if_pos ((dp_big_iff x (by omega)).mpr hc)]; rfl
    · rw [if_neg hc, if_neg (fun h => hc ((dp_big_iff x (by omega)).mp h))]; rfl
  · -- the error
    unfold spPm
    by_cases hc : 5 * n ≤ 12 * x.bits
    · rw [if_pos hc]
      have hbB : x.maxValue < 2 ^ x.bits := Nat.lt_log2_self
      exact hN1 n hn x.bits hb (dpaN x) x.t
        (fun i => by
          simp only [dpaN, i.isLt, ↓reduceDIte]
          exact lt_of_le_of_lt ((br_foldl_max _ _).2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) hbB)
        (lt_of_le_of_lt (br_foldl_max _ _).1 hbB) (mb_e n)
    · rw [if_neg hc, E_ret, dp_wrong]; simp
  · -- the cost rate
    have h1 : tmN (fun n => 14 * n + 202) 0 := by
      refine tmN_le (by norm_num) (tmN_add (tmN_mul (tmN_c 14) tmN_id) (tmN_c 202))
    have h2 := tmN_add (tmN_add h1 tm_iniCost) hCd
    refine tmN_le (by norm_num) h2

end SS.Fast.Impl.HL
