import Submission.Fast.HL.DpC
import Submission.Fast.HL.BrTop
import Submission.Fast.Numbers.TimeNk
import Submission.Fast.Assembly.Top

/-!
# The final assembly: dispatcher + main command ⇒ `SolvedInTime`

`P := brProg 2200 (dpS j s)`: the prologue reads the input (`n` in register 2000, `t` in 2005, `a` in array
2200), the dispatcher runs the brute force unless `2^(100 j) ≤ n` and `x.bits ≤ 2^(n/2^20)`, and otherwise runs
the main command `s`.

`final_of`: from (1) `s` halting with the value of a random program `p n x` within `C n` steps from any state that
holds the input, (2) the error of `p n x` at most `1/3`, both for `2^(100 j) ≤ n` and `x.bits ≤ 2^(n/2^20)`, and
(3) a `BigO` bound on `D(n+1) + (if n < 2^(100 j) then tmFB n else C n)` for every `D`, it follows that
`SolvedInTime α`. `solved_of`: the same for rational `α > tmAC + e45` from the main-branch shape of
`mb_mainE`, an `er_main` style error bound (eventually in `n`) and `tmN Ci 0.4999` for the init cost.
-/

open BigOSpeedrun.SubsetSum SS.Prob SS.Prob.Prog Finset Filter Topology

namespace SS.Fast.Impl.HL

open SS.Fast.Impl SS.Fast.Numbers

/-- The inputs as a function on `ℕ`. -/
def dpaN {n : ℕ} (x : Instance n) : ℕ → ℕ := fun j => if h : j < n then x.a ⟨j, h⟩ else 0

theorem dp_max {n : ℕ} (x : Instance n) : mxL (dpaN x) x.t n = x.maxValue := by
  unfold Instance.maxValue; rw [mxL_ofFn n x.a x.t]; rfl

theorem dp_bits_le {n : ℕ} (x : Instance n) (Q : ℕ) (hQ : 1 ≤ Q) : x.bits ≤ Q ↔ x.maxValue < 2 ^ Q := by
  unfold Instance.bits
  rcases Nat.eq_zero_or_pos x.maxValue with h | h
  · rw [h]; simp only [Nat.log2_zero, zero_add]
    exact ⟨fun _ => Nat.two_pow_pos _, fun _ => hQ⟩
  · rw [← Nat.log2_lt h.ne']; omega

theorem dp_cond {n : ℕ} (x : Instance n) (j : ℕ) :
    (2 ^ (100 * j) ≤ n ∧ mxL (dpaN x) x.t n < 2 ^ (2 ^ (n / 2 ^ 20))) ↔
      (2 ^ (100 * j) ≤ n ∧ x.bits ≤ 2 ^ (n / 2 ^ 20)) := by
  rw [dp_max, dp_bits_le x _ (Nat.one_le_two_pow)]

theorem dp_yes {n : ℕ} (x : Instance n) :
    (∃ S : Fin n → Bool, (List.ofFn fun i : Fin n => if S i then dpaN x i else 0).sum = x.t) ↔ x.yes := by
  have e : ∀ i : Fin n, dpaN x i = x.a i := fun i => by simp [dpaN, i.isLt]
  unfold Instance.yes; simp only [e]

/-- The machine facts at the word length of the statement. -/
theorem dp_words {n : ℕ} (x : Instance n) (hn : 2 ≤ n) :
    7 ≤ wordLength n x.bits ∧ n < wordLength n x.bits ∧ brA * n ≤ 2 ^ (wordLength n x.bits - 1) ∧
      x.t < 2 ^ wordLength n x.bits ∧ (∀ k < n, dpaN x k < 2 ^ wordLength n x.bits) ∧
      ∑ i ∈ range n, dpaN x i < 2 ^ wordLength n x.bits := by
  have hwl := nk_wl n x.bits (by omega)
  have hb : x.maxValue < 2 ^ x.bits := Nat.lt_log2_self
  have haB : ∀ k < n, dpaN x k < 2 ^ x.bits := fun k hk => by
    simp only [dpaN, hk, ↓reduceDIte]
    exact lt_of_le_of_lt ((br_foldl_max _ _).2 _ (List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩)) hb
  have htB : x.t < 2 ^ x.bits := lt_of_le_of_lt (br_foldl_max _ _).1 hb
  have hbw : 2 ^ x.bits ≤ 2 ^ wordLength n x.bits := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨-, h2, h3, h4, h5⟩ := nk_bf (n := n) hn x.bits (w := wordLength n x.bits) (A := brA) hwl
    (by rw [brA_eq]; norm_num) (dpaN x) haB x.t htB
  exact ⟨by omega, h2, h3, h4, fun k hk => lt_of_lt_of_le (haB k hk) hbw, h5⟩

/-- The state the input reader leaves, as the dispatcher needs it. -/
theorem dp_post {n : ℕ} (x : Instance n) (hn : 2 ≤ n) (τ m : St) (hp : BrPost x 2200 (brσ (brMi x)) τ)
    (hag : Agree m τ) :
    m.reg 2000 = n ∧ m.reg 2005 = x.t ∧ (∀ k < n, m.arr 2200 k = dpaN x k) ∧ m.pos = 0 := by
  have R : ∀ y, y < 3000 → m.reg y = τ.reg y := fun y hy => hag.2.2 y (by unfold isT tB; omega)
  refine ⟨?_, by rw [R 2005 (by norm_num)]; exact hp.t, fun k hk => ?_, by rw [hag.2.1, hp.pos]⟩
  · rw [R 2000 (by norm_num), hp.reg 2000 (by decide) (by decide) (by decide)]
    exact (br_out (br_sz x hn)).rn
  · rw [hag.1, hp.arr k hk]; simp [dpaN, hk]

section
variable (j : ℕ) (s : Stmt) (C : ℕ → ℕ) (p : ∀ (n : ℕ) (x : Instance n), Prog (BitVec (wordLength n x.bits)) Bool)

/-- What the machine computes on one input. -/
noncomputable def dpP {n : ℕ} (x : Instance n) : Prog (BitVec (wordLength n x.bits)) Bool := by
  classical
  exact if 2 ^ (100 * j) ≤ n ∧ x.bits ≤ 2 ^ (n / 2 ^ 20) then p n x else .ret (decide x.yes)

/-- Its cost bound after the input reader. -/
def dpC (n : ℕ) : ℕ := 14 * n + 202 * j + 400 + (C n + (11 * n + 7 + tmFB n) + 2)

variable {j s C p}

theorem dp_hs {n : ℕ} (x : Instance n) (hn : 2 ≤ n)
    (hs : 2 ^ (100 * j) ≤ n → x.bits ≤ 2 ^ (n / 2 ^ 20) →
      ∀ ρ (m : St), m.reg 0 = 0 → m.reg 1 = 1 → m.reg 2000 = n → m.reg 2005 = x.t →
        (∀ k < n, m.arr 2200 k = dpaN x k) → m.pos = 0 →
        Hl (brE (wordLength n x.bits) (brMi x) ρ) s m (runP (p n x) ρ 0).1 (C n))
    (ρ : ℕ → BitVec (wordLength n x.bits)) (τ m : St) (hp : BrPost x 2200 (brσ (brMi x)) τ) (hag : Agree m τ)
    (m0 : m.reg 0 = 0) (m1 : m.reg 1 = 1) :
    (2 ^ (100 * j) ≤ n ∧ x.bits ≤ 2 ^ (n / 2 ^ 20) →
      Hl (brE (wordLength n x.bits) (brMi x) ρ) (dpS j s) m (runP (p n x) ρ 0).1
        (14 * n + 202 * j + 400 + (C n + 2))) ∧
    (¬ (2 ^ (100 * j) ≤ n ∧ x.bits ≤ 2 ^ (n / 2 ^ 20)) →
      ∃ v : Bool, (v = true ↔ x.yes) ∧ Hl (brE (wordLength n x.bits) (brMi x) ρ) (dpS j s) m v
        (14 * n + 202 * j + 400 + (11 * n + 7 + tmFB n + 2))) := by
  obtain ⟨rn, rt, ra, rp⟩ := dp_post x hn τ m hp hag
  obtain ⟨w7, wn, wA, wt, wa, wsum⟩ := dp_words x hn
  have hES : bB ≤ (brE (wordLength n x.bits) (brMi x) ρ).S := by show bB ≤ brS; rw [brS_eq, bB_eq]; omega
  have hEA : 2300 ≤ (brE (wordLength n x.bits) (brMi x) ρ).A := by show 2300 ≤ brA; rw [brA_eq]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · exact dp_main (E := brE (wordLength n x.bits) (brMi x) ρ) j br_tlay hEA hES m n x.t (dpaN x) m0 m1 rn rt ra
      w7 wn wA wt wa ((dp_cond x j).mpr hc) s _ (C n)
      (fun m' a0 a1 an a5 aa ap => hs hc.1 hc.2 ρ m' a0 a1 an a5 aa (by rw [ap, rp]))
  · obtain ⟨v, hl, hv, -⟩ := dp_fall (E := brE (wordLength n x.bits) (brMi x) ρ) j br_tlay hEA hES m n x.t
      (dpaN x) m0 m1 rn rt ra w7 wn wA wt wa wsum (fun h => hc ((dp_cond x j).mp h)) s
    rw [dp_yes] at hv
    exact ⟨v, hv, hl⟩

end

theorem dp_poly (c : ℕ) : ∃ N, ∀ n ≥ N, n ^ c ≤ 2 ^ (n / 2 ^ 20) := by
  have h := tm_pow_ev c (ε := 1 / 2 ^ 21) (by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp h
  refine ⟨max N0 (2 ^ 21), fun n hn => ?_⟩
  have h1 := hN0 n (le_of_max_le_left hn)
  have hn21 : 2 ^ 21 ≤ n := le_of_max_le_right hn
  set q := n / 2 ^ 20 with hq
  have hq1 : n ≤ 2 ^ 20 * (q + 1) := by rw [hq]; omega
  have hq2 : 1 ≤ q := by rw [hq]; omega
  have r1 : (n : ℝ) ≤ 2 ^ 20 * ((q : ℝ) + 1) := by exact_mod_cast hq1
  have r2 : (1 : ℝ) ≤ q := by exact_mod_cast hq2
  have h2 : (1 / 2 ^ 21 : ℝ) * n ≤ (q : ℝ) := by
    have : (1 / 2 ^ 21 : ℝ) * n ≤ (1 / 2 ^ 21) * (2 ^ 20 * ((q : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left r1 (by positivity)
    linarith
  have h3 : (2 : ℝ) ^ ((1 / 2 ^ 21 : ℝ) * n) ≤ (2 : ℝ) ^ ((q : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  rw [Real.rpow_natCast] at h3
  exact_mod_cast h1.trans h3

theorem tmFB_mono {n N : ℕ} (h : n ≤ N) : tmFB n ≤ tmFB N := by
  unfold tmFB
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h) (by omega)) 10

theorem dp_wf (j : ℕ) {s : Stmt} {n : ℕ} (x : Instance n) (ρ : ℕ → BitVec (wordLength n x.bits))
    (hwf : WF (brE (wordLength n x.bits) (brMi x) ρ) s) : WF (brE (wordLength n x.bits) (brMi x) ρ) (dpS j s) :=
  dpS_wf j br_tlay (by show 2300 ≤ brA; rw [brA_eq]) (by show bB ≤ brS; rw [brS_eq, bB_eq]; omega) hwf

open Classical in
/-- **The final theorem from its three inputs.** -/
theorem final_of (j : ℕ) (s : Stmt) (C : ℕ → ℕ)
    (p : ∀ (n : ℕ) (x : Instance n), Prog (BitVec (wordLength n x.bits)) Bool) (α : ℚ)
    (hwf : ∀ (n : ℕ) (x : Instance n) ρ, WF (brE (wordLength n x.bits) (brMi x) ρ) s)
    (hs : ∀ (n : ℕ) (x : Instance n), 2 ^ (100 * j) ≤ n → x.bits ≤ 2 ^ (n / 2 ^ 20) →
      ∀ ρ (m : St), m.reg 0 = 0 → m.reg 1 = 1 → m.reg 2000 = n → m.reg 2005 = x.t →
        (∀ k < n, m.arr 2200 k = dpaN x k) → m.pos = 0 →
        Hl (brE (wordLength n x.bits) (brMi x) ρ) s m (runP (p n x) ρ 0).1 (C n))
    (herr : ∀ (n : ℕ) (x : Instance n), 2 ^ (100 * j) ≤ n → x.bits ≤ 2 ^ (n / 2 ^ 20) →
      E (p n x) (fun v => if (v = true ↔ x.yes) then 0 else 1) ≤ 1 / 3)
    (hbig : ∀ D, BigO (fun n => D * (n + 1) + (if n < 2 ^ (100 * j) then tmFB n else C n)) α) :
    SolvedInTime α := by
  classical
  have haIn : 2200 < brA := by rw [brA_eq]; norm_num
  refine ⟨brProg 2200 (dpS j s), fun n x hn => ?_, fun c => ?_⟩
  · by_cases hc : 2 ^ (100 * j) ≤ n ∧ x.bits ≤ 2 ^ (n / 2 ^ 20)
    · exact br_main_correct x hn 2200 haIn (dpS j s) (p n x) _ (fun ρ => dp_wf j x ρ (hwf n x ρ))
        (fun ρ τ m hp hag m0 m1 => (dp_hs x hn (hs n x) ρ τ m hp hag m0 m1).1 hc) (herr n x hc.1 hc.2)
    · refine br_main_correct x hn 2200 haIn (dpS j s) (.ret (decide x.yes))
        (14 * n + 202 * j + 400 + (11 * n + 7 + tmFB n + 2)) (fun ρ => dp_wf j x ρ (hwf n x ρ))
        (fun ρ τ m hp hag m0 m1 => ?_) ?_
      · obtain ⟨v, hv, hl⟩ := (dp_hs x hn (hs n x) ρ τ m hp hag m0 m1).2 hc
        have e : v = decide x.yes := by cases v <;> simp_all
        rw [runP_ret, ← e]; exact hl
      · rw [E_ret]; simp
  · obtain ⟨N, hN⟩ := dp_poly c
    obtain ⟨D, hD⟩ : ∃ D, D = brPL + cc brS + 30 + 202 * j + 600 + tmFB N + 50 := ⟨_, rfl⟩
    refine ⟨fun n => D * (n + 1) + (if n < 2 ^ (100 * j) then tmFB n else C n), hbig D,
      fun n x hn hb ρ => ?_⟩
    have hD1 : D * (n + 1) = D + D * n := by ring
    have hD2 : 50 * n ≤ D * n := Nat.mul_le_mul_right n (by omega)
    by_cases hc : 2 ^ (100 * j) ≤ n ∧ x.bits ≤ 2 ^ (n / 2 ^ 20)
    · have key := br_main x hn ρ 2200 haIn (dpS j s) (dp_wf j x ρ (hwf n x ρ)) _ _
        (fun τ m hp hag m0 m1 => (dp_hs x hn (hs n x) ρ τ m hp hag m0 m1).1 hc)
        (D * (n + 1) + (if n < 2 ^ (100 * j) then tmFB n else C n)) (by
          rw [if_neg (by omega), brT]
          generalize brPL = a1 at hD ⊢
          generalize cc brS = a2 at hD ⊢
          generalize D * n = q at hD1 hD2 ⊢
          omega)
      simp only [key, Option.isSome_some]
    · have key := br_main x hn ρ 2200 haIn (dpS j s) (dp_wf j x ρ (hwf n x ρ)) (decide x.yes) _
        (fun τ m hp hag m0 m1 => by
          obtain ⟨v, hv, hl⟩ := (dp_hs x hn (hs n x) ρ τ m hp hag m0 m1).2 hc
          have e : v = decide x.yes := by
            cases v
            · simp only [Bool.false_eq_true, false_iff] at hv; simp [hv]
            · simp only [true_iff] at hv; simp [hv]
          rw [← e]; exact hl)
        (D * (n + 1) + (if n < 2 ^ (100 * j) then tmFB n else C n)) (by
          rw [brT]
          by_cases hs0 : n < 2 ^ (100 * j)
          · rw [if_pos hs0]
            generalize brPL = a1 at hD ⊢
            generalize cc brS = a2 at hD ⊢
            generalize D * n = q at hD1 hD2 ⊢
            omega
          · rw [if_neg hs0]
            have hnN : n < N := by
              by_contra hge
              exact hc ⟨by omega, le_trans hb (hN n (by omega))⟩
            have := tmFB_mono hnN.le
            generalize brPL = a1 at hD ⊢
            generalize cc brS = a2 at hD ⊢
            generalize D * n = q at hD1 hD2 ⊢
            generalize tmFB n = f1 at this ⊢
            generalize tmFB N = f2 at this hD ⊢
            omega)
      simp only [key, Option.isSome_some]

theorem BigO_mono' {f g : ℕ → ℕ} {α : ℚ} (h : ∀ n, f n ≤ g n) (hg : BigO g α) : BigO f α := by
  obtain ⟨K, hK⟩ := hg
  exact ⟨K, fun n hn => le_trans (Nat.pow_le_pow_left (h n) _) (hK n hn)⟩

/-- `er_main`'s error indicator is the statement's. -/
theorem dp_wrong {n : ℕ} (x : Instance n) (v : Bool) :
    wrongInd (fun i : Fin n => ((dpaN x i : ℕ) : ℤ)) (x.t : ℤ) v =
      (open Classical in if (v = true ↔ x.yes) then 0 else 1) := by
  have h : (∃ I : Finset (Fin n), ∑ i ∈ I, ((dpaN x i : ℕ) : ℤ) = (x.t : ℤ)) ↔ x.yes := by
    rw [← dp_yes, ← bf_exists_yes, bf_exists_finset]
    constructor <;> rintro ⟨I, hI⟩ <;> exact ⟨I, by exact_mod_cast hI⟩
  unfold wrongInd
  by_cases hv : (v = true ↔ x.yes)
  · rw [if_pos (hv.trans h.symm), if_pos hv]
  · rw [if_neg (fun h' => hv (h'.trans h)), if_neg hv]

open Classical in
/-- **`SolvedInTime α` from the three inputs of the main branch**: the main command `s` halts with the
value of `Pm n x` within `Ci n + tmMainG tmTgNk nkR0 n` steps for `2^100 ≤ n` (the shape of `mb_mainE`), its
error is at most `1/3` for large `n` and `x.bits ≤ 2^(n/2^20)` (the shape of `er_main`, see `dp_wrong`), and the
init cost has rate `0.4999`. The exponent `α` is strictly above `tmAC + e45`. -/
theorem solved_of {α : ℚ} (s : Stmt) (Ci : ℕ → ℕ)
    (Pm : ∀ (n : ℕ) (x : Instance n), Prog (BitVec (wordLength n x.bits)) Bool)
    (hwf : ∀ (n : ℕ) (x : Instance n) ρ, WF (brE (wordLength n x.bits) (brMi x) ρ) s)
    (hmain : ∀ (n : ℕ) (x : Instance n), 2 ^ 100 ≤ n →
      ∀ ρ (m : St), m.reg 0 = 0 → m.reg 1 = 1 → m.reg 2000 = n → m.reg 2005 = x.t →
        (∀ k < n, m.arr 2200 k = dpaN x k) → m.pos = 0 →
        Hl (brE (wordLength n x.bits) (brMi x) ρ) s m (runP (Pm n x) ρ 0).1 (Ci n + tmMainG tmTgNk nkR0 n))
    (herr : ∃ N1, ∀ n ≥ N1, ∀ (x : Instance n), x.bits ≤ 2 ^ (n / 2 ^ 20) →
      E (Pm n x) (wrongInd (fun i : Fin n => ((dpaN x i : ℕ) : ℤ)) (x.t : ℤ)) ≤ 1 / 3)
    (hCi : tmN Ci (4999 / 10000)) (hα : tmAC + e45 < (α : ℝ)) :
    SolvedInTime α := by
  obtain ⟨N1, hN1⟩ := herr
  have hj1 : N1 ≤ 2 ^ (100 * (N1 + 1)) :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hj2 : 2 ^ 100 ≤ 2 ^ (100 * (N1 + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine final_of (N1 + 1) s (fun n => Ci n + tmMainG tmTgNk nkR0 n) Pm _ hwf
    (fun n x hn _ => hmain n x (le_trans hj2 hn)) (fun n x hn hb => ?_) (fun D => ?_)
  · have := hN1 n (le_trans hj1 hn) x hb
    have e : wrongInd (fun i : Fin n => ((dpaN x i : ℕ) : ℤ)) (x.t : ℤ) =
        fun v => if (v = true ↔ x.yes) then 0 else 1 := funext (dp_wrong x)
    rw [e] at this; exact this
  · have hCi' : tmN (fun n => Ci n + D * n) (4999 / 10000) :=
      tmN_le (by norm_num) (tmN_add hCi (tmN_mul (tmN_c D) tmN_id))
    refine BigO_mono' (fun n => ?_) (tm_bigO_nk D (2 ^ (100 * (N1 + 1))) _ hCi' hα)
    unfold tmTG
    simp only []
    have hD1 : D * (n + 1) = D + D * n := by ring
    split_ifs <;> omega

end SS.Fast.Impl.HL
