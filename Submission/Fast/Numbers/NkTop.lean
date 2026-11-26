import Submission.Fast.Numbers.NkAl

/-!
# The setup-stage side conditions: `SuNP` and `sp_main` at `par n`

`nkK n b` is the full parameter record. `nk_SuNP` builds `SuNP` from the layout of `e`, the bound on the
noise registers `E.ρ`, and the field `v_Z` (the decoder range, handled elsewhere). `nk_sp_plain` gives the
numeric hypotheses of `sp_main`.
-/

open Finset SS.Fast.Checksum SS.Fast.Impl.HL SS.Fast.Det SS.Prob.Prog

namespace SS.Fast.Numbers

def nkFmax (n : ℕ) : ℕ := (par n).Ntr * (par n).cap
def nkW2 (n b : ℕ) : ℕ := 2 ^ ((par n).L' + (par n).k') + n * ((n * (par n).Nv + 1) * 2 ^ b)
def nkR (n : ℕ) : ℕ := 2 ^ (((par n).L' + (par n).k') / 2 + 1)
def nkR0 (n : ℕ) : ℕ := 2 ^ (((par n).L0 + (par n).k0) / 2 + 1)

/-- The parameter record of the main algorithm. -/
def nkKW (n W2 : ℕ) : SuK :=
  spK (par n) (nkF n) (nkL n) n (nkLc n) (nkHB n) (2 * n) W2 n (nkR n) (nkFmax n)

/-- The parameter record with the window `W2 = nkW2 n b`. -/
def nkK (n b : ℕ) : SuK := nkKW n (nkW2 n b)

theorem nk_RB (x : ℕ) : 2 ^ x < (2 ^ (x / 2 + 1) + 2) * (2 ^ (x / 2 + 1) + 2) ∧
    (2 ^ (x / 2 + 1) + 2) * (2 ^ (x / 2 + 1) + 2) ≤ 2 ^ (x + 4) := by
  have h1 : 2 ^ x < 2 ^ (x / 2 + 1) * 2 ^ (x / 2 + 1) := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (x / 2 + 1) * 2 ^ (x / 2 + 1) ≤ 2 ^ (x + 2) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ≤ 2 ^ (x / 2 + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨lt_of_lt_of_le h1 (by nlinarith), ?_⟩
  have : 2 ^ (x + 4) = 4 * 2 ^ (x + 2) := by rw [show x + 4 = x + 2 + 2 by omega, pow_add]; ring
  rw [this]; nlinarith

theorem nk_two {x : ℕ} (hx : 1 ≤ x) : 2 ^ x + 2 ≤ 2 ^ (x + 1) := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hx
  rw [pow_succ]; norm_num at this; omega

theorem nk_dcF {x g : ℕ} (hx : x ≤ 2 ^ g) : dcF x ≤ 2 * g + 16 := by
  unfold dcF «dK»
  have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  have h2 : x + 2 < 2 ^ (g + 2) := by rw [pow_add]; omega
  have := Nat.log_lt_of_lt_pow (by omega) h2
  omega

section
variable {n : ℕ}

theorem nk_Fmax (hn : 2 ^ 100 ≤ n) : nkFmax n ≤ 2 ^ (n / 1000 + (4999 * n / 10000 + 1)) :=
  nk_mul (nk_Ntr n hn) (nk_cap_le n)

theorem nk_nFmax (hn : 2 ^ 100 ≤ n) : n * nkFmax n ≤ 2 ^ (n / 500 + 4999 * n / 10000 + 2) := by
  have := nk_logn n hn
  exact nk_mono (nk_mul (nk_log n) (nk_Fmax hn)) (by omega)

theorem nk_W2 (hn : 2 ^ 100 ≤ n) (b : ℕ) : nkW2 n b ≤ 2 ^ (n / 500 + b + 2) := by
  have hlog := nk_logn n hn
  have hLk := nk_Lk n hn
  have h2 : 2 ^ ((par n).L' + (par n).k') ≤ 2 ^ (n / 500 + b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : n * ((n * (par n).Nv + 1) * 2 ^ b) ≤ 2 ^ (n / 500 + b + 1) :=
    nk_mono (nk_mul (nk_log n) (nk_Cw n hn b)) (by omega)
  unfold nkW2; exact nk_add h2 h3

theorem nk_WW (hn : 2 ^ 100 ≤ n) (b : ℕ) {P W2 : ℕ} (hP : P ∈ primeSet (par n).L0 (par n).k0)
    (hW2 : W2 ≤ 2 ^ (n / 500 + b + 2)) :
    P * (2 * n) + W2 ≤ 2 ^ (5004 * n / 10000 + n / 500 + b + 6) := by
  have hPb := nk_P n hn hP
  have hlog := nk_logn n hn
  have h1 : P * (2 * n) ≤ 2 ^ (5004 * n / 10000 + n / 500 + b + 4) :=
    nk_mono (nk_mul hPb (show 2 * n ≤ 2 ^ (Nat.log2 n + 2) by rw [pow_succ]; have := nk_log n; omega)) (by omega)
  have h2 : W2 ≤ 2 ^ (5004 * n / 10000 + n / 500 + b + 4) := nk_mono hW2 (by omega)
  rw [show 5004 * n / 10000 + n / 500 + b + 6 = (5004 * n / 10000 + n / 500 + b + 4) + 2 by omega, pow_add _ _ 2]
  omega

theorem nk_W (hn : 2 ^ 100 ≤ n) (b : ℕ) {P : ℕ} (hP : P ∈ primeSet (par n).L0 (par n).k0) :
    P * (2 * n) + nkW2 n b ≤ 2 ^ (5004 * n / 10000 + n / 500 + b + 6) := by
  have hlog := nk_logn n hn
  have hPb := nk_P n hn hP
  have hLk := nk_Lk n hn
  have hn2 := nk_log n
  set e := 5004 * n / 10000 + n / 500 + b + 4
  have h1 : P * (2 * n) ≤ 2 ^ e :=
    nk_mono (nk_mul hPb (show 2 * n ≤ 2 ^ (Nat.log2 n + 2) by rw [pow_succ]; omega)) (by omega)
  have h2 : 2 ^ ((par n).L' + (par n).k') ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : n * ((n * (par n).Nv + 1) * 2 ^ b) ≤ 2 ^ e := nk_mono (nk_mul hn2 (nk_Cw n hn b)) (by omega)
  unfold nkW2
  rw [show 5004 * n / 10000 + n / 500 + b + 6 = e + 2 by omega, pow_add 2 e 2]; omega

variable (n)

theorem nk_SuNPW (hn : 2 ^ 100 ≤ n) (b W2 : ℕ) (hW2 : W2 ≤ 2 ^ (n / 500 + b + 2)) (E : Impl.Env) (hw : 4 * n + 4 * b + 4 ≤ E.w) (hA1 : 1 ≤ E.A)
    (hA : E.A ≤ 2 ^ 12) {P : ℕ} [NeZero P] (hP : P ∈ primeSet (par n).L0 (par n).k0)
    (e : Fin n ≃ Co (par n).q (par n).d (par n).s)
    (hlay : ∀ (j : Fin (par n).q) (i : Fin (par n).d), (e.symm (.inl (j, i))).val = j.val * (par n).d + i.val)
    (c : Fin n → ℤ) (hρ : ∀ p, E.ρ p < 2 ^ E.w)
    (hvZ : ∀ (ρ' : ZMod P) (ρw' : ℕ → BitVec E.w) (p : ℕ) (φ : Co (par n).q (par n).d (par n).s → ZMod P) (z : ℂ),
      (runP (chkRun (w := E.w) e c (nkKW n W2).K (nkKW n W2).N (nkKW n W2).MM (nkKW n W2).CL (nkKW n W2).CD
        (outF e (nkKW n W2).F (nkKW n W2).L (nkKW n W2).N (nkKW n W2).MM ρ' c)) ρw' p).1 = some (φ, z) →
      ∀ Z : ℤ × ℤ, z = scl n P * toC (nkKW n W2).F Z →
        (|Z.1| + |Z.2| + ((n * (nkKW n W2).Fmax : ℕ) : ℤ) + 1) * 2 ^ (n + dcF (n * (nkKW n W2).Fmax) + 2) <
          2 ^ (E.w - 2)) :
    SuNP E P e (nkKW n W2) c := by
  have hw' : 4 * n + 4 ≤ E.w := by omega
  have hG := nk_GH hn E hw' hA1 hA hP e hlay
  have hG2 := nk_GH2 hn E hw' hP
  have hlog := nk_logn n hn
  have hnn := nk_self n
  have hLk := nk_Lk n hn
  have hPb := nk_P n hn hP
  have hNt := nk_Ntr n hn
  have hF := nk_Fmax hn
  have hnF := nk_nFmax hn
  have hdc := nk_dcF hnF
  have hRB := nk_RB ((par n).L' + (par n).k')
  have hh : (par n).h + 1 ≤ 2 ^ n := le_trans (by rw [par_h]; omega) hnn
  refine ⟨hG, hG2, by omega, ?mn, ?Kw, hρ, ?hw, ?Lcw, ?bh, ?bhw, ?L1, ?Lk, ?Lkw, ?Bw, ?Rw, ?RBx, ?Nw, ?capF,
    ?nP, ?nF, ?AM, ?vw, ?vAw, ?vPw, hvZ, ?sWw⟩ <;>
    try simp only [nkKW, spK]
  case mn => rw [par_m]; omega
  case Kw => rw [par_Ka, sq]; exact nk_pw (nk_mono (nk_mul hnn hnn) (le_refl (n + n))) (by omega)
  case hw => exact nk_pw hh (by omega)
  case Lcw => exact nk_pw hnn (by omega)
  case bh => have := bitsFor_le (show 1 ≤ n by omega) hh; omega
  case bhw => have := bitsFor_le (show 1 ≤ n by omega) hh; omega
  case L1 => rw [par_Lp]; omega
  case Lk => omega
  case Lkw => omega
  case Bw =>
    have h1 : 1 ≤ (par n).L' + (par n).k' := by rw [par_kp]; omega
    exact nk_pw (nk_two h1) (by omega)
  case Rw =>
    have h1 : (par n).L' + (par n).k' + 4 < E.w := by omega
    exact nk_pw hRB.2 h1
  case RBx => exact hRB.1
  case Nw => exact nk_pw hNt (by omega)
  case capF => unfold nkFmax; exact le_rfl
  case nP => exact nk_pw (nk_mul hnn hPb) (by omega)
  case nF => exact nk_pw hnF (by omega)
  case AM => exact nk_pwA hA (nk_succ hnF) (by omega)
  case vw => omega
  case vAw =>
    have : 4 * (n * nkFmax n) + n + dcF (n * nkFmax n) + 4 ≤ 2 ^ (3 * n + 1) := by
      have h1 : n + dcF (n * nkFmax n) + 4 ≤ 2 ^ (3 * n) :=
        le_trans (show n + dcF (n * nkFmax n) + 4 ≤ 3 * n by omega) (nk_self _)
      have h2 : 4 * (n * nkFmax n) ≤ 2 ^ (3 * n) :=
        nk_mono (show 4 * (n * nkFmax n) ≤ 2 ^ (2 + (n / 500 + 4999 * n / 10000 + 2)) from
          nk_mul (by norm_num) hnF) (by omega)
      have := nk_add h1 h2; omega
    exact nk_pwA hA this (by omega)
  case vPw =>
    exact nk_pw2 (nk_mul hPb (le_refl (2 ^ (nkF n + dcF (n * nkFmax n))))) (by unfold nkF; omega)
  case sWw => exact nk_pw (nk_WW hn b hP hW2) (by omega)

theorem nk_SuNP (hn : 2 ^ 100 ≤ n) (b : ℕ) (E : Impl.Env) (hw : 4 * n + 4 * b + 4 ≤ E.w) (hA1 : 1 ≤ E.A)
    (hA : E.A ≤ 2 ^ 12) {P : ℕ} [NeZero P] (hP : P ∈ primeSet (par n).L0 (par n).k0)
    (e : Fin n ≃ Co (par n).q (par n).d (par n).s)
    (hlay : ∀ (j : Fin (par n).q) (i : Fin (par n).d), (e.symm (.inl (j, i))).val = j.val * (par n).d + i.val)
    (c : Fin n → ℤ) (hρ : ∀ p, E.ρ p < 2 ^ E.w)
    (hvZ : ∀ (ρ' : ZMod P) (ρw' : ℕ → BitVec E.w) (p : ℕ) (φ : Co (par n).q (par n).d (par n).s → ZMod P) (z : ℂ),
      (runP (chkRun (w := E.w) e c (nkK n b).K (nkK n b).N (nkK n b).MM (nkK n b).CL (nkK n b).CD
        (outF e (nkK n b).F (nkK n b).L (nkK n b).N (nkK n b).MM ρ' c)) ρw' p).1 = some (φ, z) →
      ∀ Z : ℤ × ℤ, z = scl n P * toC (nkK n b).F Z →
        (|Z.1| + |Z.2| + ((n * (nkK n b).Fmax : ℕ) : ℤ) + 1) * 2 ^ (n + dcF (n * (nkK n b).Fmax) + 2) <
          2 ^ (E.w - 2)) :
    SuNP E P e (nkK n b) c :=
  nk_SuNPW n hn b (nkW2 n b) (nk_W2 hn b) E hw hA1 hA hP e hlay c hρ hvZ

/-- The numeric hypotheses of `sp_main` at `par n`, with `M = n 2^b`, `R = nkR0 n`, inputs below `2^b`. -/
theorem nk_sp_plain (hn : 2 ^ 100 ≤ n) (b : ℕ) {w A : ℕ} (hw : 4 * n + 4 * b + 4 ≤ w) (hA : A ≤ 2 ^ 12)
    (cs : ℕ) (hcs : cs ≤ (n * (par n).Nv + 1) * (2 ^ b - 1)) (aN : ℕ → ℕ) (haN : ∀ i < n, aN i < 2 ^ b) :
    cs + n * (par n).Nv < 2 ^ w ∧ (∀ i < n, (n * (par n).Nv + 1) * aN i + (par n).Nv < 2 ^ w) ∧
    2 * n < 2 ^ w ∧ nkW2 n b < 2 ^ w ∧ ∑ j ∈ range n, aN j < n * 2 ^ b ∧ 2 * (n * 2 ^ b) < 2 ^ w ∧
    2 * (par n).cap0 + 2 < 2 ^ w ∧ A * (2 * (par n).cap0 + 2) ≤ 2 ^ (w - 1) ∧ A * (n + 1) ≤ 2 ^ (w - 1) ∧
    (par n).Kp < 2 ^ w ∧ 4 * n + 4 < 2 ^ w ∧ (par n).Kv < 2 ^ w ∧ (par n).Nv + 1 < 2 ^ w ∧
    2 ^ (par n).Lv < 2 ^ w ∧ 1 ≤ w ∧ n * (par n).Nv + 1 < 2 ^ w ∧ (par n).K0 < 2 ^ w ∧
    2 ^ ((par n).L0 + (par n).k0) + 2 < 2 ^ w ∧ (nkR0 n + 2) * (nkR0 n + 2) < 2 ^ w ∧
    2 ^ ((par n).L0 + (par n).k0) < (nkR0 n + 2) * (nkR0 n + 2) := by
  have hlog := nk_logn n hn
  have hnn := nk_self n
  have hCw := nk_Cw n hn b
  have hn2 := nk_log n
  have hb1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hNv : (par n).Nv = 30 * n := par_Nv n
  have hNv2 : n * (par n).Nv + 1 ≤ 2 ^ (n / 1000) := by
    have := nk_Cw n hn 0; simpa using this
  have hNvn : (par n).Nv ≤ n * (par n).Nv + 1 := by rw [hNv]; nlinarith
  have hcv : ∀ x, x < 2 ^ b → (n * (par n).Nv + 1) * x + (par n).Nv ≤ 2 ^ (n / 1000 + b) := by
    intro x hx
    have : (n * (par n).Nv + 1) * x ≤ (n * (par n).Nv + 1) * (2 ^ b - 1) := Nat.mul_le_mul_left _ (by omega)
    have e1 : (n * (par n).Nv + 1) * (2 ^ b - 1) + (n * (par n).Nv + 1) = (n * (par n).Nv + 1) * 2 ^ b := by
      rw [Nat.mul_sub, mul_one]; have : n * (par n).Nv + 1 ≤ (n * (par n).Nv + 1) * 2 ^ b :=
        Nat.le_mul_of_pos_right _ (by positivity)
      omega
    omega
  have hRB := nk_RB ((par n).L0 + (par n).k0)
  have hL0 : (par n).L0 + (par n).k0 ≤ 5004 * n / 10000 := by
    rw [par_L0, par_k0]; omega
  have hW2 := nk_W2 hn b
  have hcap0 : (par n).cap0 ≤ 2 ^ n := by rw [par_cap0]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLv : (par n).Lv ≤ n := by
    rw [par_Lv]
    have hX : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have hY : 2 ^ (Nat.log2 n + 1) * 32 ≤ 2 ^ n := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : Nat.log2 (30 * n) < n := (Nat.log2_lt (by omega)).mpr (by omega)
    omega
  have c1 : cs + n * (par n).Nv < 2 ^ w := by
    have h2 : (n * (par n).Nv + 1) * (2 ^ b - 1) + (par n).Nv ≤ 2 ^ (n / 1000 + b) := by
      have := hcv (2 ^ b - 1) (by omega); simpa using this
    have h3 : n * (par n).Nv ≤ 2 ^ (n / 1000 + b) := le_trans (by omega) (nk_mono hNv2 (by omega))
    have h4 : cs + n * (par n).Nv ≤ 2 ^ (n / 1000 + b + 1) := nk_add (by omega) h3
    exact nk_pw h4 (by omega)
  have c2 : ∀ i < n, (n * (par n).Nv + 1) * aN i + (par n).Nv < 2 ^ w := fun i hi => by
    have h := hcv _ (haN i hi)
    have e1 : n / 1000 + b < w := by omega
    exact nk_pw h e1
  have c3 : 2 * n < 2 ^ w := by
    have h : 2 * n ≤ 2 ^ (2 * n) := nk_self _
    have e1 : 2 * n < w := by omega
    exact nk_pw h e1
  have c4 : nkW2 n b < 2 ^ w := by
    have e1 : n / 500 + b + 2 < w := by omega
    exact nk_pw hW2 e1
  have c5 : ∑ j ∈ range n, aN j < n * 2 ^ b := by
    have h0 : 0 < n := by omega
    calc ∑ j ∈ range n, aN j ≤ ∑ _j ∈ range n, (2 ^ b - 1) := sum_le_sum fun j hj => by
          have := haN j (mem_range.mp hj); omega
      _ = n * (2 ^ b - 1) := by simp
      _ < n * 2 ^ b := Nat.mul_lt_mul_of_pos_left (by omega) h0
  have c6 : 2 * (n * 2 ^ b) < 2 ^ w := by
    have h : 2 * (n * 2 ^ b) ≤ 2 ^ (1 + ((Nat.log2 n + 1) + b)) := nk_mul (by norm_num) (nk_mul hn2 (le_refl _))
    have e1 : 1 + ((Nat.log2 n + 1) + b) < w := by omega
    exact nk_pw h e1
  have hc0 : 2 * (par n).cap0 + 2 ≤ 2 ^ (n + 2) := by
    rw [pow_add]; have := Nat.one_le_two_pow (n := n); omega
  have c7 : 2 * (par n).cap0 + 2 < 2 ^ w := nk_pw hc0 (by omega)
  have c8 : A * (2 * (par n).cap0 + 2) ≤ 2 ^ (w - 1) := nk_pwA hA hc0 (by omega)
  have c9 : A * (n + 1) ≤ 2 ^ (w - 1) := nk_pwA hA (nk_succ hnn) (by omega)
  have hnw : n < 2 ^ w := nk_pw hnn (by omega)
  have c10 : (par n).Kp < 2 ^ w := by rw [par_Kp]; exact hnw
  have c11 : 4 * n + 4 < 2 ^ w := by
    have h : 4 * n + 4 ≤ 2 ^ (3 + (Nat.log2 n + 1)) := by
      rw [pow_add]; exact le_trans (show 4 * n + 4 ≤ 2 ^ 3 * n by norm_num; omega) (Nat.mul_le_mul_left _ hn2)
    exact nk_pw h (by omega)
  have c12 : (par n).Kv < 2 ^ w := by rw [par_Kv]; exact hnw
  have c13 : (par n).Nv + 1 < 2 ^ w := by
    have : (par n).Nv ≤ n * (par n).Nv := Nat.le_mul_of_pos_left _ (by omega)
    exact nk_pw (le_trans (show (par n).Nv + 1 ≤ n * (par n).Nv + 1 by omega) hNv2) (by omega)
  have c14 : 2 ^ (par n).Lv < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have c15 : n * (par n).Nv + 1 < 2 ^ w := nk_pw hNv2 (by omega)
  have c16 : (par n).K0 < 2 ^ w := by
    rw [par_K0, sq]; exact nk_pw (nk_mul hnn hnn) (by omega)
  have hL1 : 1 ≤ (par n).L0 + (par n).k0 := by rw [par_k0]; omega
  have c17 : 2 ^ ((par n).L0 + (par n).k0) + 2 < 2 ^ w := nk_pw (nk_two hL1) (by omega)
  have c18 : (nkR0 n + 2) * (nkR0 n + 2) < 2 ^ w := by
    unfold nkR0; exact nk_pw hRB.2 (by omega)
  have c19 : 2 ^ ((par n).L0 + (par n).k0) < (nkR0 n + 2) * (nkR0 n + 2) := by unfold nkR0; exact hRB.1
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, by omega, c15, c16, c17, c18, c19⟩

/-- The hypotheses of `bf_den` (the exact fallback), for every `n ≥ 2` and inputs below `2^b`. -/
theorem nk_bf (hn : 2 ≤ n) (b : ℕ) {w A : ℕ} (hw : 4 * n + 4 * b + 7 ≤ w) (hA : A ≤ 2 ^ 12)
    (a : ℕ → ℕ) (ha : ∀ i < n, a i < 2 ^ b) (t : ℕ) (ht : t < 2 ^ b) :
    1 ≤ w ∧ n < w ∧ A * n ≤ 2 ^ (w - 1) ∧ t < 2 ^ w ∧ ∑ i ∈ range n, a i < 2 ^ w := by
  have hnn := nk_self n
  have hs : ∑ i ∈ range n, a i ≤ n * 2 ^ b := by
    calc ∑ i ∈ range n, a i ≤ ∑ _i ∈ range n, 2 ^ b := sum_le_sum fun i hi => (ha i (mem_range.mp hi)).le
      _ = n * 2 ^ b := by simp
  refine ⟨by omega, by omega, nk_pwA hA hnn (by omega),
    lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega)), ?_⟩
  exact nk_pw (le_trans hs (nk_mul hnn (le_refl _))) (by omega)

theorem nk_hL0 : 2 ≤ (par n).L0 ∨ n < 4 := by rw [par_L0]; omega
theorem nk_hNc : 0 < (par n).Nc := by rw [par_Nc]; positivity
theorem nk_hMM1 : 0 < (par n).MM := by rw [par_MM]; positivity

end

end SS.Fast.Numbers
