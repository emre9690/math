import Submission.Fast.Numbers.NkTop
import Submission.Fast.HL.SuZ
import Submission.Fast.HL.IniMain

/-!
# Main branch, numerics

`mb_e n`: the coordinate layout `Fin n ≃ Co q d s` with block coordinate `(j, i) ↦ j d + i` (`mb_lay`).
`mb_vZ`: the field `v_Z` of `SuNP` at `nkKW n W2`, from `sz_vZ` with the match bound `∏ Rz · Hc · Bz`
(`mb_hMx`) and the word-size check `mb_hZw` (it needs only `4n + 7 ≤ w`).
-/

open Finset SS.Fast.Checksum SS.Fast.Det SS.Fast.Impl.HL SS.Prob.Prog

namespace SS.Fast.Numbers

/-! ## The layout -/

theorem mb_nqds (n : ℕ) : (par n).q * (par n).d + (par n).s = n := by
  rw [mul_comm]; simp only [par_q, par_d, par_s]; exact Nat.div_add_mod _ _

/-- The coordinate layout: block `j`, position `i` is index `j d + i`; the rest are the tail. -/
def mb_e (n : ℕ) : Fin n ≃ Co (par n).q (par n).d (par n).s :=
  (finCongr (mb_nqds n).symm).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))

theorem mb_lay (n : ℕ) (j : Fin (par n).q) (i : Fin (par n).d) :
    ((mb_e n).symm (.inl (j, i))).val = j.val * (par n).d + i.val := by
  simp only [mb_e, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.symm_symm, finSumFinEquiv_apply_left, finCongr_symm, finCongr_apply, Fin.val_cast,
    Fin.val_castAdd, finProdFinEquiv_apply_val]
  ring

/-! ## The match count -/

section
variable {q d : ℕ} (s : ℕ)

theorem mb_α_le (pt : Pat q d) : αq s pt ≤ 1 := by
  unfold αq; split_ifs with h
  · exact le_rfl
  · push_neg at h
    have h0 : (0 : ℚ) ≤ Γq * 2 ^ 20 * nn (q := q) (d := d) s := by unfold Γq; positivity
    rw [div_le_one (by linarith)]; exact h.le

theorem mb_eR {pt : Pat q d} (hV : Checksum.Valid pt) (j : Fin q) : eR s pt j ≤ d + d / 2 ^ 19 + 1 := by
  refine le_trans (min_le_left _ _) ?_
  rw [Int.toNat_le, Int.ceil_le]
  obtain ⟨-, -, h0, h1⟩ := hV j
  have ha0 := Numbers.nk_α_nonneg s pt
  have ha1 := mb_α_le s pt
  have hS0 : (0 : ℚ) ≤ SD pt j := by exact_mod_cast h0
  have hS1 : (SD pt j : ℚ) ≤ 2 ^ 20 * d := by exact_mod_cast h1
  have e1 : αq s pt * SD pt j / 2 ^ 20 ≤ d := by
    rw [div_le_iff₀ (by positivity)]
    calc αq s pt * SD pt j ≤ 1 * SD pt j := mul_le_mul_of_nonneg_right ha1 hS0
      _ ≤ _ := by linarith
  generalize hK : d / 2 ^ 19 = K
  have hk : d < 524288 * (K + 1) := by norm_num at hK; omega
  have hk' : (d : ℚ) < 524288 * ((K : ℚ) + 1) := by exact_mod_cast hk
  have e2 : 2 * εq * d ≤ (K : ℚ) + 1 := by
    unfold εq
    have : (2 : ℚ) * (1 / 2 ^ 20) * d = d / 524288 := by ring
    rw [this, div_le_iff₀ (by positivity)]; linarith
  have e3 : ((((d + K + 1 : ℕ) : ℤ) : ℚ)) = (d : ℚ) + K + 1 := by push_cast; ring
  rw [e3]
  linarith

theorem mb_prodRz {pt : Pat q d} (hV : Checksum.Valid pt) : ∏ j, Rz s pt j ≤ 2 ^ (q * (d + d / 2 ^ 19 + 1)) := by
  have : ∏ j, Rz s pt j ≤ ∏ _j : Fin q, 2 ^ (d + d / 2 ^ 19 + 1) :=
    prod_le_prod' fun j _ => Nat.pow_le_pow_right (by norm_num) (mb_eR s hV j)
  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul] at this
  rw [mul_comm]; exact this

end

section
variable {n : ℕ}

/-- The match bound at `par n`. -/
def mbMx (n : ℕ) : ℕ := 2 ^ (n + n / 262144 + (5004 * n / 10000 + 1))

theorem mb_qd (hn : 2 ^ 100 ≤ n) : (par n).q * ((par n).d + (par n).d / 2 ^ 19 + 1) ≤ n + n / 262144 := by
  have hqd := qd_le n
  have hq := nk_q n hn
  have h1 : (par n).q * ((par n).d / 2 ^ 19) * 2 ^ 19 ≤ n := by
    calc (par n).q * ((par n).d / 2 ^ 19) * 2 ^ 19 = (par n).q * ((par n).d / 2 ^ 19 * 2 ^ 19) := by ring
      _ ≤ (par n).q * (par n).d := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ n := hqd
  have e : (par n).q * ((par n).d + (par n).d / 2 ^ 19 + 1) =
      (par n).q * (par n).d + (par n).q * ((par n).d / 2 ^ 19) + (par n).q := by ring
  rw [e]
  generalize (par n).q * ((par n).d / 2 ^ 19) = X at h1
  norm_num at h1 hq ⊢
  omega

theorem mb_hMx (hn : 2 ^ 100 ≤ n) {P : ℕ} (hP : P ∈ primeSet (par n).L0 (par n).k0)
    (pt : Pat (par n).q (par n).d) (hV : Checksum.Valid pt) :
    (∏ j, Rz (par n).s pt j) * (Hc P (Bz (par n).s pt) * Bz (par n).s pt) ≤ mbMx n := by
  have hB : 0 < Bz (par n).s pt := by unfold Bz; positivity
  have h1 := nk_Hc_mul (P := P) hB
  have h2 : P + Bz (par n).s pt ≤ 2 ^ (5004 * n / 10000 + 1) := by
    obtain ⟨_, h2⟩ := nk_eB_par n hn pt hV
    unfold Bz
    exact nk_add (nk_P n hn hP) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : ∏ j, Rz (par n).s pt j ≤ 2 ^ (n + n / 262144) :=
    nk_mono (mb_prodRz (par n).s hV) (mb_qd hn)
  unfold mbMx
  exact nk_mul h3 (le_trans h1 h2)

theorem mb_card (q d : ℕ) : Fintype.card (Pat q d) = nPat q d := by
  rw [Fintype.card_congr (ePat q d), Fintype.card_fin]

set_option maxHeartbeats 1000000 in
theorem mb_hZw (hn : 2 ^ 100 ≤ n) {w b : ℕ} (hw : 4 * n + 4 * b + 4 ≤ w) (hb : 5 * n ≤ 12 * b) :
    (2 * (Fintype.card (Pat (par n).q (par n).d) * (((par n).Nc + 1) * mbMx n * 2 ^ (nkF n + 1))) +
      n * nkFmax n + 1) * 2 ^ (n + dcF (n * nkFmax n) + 2) < 2 ^ (w - 2) := by
  have hlog := nk_logn n hn
  have hnF := nk_nFmax hn
  have hdc := nk_dcF hnF
  have hA : Fintype.card (Pat (par n).q (par n).d) ≤ 2 ^ (n / 1048576) := by rw [mb_card]; exact nk_nPat n hn
  have hN : (par n).Nc + 1 ≤ 2 ^ (4873 * n / 10000 + 1 + 1) := by rw [par_Nc]; exact nk_succ le_rfl
  have hF : nkF n + 1 = 8 * n / 5 + 1 := by unfold nkF; ring
  obtain ⟨e1, he1⟩ : ∃ e, e = n / 1048576 + ((4873 * n / 10000 + 1 + 1) + (n + n / 262144 + (5004 * n / 10000 + 1)) +
    (8 * n / 5 + 1)) := ⟨_, rfl⟩
  have hX : Fintype.card (Pat (par n).q (par n).d) * (((par n).Nc + 1) * mbMx n * 2 ^ (nkF n + 1)) ≤ 2 ^ e1 := by
    rw [hF, he1]; unfold mbMx
    exact nk_mul hA (nk_mul (nk_mul hN le_rfl) le_rfl)
  have hY : n * nkFmax n ≤ 2 ^ e1 := nk_mono hnF (by rw [he1]; omega)
  have h1 : 2 * (Fintype.card (Pat (par n).q (par n).d) * (((par n).Nc + 1) * mbMx n * 2 ^ (nkF n + 1))) +
      n * nkFmax n + 1 ≤ 2 ^ (e1 + 2) := by
    rw [pow_add 2 e1 2]; have := Nat.one_le_two_pow (n := e1); omega
  have h2 := nk_mul h1 (le_refl (2 ^ (n + dcF (n * nkFmax n) + 2)))
  refine nk_pw2 h2 ?_
  clear h2 h1 hY hX hA hN
  rw [he1]
  generalize dcF (n * nkFmax n) = D at hdc ⊢
  clear hnF hlog hF he1 e1
  have h5 : 100000 ≤ n := le_trans (by norm_num) hn
  clear hn
  omega

end


/-! ## `outFA_spec`'s window conditions for `W = P (2n) + W2` -/

section
variable {n : ℕ}

theorem mb_outFA_W (hn : 2 ^ 100 ≤ n) {w : ℕ} (b : ℕ) (hw : 4 * n + 4 * b + 4 ≤ w)
    {P0 C W2 : ℕ} (hP0 : P0 ≤ 2 ^ (5004 * n / 10000)) (hC : C ≤ 2 ^ (n / 1000 + b))
    (c : Fin n → ℤ) (t T : ℤ) (hsc : ∑ i, |c i| ≤ n * C) (hbr : ∀ i, |bred c (P0 : ℤ) i| ≤ P0)
    (hT : |T| ≤ n * P0) (ht : |t| ≤ C) (hW2a : 2 ^ ((par n).L' + (par n).k') ≤ W2) (hW2c : ∑ i, |c i| ≤ W2)
    (hW2 : W2 ≤ 2 ^ (5004 * n / 10000 + n / 1000 + b + n / 1000 + 5)) :
    let W := P0 * (2 * n) + W2
    |T| + ∑ i, |bred c (P0 : ℤ) i| + 2 ^ ((par n).L' + (par n).k') ≤ (W : ℤ) ∧
    (2 ^ ((par n).L' + (par n).k') + 1) * W < 2 ^ w ∧ W ≤ 2 ^ (w - 3) ∧ ∑ i, |c i| ≤ (W : ℤ) ∧
    |T| + W < 2 ^ (w - 1) ∧ |t| + ∑ i, |c i| < 2 ^ (w - 1) ∧
    ((2 * W + 1) * (2 * W + 1) + 1) * ((par n).cap + 1) < 2 ^ w := by
  intro W
  have hLk := nk_Lk n hn
  have hcap := nk_cap_le n
  have hlog := nk_logn n hn
  have hsb : ∑ i, |bred c (P0 : ℤ) i| ≤ n * P0 := by
    calc ∑ i, |bred c (P0 : ℤ) i| ≤ ∑ _i : Fin n, (P0 : ℤ) := sum_le_sum fun i _ => hbr i
      _ = n * P0 := by simp
  set e := 5004 * n / 10000 + n / 1000 + b + n / 1000 + 4 with he
  have hn2 : n ≤ 2 ^ (Nat.log2 n + 1) := nk_log n
  have hW1 : P0 * (2 * n) ≤ 2 ^ e := nk_mono (nk_mul hP0 (show 2 * n ≤ 2 ^ (Nat.log2 n + 2) by
      rw [pow_succ]; omega)) (by omega)
  have hWe : W ≤ 2 ^ (e + 2) := by
    show P0 * (2 * n) + W2 ≤ 2 ^ (e + 2)
    have : W2 ≤ 2 ^ (e + 1) := hW2
    rw [pow_succ] at this; rw [pow_add 2 e 2]; omega
  have hCe : C + n * C ≤ 2 ^ (e + 2) := by
    rw [pow_add 2 e 2]
    have h1 : C ≤ 2 ^ e := nk_mono hC (by omega)
    have h2 : n * C ≤ 2 ^ e := nk_mono (nk_mul hn2 hC) (by omega)
    omega
  have hw1 : e + 2 + 2 < w - 1 := by omega
  refine ⟨?_, ?_, nk_mono hWe (by omega), ?_, ?_, ?_, ?_⟩
  · have : (P0 : ℤ) * (2 * n) = n * P0 + n * P0 := by ring
    show _ ≤ ((P0 * (2 * n) + W2 : ℕ) : ℤ)
    have : ((2 ^ ((par n).L' + (par n).k') : ℕ) : ℤ) ≤ W2 := by exact_mod_cast hW2a
    push_cast at this ⊢; nlinarith [abs_nonneg T]
  · exact nk_pw (nk_mul (nk_succ (le_refl (2 ^ ((par n).L' + (par n).k')))) hWe) (by omega)
  · show _ ≤ ((P0 * (2 * n) + W2 : ℕ) : ℤ)
    push_cast; have : (0 : ℤ) ≤ P0 * (2 * n) := by positivity
    linarith
  · have hTn : |T| ≤ ((2 ^ (e + 2) : ℕ) : ℤ) := by
      have : n * P0 ≤ W := by
        show _ ≤ P0 * (2 * n) + _
        have : n * P0 ≤ P0 * (2 * n) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        exact le_trans this (Nat.le_add_right _ _)
      have : (n : ℤ) * P0 ≤ ((2 ^ (e + 2) : ℕ) : ℤ) := by exact_mod_cast le_trans this hWe
      linarith
    have hWc : (W : ℤ) ≤ ((2 ^ (e + 2) : ℕ) : ℤ) := by exact_mod_cast hWe
    have : 2 ^ (e + 2) + 2 ^ (e + 2) < 2 ^ (w - 1) := by
      rw [← two_mul, ← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have : ((2 ^ (e + 2) + 2 ^ (e + 2) : ℕ) : ℤ) < ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this hTn hWc ⊢; linarith
  · have h1 : |t| + ∑ i, |c i| ≤ ((C + n * C : ℕ) : ℤ) := by push_cast; linarith
    have h2 : ((C + n * C : ℕ) : ℤ) < ((2 ^ (w - 1) : ℕ) : ℤ) := by
      exact_mod_cast nk_pw hCe (by omega)
    push_cast at h2; linarith
  · have h1 : 2 * W + 1 ≤ 2 ^ (e + 4) := by
      have := nk_succ (nk_add hWe hWe)
      exact nk_mono (by rw [show 2 * W = W + W by ring]; exact this) (by omega)
    have := nk_mul (nk_succ (nk_mul h1 h1)) (nk_succ hcap)
    exact nk_pw this (by omega)

/-- The init routine's window `iniW2 n t S` is small. -/
theorem mb_iniW2 (hn : 2 ^ 100 ≤ n) (b t S : ℕ) (hS : S < n * 2 ^ b) (ht : t < 2 ^ b) :
    iniW2 n t S ≤ 2 ^ (n / 1000 + Nat.log2 n + b + 3) := by
  have hlog := nk_logn n hn
  have hCw : n * (30 * n) + 1 ≤ 2 ^ (n / 1000) := by have := nk_Cw n hn 0; rw [par_Nv] at this; simpa using this
  have hn2 : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h1 : S + t + 2 ≤ 2 ^ (Nat.log2 n + 1 + b + 1) := by
    have : (n + 1) * 2 ^ b ≤ 2 ^ (Nat.log2 n + 1 + b) := nk_mul hn2 le_rfl
    have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    rw [pow_succ]; nlinarith
  have h2 := nk_mul hCw h1
  have h3 : 2 ^ iniLk n ≤ 2 ^ (n / 1000 + Nat.log2 n + b + 2) := by
    have := nk_Lk n hn
    exact Nat.pow_le_pow_right (by norm_num) (by unfold iniLk; rw [par_Lp, par_kp] at this; omega)
  unfold iniW2
  exact nk_add (nk_mono h2 (by omega)) h3

end

/-- **`v_Z` at `nkKW n W2`.** -/
theorem mb_vZ {n : ℕ} (hn : 2 ^ 100 ≤ n) (W2 : ℕ) (E : SS.Fast.Impl.Env) {b : ℕ} (hw : 4 * n + 4 * b + 4 ≤ E.w)
    (hb : 5 * n ≤ 12 * b) {P : ℕ} [NeZero P]
    (hP : P ∈ primeSet (par n).L0 (par n).k0) (e : Fin n ≃ Co (par n).q (par n).d (par n).s) (c : Fin n → ℤ) :
    ∀ (ρ' : ZMod P) (ρw' : ℕ → BitVec E.w) (p : ℕ) (φ : Co (par n).q (par n).d (par n).s → ZMod P) (z : ℂ),
      (runP (chkRun (w := E.w) e c (nkKW n W2).K (nkKW n W2).N (nkKW n W2).MM (nkKW n W2).CL (nkKW n W2).CD
        (outF e (nkKW n W2).F (nkKW n W2).L (nkKW n W2).N (nkKW n W2).MM ρ' c)) ρw' p).1 = some (φ, z) →
      ∀ Z : ℤ × ℤ, z = scl n P * toC (nkKW n W2).F Z →
        (|Z.1| + |Z.2| + ((n * (nkKW n W2).Fmax : ℕ) : ℤ) + 1) * 2 ^ (n + dcF (n * (nkKW n W2).Fmax) + 2) <
          2 ^ (E.w - 2) := by
  have hL := nk_L n hn
  have hF8 : 8 ≤ nkF n := by unfold nkF; omega
  have hLF : 30 * nkL n ≤ 2 ^ nkF n := by
    have hk : ∀ k, 10 ≤ k → 30 * k ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    exact hk _ (by unfold nkL; omega)
  exact sz_vZ E e (nkF n) (nkL n) (par n).Nc (par n).MM (par n).Kc (par n).capL (par n).capD (nkFmax n) (mbMx n) c
    hF8 hLF (nk_hD n hn) (fun pt hV _ => mb_hMx hn hP pt hV) (mb_hZw hn hw hb)

end SS.Fast.Numbers
