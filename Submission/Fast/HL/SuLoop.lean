import Submission.Fast.HL.SuTg

/-!
# The setup routine `suCode`: code and its run

`suPfx` puts back `aqA`, `aqB`, `aqR` (overwritten by the prime draw) from saved copies, writes the prime into
`svP`, `514`, `dP` and the window `zqW := P W1 + W2`.  `suBody` (loop over `i < n`): `c_i := Cw · a_i + u_i`,
`zaWc[i] := c_i`, `arr 2[i] := zaWb[i] := c_i % P`.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

scoped notation "suA" => (1901 : ℕ)
scoped notation "suB" => (1902 : ℕ)
scoped notation "suR" => (1903 : ℕ)
scoped notation "suW1" => (1904 : ℕ)
scoped notation "suW2" => (1905 : ℕ)
scoped notation "suI" => (1906 : ℕ)
scoped notation "suX" => (1907 : ℕ)
scoped notation "suU" => (1908 : ℕ)
scoped notation "suV" => (1909 : ℕ)
scoped notation "suCw" => (1910 : ℕ)
scoped notation "suM" => (1911 : ℕ)

def suBody (aIn au : ℕ) : Cm :=
  .seq (.asg suX (.ld aIn (.r suI))) (.seq (.asg suU (.ld au (.r suI)))
  (.seq (.asg suV (.bin .add (.bin .mul (.r suCw) (.r suX)) (.r suU)))
  (.seq (.sto zaWc (.r suI) (.r suV)) (.seq (.asg suM (.bin .rem (.r suV) (.r tpP)))
  (.seq (.sto 2 (.r suI) (.r suM)) (.sto zaWb (.r suI) (.r suM)))))))

def suPfx : Cm :=
  .seq (.asg aqA (.r suA)) (.seq (.asg aqB (.r suB)) (.seq (.asg aqR (.r suR))
  (.seq (.asg svP (.r tpP)) (.seq (.asg 514 (.r tpP)) (.seq (.asg dP (.r tpP))
  (.asg zqW (.bin .add (.bin .mul (.r tpP) (.r suW1)) (.r suW2))))))))

def suCode (aIn au : ℕ) : Cm := .seq suPfx (.rep suI svn (suBody aIn au))

theorem suCode_wr (aIn au : ℕ) :
    wr (suCode aIn au) = [aqA, aqB, aqR, svP, 514, dP, zqW, suI, suX, suU, suV, suM] := by
  simp [suCode, suPfx, suBody, wr]

theorem suCode_tpN (aIn au : ℕ) : tpN ∉ wr (suCode aIn au) := by rw [suCode_wr]; decide

section
variable {E : Env}

theorem suBody_den (aIn au : ℕ) (τ : St) (k x y Cw P : ℕ) (hk : τ.reg suI = k) (hx : τ.arr aIn k = x)
    (hy : τ.arr au k = y) (hC : τ.reg suCw = Cw) (hP : τ.reg tpP = P) (hkw : k < 2 ^ E.w)
    (hA : E.A * (k + 1) ≤ 2 ^ (E.w - 1)) (hv : Cw * x + y < 2 ^ E.w) (hCw : Cw < 2 ^ E.w) (hxw : x < 2 ^ E.w) (hPw : P < 2 ^ E.w) :
    den E (suBody aIn au) τ = (.ok (((((((τ.set suX x).set suU y).set suV (Cw * x + y)).setA zaWc k (Cw * x + y)).set
      suM ((Cw * x + y) % P)).setA 2 k ((Cw * x + y) % P)).setA zaWb k ((Cw * x + y) % P)), 35) := by
  have hyw : y < 2 ^ E.w := by omega
  have hmw : (Cw * x + y) % P < 2 ^ E.w := lt_of_le_of_lt (Nat.mod_le _ _) hv
  have hm1 : Cw * x < 2 ^ E.w := by omega
  simp [suBody, den, ev, sf, opv, ecost, hk, hx, hy, hC, hP, Nat.mod_eq_of_lt hkw, Nat.mod_eq_of_lt hxw,
    Nat.mod_eq_of_lt hyw, Nat.mod_eq_of_lt hCw, Nat.mod_eq_of_lt hPw, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt hmw, hA]

theorem suPfx_den (τ : St) (A B R P W1 W2 : ℕ) (hA : τ.reg suA = A) (hB : τ.reg suB = B) (hR : τ.reg suR = R)
    (hP : τ.reg tpP = P) (h1 : τ.reg suW1 = W1) (h2 : τ.reg suW2 = W2) (hAw : A < 2 ^ E.w) (hBw : B < 2 ^ E.w)
    (hRw : R < 2 ^ E.w) (hPw : P < 2 ^ E.w) (h1w : W1 < 2 ^ E.w) (h2w : W2 < 2 ^ E.w)
    (hWw : P * W1 + W2 < 2 ^ E.w) :
    den E suPfx τ = (.ok (((((((τ.set aqA A).set aqB B).set aqR R).set svP P).set 514 P).set dP P).set zqW
      (P * W1 + W2)), 18) := by
  have hm : P * W1 < 2 ^ E.w := by omega
  simp [suPfx, den, ev, sf, opv, ecost, hA, hB, hR, hP, h1, h2, Nat.mod_eq_of_lt hAw, Nat.mod_eq_of_lt hBw,
    Nat.mod_eq_of_lt hRw, Nat.mod_eq_of_lt hPw, Nat.mod_eq_of_lt h1w, Nat.mod_eq_of_lt h2w, Nat.mod_eq_of_lt hm,
    Nat.mod_eq_of_lt hWw]

/-- The three arrays the loop writes. -/
def suWA (b : ℕ) : Prop := b = 2 ∨ b = zaWb ∨ b = zaWc

instance : DecidablePred suWA := fun b => by unfold suWA; infer_instance

/-- The loop invariant after `k` rounds, from the state `τ1`. -/
def suLI (aIn au Cw P : ℕ) (τ1 : St) (k : ℕ) (τ : St) : Prop :=
  τ.pos = τ1.pos ∧ (∀ y, y ≠ suX → y ≠ suU → y ≠ suV → y ≠ suM → y ≠ suI → τ.reg y = τ1.reg y) ∧
  (∀ b i, ¬ suWA b ∨ k ≤ i → τ.arr b i = τ1.arr b i) ∧
  (∀ i < k, τ.arr zaWc i = Cw * τ1.arr aIn i + τ1.arr au i ∧
    τ.arr 2 i = (Cw * τ1.arr aIn i + τ1.arr au i) % P ∧ τ.arr zaWb i = (Cw * τ1.arr aIn i + τ1.arr au i) % P)

theorem suLoop_den (aIn au : ℕ) (τ1 : St) (n Cw P : ℕ) (hn : τ1.reg svn = n) (hnw : n < 2 ^ E.w)
    (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (hC : τ1.reg suCw = Cw) (hCw : Cw < 2 ^ E.w) (hP : τ1.reg tpP = P)
    (hPw : P < 2 ^ E.w) (hx : ∀ i < n, τ1.arr aIn i < 2 ^ E.w) (_hy : ∀ i < n, τ1.arr au i < 2 ^ E.w)
    (hv : ∀ i < n, Cw * τ1.arr aIn i + τ1.arr au i < 2 ^ E.w) :
    ∃ τ c, den E (.rep suI svn (suBody aIn au)) τ1 = (.ok (τ.set suI n), c) ∧ c ≤ n * 38 + 3 ∧
      suLI aIn au Cw P τ1 n τ := by
  obtain ⟨τ, c, hd, hc, hI⟩ := rep_inv (E := E) (s := suBody aIn au) (c := suI) (n := svn) (σ := τ1)
    (by rw [hn]; exact hnw) 35 (suLI aIn au Cw P τ1)
    ⟨rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ (by
      intro k hk τk ⟨ip, ir, ia, iv⟩
      rw [hn] at hk
      have hkA : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
      have rC : (τk.set suI k).reg suCw = Cw := by
        rw [St.set_reg, if_neg (by decide), ir _ (by decide) (by decide) (by decide) (by decide) (by decide), hC]
      have rP : (τk.set suI k).reg tpP = P := by
        rw [St.set_reg, if_neg (by decide), ir _ (by decide) (by decide) (by decide) (by decide) (by decide), hP]
      have ax : (τk.set suI k).arr aIn k = τ1.arr aIn k := by rw [St.set_arr, ia _ _ (Or.inr le_rfl)]
      have ay : (τk.set suI k).arr au k = τ1.arr au k := by rw [St.set_arr, ia _ _ (Or.inr le_rfl)]
      refine ⟨_, 35, suBody_den aIn au (τk.set suI k) k _ _ Cw P (by simp) ax ay rC rP (by omega) hkA (hv k hk)
        hCw (hx k hk) hPw, le_rfl, ?_, ?_, ?_, ?_⟩
      · simpa using ip
      · intro y h1 h2 h3 h4 h5
        simp only [St.setA_reg, St.set_reg, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
        exact ir y h1 h2 h3 h4 h5
      · intro b i hbi
        simp only [St.setA_arr, St.set_arr]
        have : ¬ (b = zaWb ∧ i = k) ∧ ¬ (b = 2 ∧ i = k) ∧ ¬ (b = zaWc ∧ i = k) := by
          unfold suWA at hbi; omega
        rw [if_neg this.1, if_neg this.2.1, if_neg this.2.2]
        exact ia b i (hbi.imp id (fun h => by omega))
      · intro i hi
        simp only [St.setA_arr, St.set_arr]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · have hik : i ≠ k := by omega
          simp only [hik, and_false, if_false]
          exact iv i hi
        · simp)
  refine ⟨τ, c, ?_, ?_, ?_⟩
  · rw [hd, hn]
  · rw [hn] at hc; exact hc
  · rw [hn] at hI; exact hI

end

end SS.Fast.Impl.HL
