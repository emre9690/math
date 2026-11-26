import Submission.Fast.HL.IniBal
import Submission.Fast.HL.PatTab

/-!
# Init routine, part 3: the derived counts

`iniPreC` computes, from `n` (register 2000), the input array 2200 and `t` (register 2005):
2201 `log₂ n`, 2202 `30 n`, 2203 `log₂ (30 n)`, 2204 `Σ a`, 2205 `d = 2^55 (log₂ n + 1)`, 2206 `q = n / d`,
2207 `Cc d`, 2208 `M3 d`, 2209 `nPat q d`, 2210 `m = 2 (n / 2000)`, 2211 `h = n / 2000`, 2212 `h + 1`,
2213 `n - m`, 2214 `2^(n - m)`, the binomials (array 2250) and the balance table (array 1452).
`iniPreC_den` gives `IniCtx` under the word-size facts `IniFit`.
-/

open SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-- The block size `d` (equal to `Numbers.dN n`). -/
def iniD (n : ℕ) : ℕ := 2 ^ 55 * (Nat.log2 n + 1)

/-- `L' + k'` of the alias stage. -/
def iniLk (n : ℕ) : ℕ := 47 * (2 * (n / 2000)) / 100 + (Nat.log2 n + 3)

/-- The window part `W2`. -/
def iniW2 (n t S : ℕ) : ℕ := (n * (30 * n) + 1) * (S + t + 2) + 2 ^ iniLk n

/-- The word-size facts the init routine needs (numeric; for the numerics layer). -/
structure IniFit (E : Env) (n t S : ℕ) : Prop where
  n64 : 64 ≤ n
  MM : 2 ^ (2 * n) < 2 ^ E.w
  n6 : n ^ 6 < 2 ^ E.w
  A : E.A * (n + 512) ≤ 2 ^ (E.w - 1)
  M3 : M3 (iniD n) < 2 ^ E.w
  nP : nPat (n / iniD n) (iniD n) < 2 ^ E.w
  nL : nLI (n / iniD n) (iniD n) < 2 ^ E.w
  Rq : Rmax (iniD n) ^ (n / iniD n) < 2 ^ E.w
  W2 : iniW2 n t S < 2 ^ E.w

/-- The registers the first part writes. -/
def iniPreW : List ℕ := [2201, 2202, 2203, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214,
  2290, 2291, 2292, 2293, 2294, 2295, 2296]

structure IniCtx (E : Env) (n t : ℕ) (a : ℕ → ℕ) (σ τ : St) : Prop where
  rn : τ.reg 2000 = n
  rt : τ.reg 2005 = t
  lg : τ.reg 2201 = Nat.log2 n
  n30 : τ.reg 2202 = 30 * n
  lv : τ.reg 2203 = Nat.log2 (30 * n)
  sa : τ.reg 2204 = ∑ j ∈ Finset.range n, a j
  d : τ.reg 2205 = iniD n
  q : τ.reg 2206 = n / iniD n
  np : τ.reg 2209 = nPat (n / iniD n) (iniD n)
  m : τ.reg 2210 = 2 * (n / 2000)
  h : τ.reg 2211 = n / 2000
  h1 : τ.reg 2212 = n / 2000 + 1
  bal : ∀ k ≤ n / 2000, τ.arr 1452 k = bal n (2 * (n / 2000)) (n / 2000) k
  arr : ∀ b, b ≠ 1452 → b ≠ 2250 → τ.arr b = σ.arr b
  reg : ∀ y, y ∉ iniPreW → τ.reg y = σ.reg y
  pos : τ.pos = σ.pos

def iniEd : Ex := .bin .shl (.bin .add (.r 2201) (.k 1)) (.k 55)
def iniEcc : Ex := .bin .add (.bin .shl iniEd (.k 26)) (.k 1)
def iniB1 : List (ℕ × Ex) :=
  [(2205, iniEd), (2206, .bin .div (.r 2000) iniEd), (2207, iniEcc), (2208, .bin .mul iniEcc (.bin .mul iniEcc iniEcc))]
def iniEh : Ex := .bin .div (.r 2000) (.k 2000)
def iniEm : Ex := .bin .mul (.k 2) iniEh
def iniEnm : Ex := .bin .sub (.r 2000) iniEm
def iniB2 : List (ℕ × Ex) :=
  [(2211, iniEh), (2210, iniEm), (2212, .bin .add iniEh (.k 1)), (2213, iniEnm), (2214, .bin .shl (.k 1) iniEnm)]

def iniPreC : Cm :=
  .seq (iniLogC 2000 2201 2290) (.seq (.asg 2202 (.bin .mul (.k 30) (.r 2000)))
    (.seq (iniLogC 2202 2203 2290) (.seq (iniSumC 2200 2000 2204 2290) (.seq (iniAsgL iniB1)
      (.seq (iniPowC 2208 2206 2209 2290) (.seq (iniAsgL iniB2) (.seq iniBinC iniBalC)))))))

section
variable {E : Env}

theorem ini_ev_p2 {σ : St} {e : Ex} {x : ℕ} (he : ev E σ e = x) (h : 2 ^ x < 2 ^ E.w) :
    ev E σ (.bin .shl (.k 1) e) = 2 ^ x := by
  have h1 : 1 < 2 ^ E.w := lt_of_le_of_lt Nat.one_le_two_pow h
  rw [ev_shl (ev_k h1) he (by rw [one_mul]; exact h), one_mul]

theorem ini_pow_lt {x y : ℕ} (hxy : x ≤ y) (h : 2 ^ y < 2 ^ E.w) : 2 ^ x < 2 ^ E.w :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hxy) h

theorem ini_lt_pow {x y : ℕ} (hxy : x ≤ y) (h : 2 ^ y < 2 ^ E.w) : x < 2 ^ E.w :=
  lt_of_lt_of_le (lt_of_le_of_lt hxy Nat.lt_two_pow_self) (le_of_lt h)

theorem iniD_pos (n : ℕ) : 1 ≤ iniD n := by unfold iniD; have := Nat.one_le_two_pow (n := 55); nlinarith

theorem ini_Cc_le_M3 (d : ℕ) : Cc d ≤ M3 d := by
  unfold M3; have h1 : 1 ≤ Cc d := by unfold Cc; omega
  have : 1 ≤ Cc d * Cc d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc Cc d = Cc d * 1 := (mul_one _).symm
    _ ≤ Cc d * (Cc d * Cc d) := Nat.mul_le_mul_left _ this

/-- The values of the first block. -/
theorem ini_B1_ev (σ : St) (n : ℕ) (hn : σ.reg 2000 = n) (hl : σ.reg 2201 = Nat.log2 n)
    (hM : M3 (iniD n) < 2 ^ E.w) (h55 : 55 < 2 ^ E.w) (hnw : n < 2 ^ E.w) :
    ev E σ iniEd = iniD n ∧ ev E σ (.bin .div (.r 2000) iniEd) = n / iniD n ∧ ev E σ iniEcc = Cc (iniD n) ∧
      ev E σ (.bin .mul iniEcc (.bin .mul iniEcc iniEcc)) = M3 (iniD n) := by
  have hCw : Cc (iniD n) < 2 ^ E.w := lt_of_le_of_lt (ini_Cc_le_M3 _) hM
  have hd26 : iniD n * 2 ^ 26 < Cc (iniD n) := by unfold Cc; rw [mul_comm]; omega
  have hdC : iniD n ≤ iniD n * 2 ^ 26 := Nat.le_mul_of_pos_right _ (by positivity)
  have hD : (Nat.log2 n + 1) * 2 ^ 55 = iniD n := by unfold iniD; ring
  have hlw : Nat.log2 n + 1 ≤ iniD n := by unfold iniD; have := Nat.one_le_two_pow (n := 55); nlinarith
  have e1 : ev E σ iniEd = iniD n := by
    have hDw : iniD n < 2 ^ E.w := lt_of_le_of_lt (le_trans hdC (le_of_lt hd26)) hCw
    rw [iniEd, ev_shl (ev_add (ev_r' hl (lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_lt (lt_of_le_of_lt hlw hDw))))
      (ev_k (lt_trans (by norm_num) h55)) (lt_of_le_of_lt hlw hDw)) (ev_k h55) (by rw [hD]; exact hDw), hD]
  have e3 : ev E σ iniEcc = Cc (iniD n) := by
    have hCe : iniD n * 2 ^ 26 + 1 = Cc (iniD n) := by unfold Cc; ring
    rw [iniEcc, ev_add (ev_shl e1 (ev_k (lt_trans (by norm_num) h55)) (lt_trans hd26 hCw))
      (ev_k (lt_trans (by norm_num) h55)) (by rw [hCe]; exact hCw), hCe]
  have hC1 : 1 ≤ Cc (iniD n) := by unfold Cc; omega
  have hCC : Cc (iniD n) * Cc (iniD n) ≤ M3 (iniD n) := by
    unfold M3; exact Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨e1, ev_div (ev_r' hn hnw) e1, e3, ?_⟩
  rw [ev_mul e3 (ev_mul e3 e3 (by omega)) (by unfold M3 at hM; exact hM)]; rfl

/-- The values of the second block. -/
theorem ini_B2_ev (σ : St) (n : ℕ) (hn : σ.reg 2000 = n) (hnw : 2 ^ n < 2 ^ E.w) (h2000 : 2000 < 2 ^ E.w) :
    ev E σ iniEh = n / 2000 ∧ ev E σ iniEm = 2 * (n / 2000) ∧
      ev E σ (.bin .add iniEh (.k 1)) = n / 2000 + 1 ∧ ev E σ iniEnm = n - 2 * (n / 2000) ∧
      ev E σ (.bin .shl (.k 1) iniEnm) = 2 ^ (n - 2 * (n / 2000)) := by
  have hn' : n < 2 ^ E.w := lt_trans Nat.lt_two_pow_self hnw
  have e1 : ev E σ iniEh = n / 2000 := ev_div (ev_r' hn hn') (ev_k h2000)
  have e2 : ev E σ iniEm = 2 * (n / 2000) := ev_mul (ev_k (by omega)) e1 (by omega)
  have e4 : ev E σ iniEnm = n - 2 * (n / 2000) := ev_sub (ev_r' hn hn') e2 (by omega) hn'
  exact ⟨e1, e2, ev_add e1 (ev_k (by omega)) (by omega), e4, ini_ev_p2 e4 (ini_pow_lt (by omega) hnw)⟩

end

section
variable {E : Env}

def iniPreCost (n : ℕ) : ℕ :=
  (18 * n + 5) + (cc 30 + 3) + (18 * (30 * n) + 5) + (10 * n + 5) + iniCostL iniB1 + (7 * (n / iniD n) + 7) +
    iniCostL iniB2 + (25 * (2 * (n / 2000)) + 10) + ((n / 2000 + 1) * (20 * (n - 2 * (n / 2000)) + 29) + 3)

theorem ini_30n {n : ℕ} (h : 64 ≤ n) : 30 * n ≤ n ^ 6 := by
  have : 30 ≤ n ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left h 5)
  calc 30 * n ≤ n ^ 5 * n := Nat.mul_le_mul_right _ this
    _ = n ^ 6 := by ring

theorem iniPreC_den (σ : St) (n t : ℕ) (a : ℕ → ℕ) (hn : σ.reg 2000 = n) (ht : σ.reg 2005 = t)
    (ha : ∀ j < n, σ.arr 2200 j = a j) (F : IniFit E n t (∑ j ∈ Finset.range n, a j)) :
    ∃ τ c, den E iniPreC σ = (.ok τ, c) ∧ c ≤ iniPreCost n ∧ IniCtx E n t a σ τ := by
  have hn64 := F.n64
  have hw2 : 2 * n < E.w := (Nat.pow_lt_pow_iff_right (by norm_num)).1 F.MM
  have hw1 : 1 ≤ E.w := by omega
  have h30 : 30 * n < 2 ^ E.w := lt_of_le_of_lt (ini_30n hn64) F.n6
  have hnw : n < 2 ^ E.w := by omega
  have h2n : 2 ^ n < 2 ^ E.w := ini_pow_lt (by omega) F.MM
  have h2000 : 2000 < 2 ^ E.w := lt_of_lt_of_le (show 2000 < 2 ^ 11 by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h55 : 55 < 2 ^ E.w := by omega
  have hS : ∑ j ∈ Finset.range n, a j < 2 ^ E.w := by
    have hW := F.W2; unfold iniW2 at hW
    have h1 : ∑ j ∈ Finset.range n, a j ≤ (n * (30 * n) + 1) * (∑ j ∈ Finset.range n, a j + t + 2) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    exact lt_of_le_of_lt (le_trans h1 (Nat.le_add_right _ _)) hW
  have hA1 : E.A * (n + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) F.A
  -- 1. log₂ n
  obtain ⟨τ1, c1, d1, k1, l1, g1, a1, p1⟩ := iniLogC_den (E := E) σ 2000 2201 2290 n (by decide) (by decide)
    (by decide) hw1 hn hnw
  -- 2. 30 n
  have e2 : ev E τ1 (.bin .mul (.k 30) (.r 2000)) = 30 * n :=
    ev_mul (ev_k (by omega)) (ev_r' (by rw [g1 2000 (by decide) (by decide), hn]) hnw) h30
  have d2 := den_asg_eq (x := 2202) rfl e2 h30
  set τ2 := τ1.set 2202 (30 * n)
  have g2 : ∀ y, y ≠ 2202 → τ2.reg y = τ1.reg y := fun y hy => by simp [τ2, hy]
  -- 3. log₂ (30 n)
  obtain ⟨τ3, c3, d3, k3, l3, g3, a3, p3⟩ := iniLogC_den (E := E) τ2 2202 2203 2290 (30 * n) (by decide)
    (by decide) (by decide) hw1 (by simp [τ2]) h30
  -- 4. Σ a
  have hn3 : τ3.reg 2000 = n := by rw [g3 _ (by decide) (by decide), g2 _ (by decide), g1 _ (by decide) (by decide), hn]
  have ha3 : τ3.arr = σ.arr := by rw [a3]; simp [τ2, a1]
  obtain ⟨τ4, c4, d4, k4, l4, g4, a4, p4⟩ := iniSumC_den (E := E) τ3 2200 2000 2204 2290 n a (by decide)
    (by decide) (by decide) hn3 hnw (fun j hj => by rw [ha3]; exact ha j hj) hS hA1
  -- 5. d, q, Cc, M3
  have hn4 : τ4.reg 2000 = n := by rw [g4 _ (by decide) (by decide), hn3]
  have hl4 : τ4.reg 2201 = Nat.log2 n := by
    rw [g4 _ (by decide) (by decide), g3 _ (by decide) (by decide), g2 _ (by decide), l1]
  obtain ⟨v1, v2, v3, v4⟩ := ini_B1_ev (E := E) τ4 n hn4 hl4 F.M3 h55 hnw
  have ok1 : iniOkL (iniB1.map Prod.fst) iniB1 = true := by decide
  have d5 := iniAsgL_den (E := E) τ4 (iniB1.map Prod.fst) iniB1 τ4 (iniOkL_mem ok1) (fun _ _ => rfl)
    (fun p hp => List.mem_map_of_mem hp)
  set τ5 := iniSetL E τ4 τ4 iniB1
  have nd1 : (iniB1.map Prod.fst).Nodup := by decide
  have hM3w : M3 (iniD n) < 2 ^ E.w := F.M3
  have hCw : Cc (iniD n) < 2 ^ E.w := lt_of_le_of_lt (ini_Cc_le_M3 _) hM3w
  have hDw : iniD n < 2 ^ E.w := lt_of_le_of_lt (by unfold Cc; omega) hCw
  have r5d : τ5.reg 2205 = iniD n := by
    rw [iniSetL_lookup τ4 2205 iniEd iniB1 τ4 nd1 rfl, v1, Nat.mod_eq_of_lt hDw]
  have r5q : τ5.reg 2206 = n / iniD n := by
    rw [iniSetL_lookup τ4 2206 _ iniB1 τ4 nd1 rfl, v2, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hnw)]
  have r5m : τ5.reg 2208 = M3 (iniD n) := by
    rw [iniSetL_lookup τ4 2208 _ iniB1 τ4 nd1 rfl, v4, Nat.mod_eq_of_lt hM3w]
  have g5 : ∀ y, y ∉ iniB1.map Prod.fst → τ5.reg y = τ4.reg y := fun y hy => iniSetL_out τ4 y iniB1 τ4 hy
  -- 6. nPat
  have hM1 : 1 ≤ M3 (iniD n) := le_trans (by unfold Cc; omega) (ini_Cc_le_M3 _)
  obtain ⟨τ6, c6, d6, k6, l6, g6, a6, p6⟩ := iniPowC_den (E := E) τ5 2208 2206 2209 2290 (M3 (iniD n)) (n / iniD n)
    (by decide) (by decide) (by decide) (by decide) (by decide) hw1 r5m r5q hM1 (by
      have := F.nP; unfold nPat at this; unfold M3; exact this) (lt_of_le_of_lt (Nat.div_le_self _ _) hnw)
  -- 7. h, m, h + 1, n - m, 2^(n - m)
  have hn6 : τ6.reg 2000 = n := by
    rw [g6 _ (by decide) (by decide), g5 _ (by decide), hn4]
  obtain ⟨w1, w2, w3, w4, w5⟩ := ini_B2_ev (E := E) τ6 n hn6 h2n h2000
  have ok2 : iniOkL (iniB2.map Prod.fst) iniB2 = true := by decide
  have d7 := iniAsgL_den (E := E) τ6 (iniB2.map Prod.fst) iniB2 τ6 (iniOkL_mem ok2) (fun _ _ => rfl)
    (fun p hp => List.mem_map_of_mem hp)
  set τ7 := iniSetL E τ6 τ6 iniB2
  have nd2 : (iniB2.map Prod.fst).Nodup := by decide
  have r7h : τ7.reg 2211 = n / 2000 := by
    rw [iniSetL_lookup τ6 2211 _ iniB2 τ6 nd2 rfl, w1, Nat.mod_eq_of_lt (by omega)]
  have r7m : τ7.reg 2210 = 2 * (n / 2000) := by
    rw [iniSetL_lookup τ6 2210 _ iniB2 τ6 nd2 rfl, w2, Nat.mod_eq_of_lt (by omega)]
  have r7h1 : τ7.reg 2212 = n / 2000 + 1 := by
    rw [iniSetL_lookup τ6 2212 _ iniB2 τ6 nd2 rfl, w3, Nat.mod_eq_of_lt (by omega)]
  have r7nm : τ7.reg 2213 = n - 2 * (n / 2000) := by
    rw [iniSetL_lookup τ6 2213 _ iniB2 τ6 nd2 rfl, w4, Nat.mod_eq_of_lt (by omega)]
  have r7p : τ7.reg 2214 = 2 ^ (n - 2 * (n / 2000)) := by
    rw [iniSetL_lookup τ6 2214 _ iniB2 τ6 nd2 rfl, w5, Nat.mod_eq_of_lt (ini_pow_lt (by omega) h2n)]
  have g7 : ∀ y, y ∉ iniB2.map Prod.fst → τ7.reg y = τ6.reg y := fun y hy => iniSetL_out τ6 y iniB2 τ6 hy
  -- 8. binomials
  set m := 2 * (n / 2000)
  have hmn : m ≤ n := by omega
  have hmw : 2 ^ m * (m + 1) < 2 ^ E.w := by
    have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have : 2 ^ m * (m + 1) ≤ 2 ^ (2 * n) := by
      calc 2 ^ m * (m + 1) ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_left _ h1
        _ = 2 ^ (m + m) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_le_of_lt this F.MM
  have hAm : E.A * (m + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA1
  obtain ⟨τ8, c8, d8, k8, b8, o8, g8, p8⟩ := iniBinC_den (E := E) τ7 m r7m hmw hAm
  -- 9. the balance table
  have hbw : 4 ^ (n - m) * 2 ^ m < 2 ^ E.w := by
    have : 4 ^ (n - m) * 2 ^ m = 2 ^ (2 * (n - m) + m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add]
    rw [this]; exact ini_pow_lt (by omega) F.MM
  obtain ⟨τ9, c9, d9, k9, b9, o9, g9, p9⟩ := iniBalC_den (E := E) τ8 n m (n / 2000)
    (by rw [g8 _ (by decide), r7m]) (by rw [g8 _ (by decide), r7h]) (by rw [g8 _ (by decide), r7h1])
    (by rw [g8 _ (by decide), r7nm]) (by rw [g8 _ (by decide), r7p]) b8 (by omega) hbw (by omega) hAm
  -- the whole
  have hd : den E iniPreC σ = (.ok τ9, c1 + ((cc 30 + (1 + 1)) + 1 + (c3 + (c4 + (iniCostL iniB1 + (c6 +
      (iniCostL iniB2 + (c8 + c9)))))))) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 (den_seq d7 (den_seq d8 d9)))))))
  refine ⟨τ9, _, hd, ?_, ?_⟩
  · unfold iniPreCost
    generalize (n / 2000 + 1) * (20 * (n - m) + 29) = X at k9 ⊢
    omega
  -- frames
  have G : ∀ y, y ∉ iniPreW → τ9.reg y = σ.reg y := by
    intro y hy
    have hne : ∀ x ∈ iniPreW, y ≠ x := fun x hx h => hy (h ▸ hx)
    rw [g9 y (fun h => hy ((show ∀ x ∈ iniBalW, x ∈ iniPreW by decide) y h)),
      g8 y (hne 2290 (by decide)), g7 y (by simp [iniB2]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply hne <;> decide),
      g6 y (hne _ (by decide)) (hne _ (by decide)), g5 y (by simp [iniB1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> apply hne <;> decide),
      g4 y (hne _ (by decide)) (hne _ (by decide)), g3 y (hne _ (by decide)) (hne _ (by decide)),
      g2 y (hne _ (by decide)), g1 y (hne _ (by decide)) (hne _ (by decide))]
  have c9r : ∀ y, y ∉ iniBalW → y ≠ 2290 → τ9.reg y = τ7.reg y := fun y h1 h2 => by rw [g9 y h1, g8 y h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, G, ?_⟩
  · rw [G _ (by decide), hn]
  · rw [G _ (by decide), ht]
  · rw [c9r _ (by decide) (by decide), g7 _ (by decide), g6 _ (by decide) (by decide), g5 _ (by decide), hl4]
  · rw [c9r _ (by decide) (by decide), g7 _ (by decide), g6 _ (by decide) (by decide), g5 _ (by decide),
      g4 _ (by decide) (by decide), g3 _ (by decide) (by decide)]; simp [τ2]
  · rw [c9r _ (by decide) (by decide), g7 _ (by decide), g6 _ (by decide) (by decide), g5 _ (by decide),
      g4 _ (by decide) (by decide), l3]
  · rw [c9r _ (by decide) (by decide), g7 _ (by decide), g6 _ (by decide) (by decide), g5 _ (by decide), l4]
  · rw [c9r _ (by decide) (by decide), g7 _ (by decide), g6 _ (by decide) (by decide), r5d]
  · rw [c9r _ (by decide) (by decide), g7 _ (by decide), g6 _ (by decide) (by decide), r5q]
  · rw [c9r _ (by decide) (by decide), g7 _ (by decide), l6]; unfold nPat; rfl
  · rw [c9r _ (by decide) (by decide), r7m]
  · rw [c9r _ (by decide) (by decide), r7h]
  · rw [c9r _ (by decide) (by decide), r7h1]
  · exact b9
  · intro b h1 h2
    rw [o9 b h1, o8 b h2]; simp only [τ7, iniSetL_arr]; rw [a6]; simp only [τ5, iniSetL_arr]; rw [a4, ha3]
  · rw [p9, p8]; simp only [τ7, iniSetL_pos]; rw [p6]; simp only [τ5, iniSetL_pos]; rw [p4, p3]; simp [τ2, p1]

end

end SS.Fast.Impl.HL
