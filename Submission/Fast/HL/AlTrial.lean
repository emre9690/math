import Submission.Fast.HL.AlPrime

/-!
# A trial's draws on the machine

`trialC aE`: `pickC`, then `flipC`, then `k` by `unifC` on `[0, h+1)`, `p'` by `primeC`, `j'` by `unifC` on
`[0, p')`, stopping at the first failure, so that it reads exactly the words `trialDraw` reads.
Registers 1360–1365 (`atOK` = success; outputs `apM`, `afF`, `atk`, `atp`, `atj`).
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

theorem runP_obind {w : ℕ} {α β : Type} (ρ : ℕ → BitVec w) (p : Prog (BitVec w) (Option α))
    (k : α → Prog (BitVec w) (Option β)) (r : ℕ) :
    runP (obind p k) ρ r = match runP p ρ r with
      | (none, q) => (none, q)
      | (some x, q) => runP (k x) ρ q := by
  unfold obind; rw [runP_bind]
  rcases runP p ρ r with ⟨_ | x, q⟩ <;> rfl

theorem runP_obind_none {w : ℕ} {α β : Type} (ρ : ℕ → BitVec w) (p : Prog (BitVec w) (Option α))
    (k : α → Prog (BitVec w) (Option β)) {r q : ℕ} (h : runP p ρ r = (none, q)) :
    runP (obind p k) ρ r = (none, q) := by
  rw [runP_obind, h]

theorem runP_obind_some {w : ℕ} {α β : Type} (ρ : ℕ → BitVec w) (p : Prog (BitVec w) (Option α))
    (k : α → Prog (BitVec w) (Option β)) {r q : ℕ} {x : α} (h : runP p ρ r = (some x, q)) :
    runP (obind p k) ρ r = runP (k x) ρ q := by
  rw [runP_obind, h]

theorem pickSub_sub {w : ℕ} (ρ : ℕ → BitVec w) : ∀ (m : ℕ) (G : Finset ℕ) (K p : ℕ) (S : Finset ℕ),
    (runP (pickSub (w := w) G m K) ρ p).1 = some S → S ⊆ G
  | 0, G, K, p, S, h => by simp [pickSub] at h; subst h; exact empty_subset _
  | m + 1, G, K, p, S, h => by
    rw [runP_pickSub_succ'] at h
    rcases hu : runP (unifCapped (w := w) G.card (bitsFor G.card) K) ρ p with ⟨_ | d, q⟩
    · rw [hu] at h; simp at h
    · rw [hu] at h
      simp only at h
      rcases hr : (runP (pickSub (w := w) (G.erase (nth G d)) m K) ρ q).1 with _ | R
      · rw [hr] at h; simp at h
      · rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have hR := pickSub_sub ρ m (G.erase (nth G d)) K q R hr
        have hd : d < G.card := by
          have := runP_unifCapped_lt_gen ρ G.card (bitsFor G.card) K p d (by rw [hu])
          exact this
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact nth_mem G d hd
        · exact mem_of_mem_erase (hR hx)
where
  runP_unifCapped_lt_gen (ρ : ℕ → BitVec w) (m L : ℕ) : ∀ (K p v : ℕ),
      (runP (unifCapped (w := w) m L K) ρ p).1 = some v → v < m
    | 0, p, v, h => by simp [unifCapped] at h
    | K + 1, p, v, h => by
      simp only [unifCapped, lowBits, word, bind_draw, bind_ret, runP_draw] at h
      split_ifs at h with hlt
      · simp only [runP_ret, Option.some.injEq] at h; omega
      · exact runP_unifCapped_lt_gen ρ m L K (p + 1) v h

theorem unifSet_acc {w : ℕ} (ρ : ℕ → BitVec w) (A : ℕ → Bool) (L : ℕ) : ∀ (K p x : ℕ),
    (runP (unifSet (w := w) A L K) ρ p).1 = some x → A x = true
  | 0, p, x, h => by simp [unifSet] at h
  | K + 1, p, x, h => by
    rw [al_runP_unifSet_succ] at h
    split_ifs at h with hA
    · simp only [Option.some.injEq] at h; subst h; exact hA
    · exact unifSet_acc ρ A L K (p + 1) x h

theorem primeDraw_range {w : ℕ} (ρ : ℕ → BitVec w) (L k K p v : ℕ)
    (h : (runP (primeDraw (w := w) L k K) ρ p).1 = some v) : 2 ^ L + 1 ≤ v ∧ v ≤ 2 ^ (L + k) := by
  rw [runP_primeDraw] at h
  rcases hx : (runP (unifSet (w := w) (primeAcc L k) (L + k) K) ρ p).1 with _ | x
  · rw [hx] at h; simp at h
  · rw [hx] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    have hA := unifSet_acc ρ _ _ K p x hx
    simp only [primeAcc, decide_eq_true_eq] at hA
    have hle : 2 ^ L ≤ 2 ^ (L + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

end SS.Fast

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "atOK" => (1360 : ℕ)
scoped notation "atH1" => (1361 : ℕ)
scoped notation "atLc" => (1362 : ℕ)
scoped notation "atk" => (1363 : ℕ)
scoped notation "atp" => (1364 : ℕ)
scoped notation "atj" => (1365 : ℕ)

/-- `unifCapped m (bitsFor m) K` with `m` in register `aM`. -/
def uC (aM : ℕ) : Cm :=
  .seq (.asg dM (.r aM)) (.seq (.asg dLc (.r atLc)) (.seq p2C (.seq (.asg sP (.r dT))
    (.seq (.asg sM (.r aM)) (.seq (.asg sK (.r apK)) unifC)))))

/-- Registers `uC` may write. -/
def uW : List ℕ := [dM, dLc, dT, dW, sP, sM, sK, sF, sI, sX, sV]

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
theorem uC_den (aM : ℕ) (haM : aM ∉ uW) (σ : St) (m Lc K : ℕ) (hw : 1 ≤ E.w) (hM : σ.reg aM = m)
    (hLc : σ.reg atLc = Lc) (hK : σ.reg apK = K) (hm1 : 1 ≤ m) (hmw : m < 2 ^ E.w) (hLcw : Lc < 2 ^ E.w)
    (hKw : K < 2 ^ E.w) (hbL : bitsFor m ≤ Lc + 1) (hbw : bitsFor m < E.w) (hρw : ∀ p, E.ρ p < 2 ^ E.w) :
    ∃ τ c, den E (uC aM) σ = (.ok τ, c) ∧ c ≤ 15 * Lc + 23 * K + 40 ∧
      τ.pos = (runP (unifCapped (w := E.w) m (bitsFor m) K) ρw σ.pos).2 ∧
      τ.reg sF = (if (runP (unifCapped (w := E.w) m (bitsFor m) K) ρw σ.pos).1.isSome then 1 else 0) ∧
      (∀ v, (runP (unifCapped (w := E.w) m (bitsFor m) K) ρw σ.pos).1 = some v → τ.reg sV = v) ∧
      (∀ y, y ∉ uW → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr := by
  have hne : ∀ y, y ∉ uW → y ≠ dM ∧ y ≠ dLc ∧ y ≠ dT ∧ y ≠ dW ∧ y ≠ sP ∧ y ≠ sM ∧ y ≠ sK ∧ y ≠ sF ∧ y ≠ sI ∧
      y ≠ sX ∧ y ≠ sV := by
    intro y hy; simp only [uW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy; exact hy
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hne aM haM
  set τ1 := σ.set dM m
  have s1 : den E (.asg dM (.r aM)) σ = (.ok τ1, ecost (.r aM) + 1) :=
    al_asg rfl (by rw [al_evr σ aM (by rw [hM]; exact hmw), hM, Nat.mod_eq_of_lt hmw])
  set τ2 := τ1.set dLc Lc
  have s2 : den E (.asg dLc (.r atLc)) τ1 = (.ok τ2, ecost (.r atLc) + 1) :=
    al_asg rfl (by rw [al_evr τ1 atLc (by simp [τ1, hLc]; exact hLcw)]; simp [τ1, hLc, Nat.mod_eq_of_lt hLcw])
  obtain ⟨τ3, c3, s3, hc3, hT3, hfr3, ha3, hp3⟩ := p2C_run (E := E) τ2 m Lc (by simp [τ2, τ1])
    (by simp [τ2]) hmw hLcw hbL hbw
  have f3 : ∀ y, y ∉ uW → τ3.reg y = σ.reg y := by
    intro y hy; obtain ⟨b1, b2, b3, b4, -⟩ := hne y hy; rw [hfr3 y b3 b4]; simp [τ2, τ1, b1, b2]
  have hPw : 2 ^ bitsFor m < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hbw
  set τ4 := τ3.set sP (2 ^ bitsFor m)
  have s4 : den E (.asg sP (.r dT)) τ3 = (.ok τ4, ecost (.r dT) + 1) :=
    al_asg rfl (by rw [al_evr τ3 dT (by rw [hT3]; exact hPw), hT3, Nat.mod_eq_of_lt hPw])
  set τ5 := τ4.set sM m
  have s5 : den E (.asg sM (.r aM)) τ4 = (.ok τ5, ecost (.r aM) + 1) := by
    have e : τ4.reg aM = m := by simp only [τ4, St.set_reg]; rw [if_neg a5, f3 aM haM, hM]
    exact al_asg rfl (by rw [al_evr τ4 aM (by rw [e]; exact hmw), e, Nat.mod_eq_of_lt hmw])
  set τ6 := τ5.set sK K
  have hKu : apK ∉ uW := by decide
  have s6 : den E (.asg sK (.r apK)) τ5 = (.ok τ6, ecost (.r apK) + 1) := by
    have e : τ5.reg apK = K := by
      simp only [τ5, τ4, St.set_reg]; rw [if_neg (by decide), if_neg (by decide), f3 apK hKu, hK]
    exact al_asg rfl (by rw [al_evr τ5 apK (by rw [e]; exact hKw), e, Nat.mod_eq_of_lt hKw])
  obtain ⟨τ7, c7, s7, hc7, hp7, hF7, hV7⟩ := unifC_den E ρw hρ τ6 m (bitsFor m) K (by simp [τ6, τ5, τ4])
    hbw (by simp [τ6, τ5]) hmw (by simp [τ6]) hKw hρw
  have f7 : ∀ y, y ∉ wr unifC → τ7.reg y = τ6.reg y := den_frame unifC τ6 τ7 (by rw [s7])
  have a7 : τ7.arr = τ6.arr := den_arr unifC τ6 τ7 noSto_unifC (by rw [s7])
  have hpos6 : τ6.pos = σ.pos := by simp [τ6, τ5, τ4, hp3, τ2, τ1]
  refine ⟨τ7, _, by rw [uC, den_seq_ok s1, den_seq_ok s2, den_seq_ok s3, den_seq_ok s4, den_seq_ok s5,
    den_seq_ok s6, s7], by simp only [ecost_r]; omega, by rw [hp7, hpos6], by rw [hF7, hpos6],
    fun v hv => hV7 v (by rw [hpos6]; exact hv), ?_, by rw [a7]; simp [τ6, τ5, τ4, ha3, τ2, τ1]⟩
  intro y hy
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hne y hy
  rw [f7 y (by rw [wr_unifC]; simp [b8, b9, b10, b11])]
  simp only [τ6, τ5, τ4, St.set_reg, b5, b6, b7, if_false]
  exact f3 y hy

/-- Registers `pickC` may write. -/
def pickW : List ℕ := [1322, 1323, 1324, 1325, 1326, 1327, 1328, 1329, 904, 905, 909, 910,
  400, 401, 402, 403, 404, 405, 406]

theorem pickC_wr (aE y : ℕ) (h : y ∈ wr (pickC aE)) : y ∈ pickW := by
  simp [wr, pickC, initA, pkBody, pkTry, pkHit, shC, shB, p2C, unifC, unifB] at h
  simp only [pickW, List.mem_cons, List.not_mem_nil, or_false]; omega

theorem primeC_wr (y : ℕ) (h : y ∈ wr primeC) : 1344 ≤ y ∧ y ≤ 1351 := by
  simp [wr, primeC, pqTry, pqAcc, ptC, ptBody] at h; omega

def trC (aE : ℕ) : Cm :=
  .seq (.asg atp (.r aqV)) (.seq (uC aqV) (.ite (.k 0) (.r sF) (.seq (.asg atj (.r sV)) (.asg atOK (.k 1)))
    (.asg atOK (.k 0))))

def trB (aE : ℕ) : Cm :=
  .seq (.asg atk (.r sV)) (.seq (.asg aqK (.r apK)) (.seq primeC (.ite (.k 0) (.r aqF) (trC aE) (.asg atOK (.k 0)))))

def trA (aE : ℕ) : Cm := .seq flipC (.seq (uC atH1) (.ite (.k 0) (.r sF) (trB aE) (.asg atOK (.k 0))))

/-- A trial's draws. -/
def trialC (aE : ℕ) : Cm := .seq (pickC aE) (.ite (.k 0) (.r apOK) (trA aE) (.asg atOK (.k 0)))

/-- What a trial's draws leave: success flag and the drawn values. -/
def TrOut {n : ℕ} (o : Option (Draw n)) (τ : St) : Prop :=
  match o with
  | none => τ.reg atOK = 0
  | some (M, F, k, p, j) => τ.reg atOK = 1 ∧ τ.reg apM = finsetToMask M ∧ τ.reg afF = finsetToMask F ∧
      τ.reg atk = k ∧ τ.reg atp = p ∧ τ.reg atj = j

theorem al_ite0 {a : ℕ} {s t : Cm} {σ : St} (hw : 1 ≤ E.w) (h : σ.reg a = 0) :
    den E (.ite (.k 0) (.r a) s t) σ = ((den E t σ).1, 1 + 1 + 2 + (den E t σ).2) := by
  rw [al_ite_f rfl rfl (by rw [evK _ _ (by positivity), al_evr σ a (by rw [h]; positivity), h]; omega)]; simp

theorem al_ite1 {a : ℕ} {s t : Cm} {σ : St} (hw : 1 ≤ E.w) (h : σ.reg a = 1) :
    den E (.ite (.k 0) (.r a) s t) σ = ((den E s σ).1, 1 + 1 + 1 + (den E s σ).2) := by
  have m1 : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  rw [al_ite_t rfl rfl (by rw [evK _ _ (by positivity), al_evr σ a (by rw [h]; exact m1), h]; omega)]; simp

theorem al_set0 (σ : St) (x : ℕ) : den E (.asg x (.k 0)) σ = (.ok (σ.set x 0), 2) := by simp [den, ev, sf]

theorem al_set1 (σ : St) (x : ℕ) (hw : 1 ≤ E.w) : den E (.asg x (.k 1)) σ = (.ok (σ.set x 1), 4) := by
  have m1 : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  simp [den, ev, sf, Nat.mod_eq_of_lt m1]

theorem al_mov (σ : St) (x y : ℕ) (h : σ.reg y < 2 ^ E.w) :
    den E (.asg x (.r y)) σ = (.ok (σ.set x (σ.reg y)), 2) := by
  rw [al_asg (v := σ.reg y) rfl (by rw [al_evr σ y h, Nat.mod_eq_of_lt h])]; rfl


include hρ in
/-- A trial's draws on the machine: the tape position and the outputs are those of `trialDraw`. -/
theorem trialC_den (aE n m h L' k' K Lc R : ℕ) (σ : St) (hw : 1 ≤ E.w) (hnw : n < E.w) (hmn : m ≤ n)
    (hKw : K < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (hN : σ.reg apN = n) (hK : σ.reg apK = K) (hm : σ.reg apm = m) (hfN : σ.reg afN = n) (hH : σ.reg atH1 = h + 1)
    (hLc : σ.reg atLc = Lc) (hqA : σ.reg aqA = 2 ^ L') (hqB : σ.reg aqB = 2 ^ (L' + k')) (hqR : σ.reg aqR = R)
    (hhw : h + 1 < 2 ^ E.w) (hLcw : Lc < 2 ^ E.w) (hbh : bitsFor (h + 1) ≤ Lc + 1) (hbhw : bitsFor (h + 1) < E.w)
    (hL1 : 1 ≤ L') (hLk : L' + k' ≤ Lc + 1) (hLkw : L' + k' < E.w) (hBw : 2 ^ (L' + k') + 2 < 2 ^ E.w)
    (hRw : (R + 2) * (R + 2) < 2 ^ E.w) (hRB : 2 ^ (L' + k') < (R + 2) * (R + 2)) :
    ∃ τ c, den E (trialC aE) σ = (.ok τ, c) ∧
      c ≤ m * (50 * n + 23 * K + 203) + 40 * n + 2 * (15 * Lc + 23 * K + 40) + K * (40 * R + 63) + 200 ∧
      τ.pos = (runP (trialDraw (w := E.w) n m h L' k' K) ρw σ.pos).2 ∧
      TrOut (runP (trialDraw (w := E.w) n m h L' k' K) ρw σ.pos).1 τ ∧
      (∀ a, a ≠ aE → τ.arr a = σ.arr a) ∧ (∀ y, y ∉ wr (trialC aE) → τ.reg y = σ.reg y) := by
  have m1 : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  obtain ⟨τ1, c1, s1, hc1, hp1, hok1, hM1, hf1, ha1⟩ := pickC_den ρw hρ aE n m K σ hw hnw hmn hKw hA hρw hN hK hm
  have g1 : ∀ y, y ∉ pickW → τ1.reg y = σ.reg y := fun y hy => hf1 y (fun h' => hy (pickC_wr aE y h'))
  suffices H : ∃ τ c, den E (trialC aE) σ = (.ok τ, c) ∧
      c ≤ m * (50 * n + 23 * K + 203) + 40 * n + 2 * (15 * Lc + 23 * K + 40) + K * (40 * R + 63) + 200 ∧
      τ.pos = (runP (trialDraw (w := E.w) n m h L' k' K) ρw σ.pos).2 ∧
      TrOut (runP (trialDraw (w := E.w) n m h L' k' K) ρw σ.pos).1 τ ∧ (∀ a, a ≠ aE → τ.arr a = σ.arr a) by
    obtain ⟨τ, c, hd, h1, h2, h3, h4⟩ := H
    exact ⟨τ, c, hd, h1, h2, h3, h4, fun y hy => den_frame (trialC aE) σ τ (by rw [hd]) y hy⟩
  rcases ho1 : runP (pickSub (w := E.w) (range n) m K) ρw σ.pos with ⟨_ | M, q1⟩
  · -- the pick failed
    rw [ho1] at hok1 hp1
    have hok : τ1.reg apOK = 0 := by simpa using hok1
    have hTD : runP (trialDraw (w := E.w) n m h L' k' K) ρw σ.pos = (none, q1) := by
      unfold trialDraw; exact runP_obind_none ρw _ _ ho1
    refine ⟨τ1.set atOK 0, c1 + (1 + 1 + 2 + 2), ?_, by omega, ?_, ?_, ?_⟩
    · rw [trialC, den_seq_ok s1, al_ite0 hw hok, al_set0]
    · rw [hTD]; simpa using hp1
    · rw [hTD]; simp [TrOut]
    · intro a ha; exact ha1 a ha
  rw [ho1] at hok1 hp1
  have hok : τ1.reg apOK = 1 := by simpa using hok1
  have hM : τ1.reg apM = ∑ x ∈ M, 2 ^ x := hM1 M (by rw [ho1])
  have hMsub : M ⊆ range n := pickSub_sub ρw m (range n) K σ.pos M (by rw [ho1])
  simp only at hp1
  -- flip
  obtain ⟨τ2, c2, s2, hc2, hF2, hp2, hf2, ha2⟩ := flipC_den ρw hρ τ1 n hw hnw
    (by rw [g1 _ (by decide), hfN]) hρw
  rcases hfl : runP (flipSub (w := E.w) n) ρw τ1.pos with ⟨Fs, q2⟩
  rw [hfl] at hF2 hp2
  simp only at hF2 hp2
  have hFsub : Fs ⊆ range n := by
    have := runP_flipSub ρw n τ1.pos; rw [hfl] at this; simp only [Prod.mk.injEq] at this
    rw [this.1]; exact flipSet_sub _ _ _
  have g2 : ∀ y, y ∉ pickW → y ≠ afF → y ≠ afB → y ≠ afX → τ2.reg y = σ.reg y := by
    intro y h0 h1 h2 h3; rw [hf2 y h1 h2 h3, g1 y h0]
  have hM2 : τ2.reg apM = ∑ x ∈ M, 2 ^ x := by rw [hf2 _ (by decide) (by decide) (by decide), hM]
  -- k
  obtain ⟨τ3, c3, s3, hc3, hp3, hF3, hV3, hf3, ha3⟩ := uC_den ρw hρ atH1 (by decide) τ2 (h + 1) Lc K hw
    (by rw [g2 _ (by decide) (by decide) (by decide) (by decide), hH])
    (by rw [g2 _ (by decide) (by decide) (by decide) (by decide), hLc])
    (by rw [g2 _ (by decide) (by decide) (by decide) (by decide), hK]) (by omega) hhw hLcw hKw hbh hbhw hρw
  have g3 : ∀ y, y ∉ pickW → y ≠ afF → y ≠ afB → y ≠ afX → y ∉ uW → τ3.reg y = σ.reg y := by
    intro y h0 h1 h2 h3 h4; rw [hf3 y h4, g2 y h0 h1 h2 h3]
  have hM3 : τ3.reg apM = ∑ x ∈ M, 2 ^ x := by rw [hf3 _ (by decide), hM2]
  have hF3' : τ3.reg afF = ∑ x ∈ Fs, 2 ^ x := by rw [hf3 _ (by decide), hF2]
  have hpre : ∀ τ' c', den E (.ite (.k 0) (.r sF) (trB aE) (.asg atOK (.k 0))) τ3 = (.ok τ', c') →
      den E (trialC aE) σ = (.ok τ', c1 + (1 + 1 + 1 + (c2 + (c3 + c')))) := by
    intro τ' c' h'
    rw [trialC, den_seq_ok s1, al_ite1 hw hok, trA, den_seq_ok s2, den_seq_ok s3, h']
  have hmask : finsetToMask (toFin n M) = ∑ x ∈ M, 2 ^ x ∧ finsetToMask (toFin n Fs) = ∑ x ∈ Fs, 2 ^ x :=
    ⟨finsetToMask_toFin n M hMsub, finsetToMask_toFin n Fs hFsub⟩
  have hTD1 : ∀ X, runP (Prog.bind (flipSub (w := E.w) n) fun F =>
        obind (unifCapped (h + 1) (bitsFor (h + 1)) K) fun k =>
          obind (primeDraw L' k' K) fun p' =>
            obind (unifCapped p' (bitsFor p') K) fun j' =>
              ret (some (toFin n M, toFin n F, k, p', j'))) ρw q1 = X →
      runP (trialDraw (w := E.w) n m h L' k' K) ρw σ.pos = X := by
    intro X hX; unfold trialDraw; rw [runP_obind_some ρw _ _ ho1]; exact hX
  rcases hu1 : runP (unifCapped (w := E.w) (h + 1) (bitsFor (h + 1)) K) ρw τ2.pos with ⟨_ | kk, q3⟩
  · rw [hu1] at hp3 hF3
    have hs : τ3.reg sF = 0 := by simpa using hF3
    have hTD : runP (trialDraw (w := E.w) n m h L' k' K) ρw σ.pos = (none, q3) := by
      apply hTD1; rw [runP_bind, ← hp1, hfl]; simp only; rw [← hp2]; exact runP_obind_none ρw _ _ hu1
    refine ⟨τ3.set atOK 0, _, hpre _ _ (by rw [al_ite0 hw hs, al_set0]), ?_, ?_, ?_, ?_⟩
    · omega
    · rw [hTD]; simpa using hp3
    · rw [hTD]; simp [TrOut]
    · intro a ha; show τ3.arr a = σ.arr a; rw [ha3, ha2, ha1 a ha]
  rw [hu1] at hp3 hF3
  have hs : τ3.reg sF = 1 := by simpa using hF3
  have hk3 : τ3.reg sV = kk := hV3 kk (by rw [hu1])
  have hkk : kk < h + 1 := pickSub_sub.runP_unifCapped_lt_gen ρw (h + 1) (bitsFor (h + 1)) K τ2.pos kk (by rw [hu1])
  -- trB: k, then the prime
  set τ5 := (τ3.set atk kk).set aqK K with hτ5
  have g5 : ∀ y, y ∉ pickW → y ≠ afF → y ≠ afB → y ≠ afX → y ∉ uW → y ≠ atk → y ≠ aqK →
      τ5.reg y = σ.reg y := by
    intro y h0 h1 h2 h3 h4 h5 h6; simp only [hτ5, St.set_reg, if_neg h5, if_neg h6]; exact g3 y h0 h1 h2 h3 h4
  have s4a : den E (.asg atk (.r sV)) τ3 = (.ok (τ3.set atk kk), 2) := by
    rw [al_mov τ3 atk sV (by rw [hk3]; omega), hk3]
  have s4b : den E (.asg aqK (.r apK)) (τ3.set atk kk) = (.ok τ5, 2) := by
    have : (τ3.set atk kk).reg apK = K := by
      simp only [St.set_reg]; rw [if_neg (by decide), hf3 _ (by decide), g2 _ (by decide) (by decide) (by decide)
        (by decide), hK]
    rw [al_mov _ aqK apK (by rw [this]; exact hKw), this]
  obtain ⟨τ6, c4, s6, hc4, hp6, hF6, hV6, hf6, ha6⟩ := primeC_den ρw hρ τ5 L' k' R K hw
    (by rw [g5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hqA])
    (by rw [g5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hqB])
    (by rw [g5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hqR])
    (by simp [hτ5]) hKw hBw hRw hRB hρw
  have pw : ∀ y, (y < 1344 ∨ 1351 < y) → τ6.reg y = τ5.reg y := by
    intro y hy; exact hf6 y (fun h' => by have := primeC_wr y h'; omega)
  have hpre2 : ∀ τ' c', den E (.ite (.k 0) (.r aqF) (trC aE) (.asg atOK (.k 0))) τ6 = (.ok τ', c') →
      den E (trialC aE) σ = (.ok τ', c1 + (1 + 1 + 1 + (c2 + (c3 + (1 + 1 + 1 + (2 + (2 + (c4 + c')))))))) := by
    intro τ' c' h'
    apply hpre
    rw [al_ite1 hw hs, trB, den_seq_ok s4a, den_seq_ok s4b, den_seq_ok s6, h']
  have hp5 : τ5.pos = q3 := hp3
  rw [hp5] at hp6 hF6 hV6
  have hTD2 : ∀ X, runP (obind (primeDraw (w := E.w) L' k' K) fun p' =>
        obind (unifCapped p' (bitsFor p') K) fun j' => ret (some (toFin n M, toFin n Fs, kk, p', j'))) ρw q3 = X →
      runP (trialDraw (w := E.w) n m h L' k' K) ρw σ.pos = X := by
    intro X hX; apply hTD1; rw [runP_bind, ← hp1, hfl]; simp only; rw [← hp2, runP_obind_some ρw _ _ hu1]; exact hX
  have arr5 : τ5.arr = τ3.arr := rfl
  rcases hpr : runP (primeDraw (w := E.w) L' k' K) ρw q3 with ⟨_ | pp, q4⟩
  · rw [hpr] at hp6 hF6
    have hs6 : τ6.reg aqF = 0 := by simpa using hF6
    have hTD : runP (trialDraw (w := E.w) n m h L' k' K) ρw σ.pos = (none, q4) :=
      hTD2 _ (runP_obind_none ρw _ _ hpr)
    refine ⟨τ6.set atOK 0, _, hpre2 _ _ (by rw [al_ite0 hw hs6, al_set0]), by omega, ?_, ?_, ?_⟩
    · rw [hTD]; simpa using hp6
    · rw [hTD]; simp [TrOut]
    · intro a ha; show τ6.arr a = σ.arr a; rw [ha6, arr5, ha3, ha2, ha1 a ha]
  rw [hpr] at hp6 hF6
  simp only at hp6
  have hs6 : τ6.reg aqF = 1 := by simpa using hF6
  have hv6 : τ6.reg aqV = pp := hV6 pp (by rw [hpr])
  obtain ⟨hpl, hph⟩ := primeDraw_range ρw L' k' K q3 pp (by rw [hpr])
  have hpw : pp < 2 ^ E.w := by omega
  set τ7 := τ6.set atp pp with hτ7
  have s7 : den E (.asg atp (.r aqV)) τ6 = (.ok τ7, 2) := by
    rw [al_mov τ6 atp aqV (by rw [hv6]; exact hpw), hv6]
  have g7 : ∀ y, y ∉ pickW → y ≠ afF → y ≠ afB → y ≠ afX → y ∉ uW → y ≠ atk → y ≠ aqK →
      (y < 1344 ∨ 1351 < y) → y ≠ atp → τ7.reg y = σ.reg y := by
    intro y h0 h1 h2 h3 h4 h5 h6 h7 h8
    rw [hτ7, St.set_reg, if_neg h8, pw y h7]; exact g5 y h0 h1 h2 h3 h4 h5 h6
  have hb1 : bitsFor pp ≤ L' + k' := bitsFor_le_of pp (L' + k') (by omega) (by omega) hph
  have hv7 : τ7.reg aqV = pp := by rw [hτ7, St.set_reg, if_neg (by decide), hv6]
  obtain ⟨τ8, c5, s8, hc5, hp8, hF8, hV8, hf8, ha8⟩ := uC_den ρw hρ aqV (by decide) τ7 pp Lc K hw hv7
    (by rw [g7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hLc])
    (by rw [g7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hK]) (by omega) hpw hLcw hKw (by omega) (by omega) hρw
  have hp7 : τ7.pos = q4 := hp6
  rw [hp7] at hp8 hF8 hV8
  have hpre3 : ∀ τ' c', den E (.ite (.k 0) (.r sF) (.seq (.asg atj (.r sV)) (.asg atOK (.k 1)))
      (.asg atOK (.k 0))) τ8 = (.ok τ', c') →
      den E (trialC aE) σ = (.ok τ', c1 + (1 + 1 + 1 + (c2 + (c3 + (1 + 1 + 1 + (2 + (2 + (c4 +
        (1 + 1 + 1 + (2 + (c5 + c'))))))))))) := by
    intro τ' c' h'
    apply hpre2
    rw [al_ite1 hw hs6, trC, den_seq_ok s7, den_seq_ok s8, h']
  have harr : ∀ a, a ≠ aE → τ8.arr a = σ.arr a := by
    intro a ha; rw [ha8, show τ7.arr = τ6.arr from rfl, ha6, arr5, ha3, ha2, ha1 a ha]
  rcases hu2 : runP (unifCapped (w := E.w) pp (bitsFor pp) K) ρw q4 with ⟨_ | jj, q5⟩
  · rw [hu2] at hp8 hF8
    have hs8 : τ8.reg sF = 0 := by simpa using hF8
    have hTD : runP (trialDraw (w := E.w) n m h L' k' K) ρw σ.pos = (none, q5) :=
      hTD2 _ (by rw [runP_obind_some ρw _ _ hpr]; exact runP_obind_none ρw _ _ hu2)
    refine ⟨τ8.set atOK 0, _, hpre3 _ _ (by rw [al_ite0 hw hs8, al_set0]), by omega, ?_, ?_, ?_⟩
    · rw [hTD]; simpa using hp8
    · rw [hTD]; simp [TrOut]
    · exact harr
  rw [hu2] at hp8 hF8
  simp only at hp8
  have hs8 : τ8.reg sF = 1 := by simpa using hF8
  have hj8 : τ8.reg sV = jj := hV8 jj (by rw [hu2])
  have hjj : jj < pp := pickSub_sub.runP_unifCapped_lt_gen ρw pp (bitsFor pp) K q4 jj (by rw [hu2])
  have sJ : den E (.seq (.asg atj (.r sV)) (.asg atOK (.k 1))) τ8 = (.ok ((τ8.set atj jj).set atOK 1), 2 + 4) := by
    rw [den_seq_ok (al_mov τ8 atj sV (by rw [hj8]; omega)), hj8, al_set1 _ _ hw]
  have hTD : runP (trialDraw (w := E.w) n m h L' k' K) ρw σ.pos = (some (toFin n M, toFin n Fs, kk, pp, jj), q5) :=
    hTD2 _ (by rw [runP_obind_some ρw _ _ hpr, runP_obind_some ρw _ _ hu2]; rfl)
  have e8 : ∀ y, y ∉ uW → y ≠ atp → (y < 1344 ∨ 1351 < y) → y ≠ atk → y ≠ aqK → τ8.reg y = τ3.reg y := by
    intro y h1 h2 h3 h4 h5
    rw [hf8 y h1, hτ7, St.set_reg, if_neg h2, pw y h3, hτ5, St.set_reg, St.set_reg, if_neg h4, if_neg h5]
  refine ⟨(τ8.set atj jj).set atOK 1, _, hpre3 _ _ (by rw [al_ite1 hw hs8, sJ]), by omega, ?_, ?_, ?_⟩
  · show τ8.pos = _; rw [hTD]; exact hp8
  · rw [hTD]; simp only [TrOut]
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [St.set_reg, St.set_reg, if_neg (by decide), if_neg (by decide),
        e8 _ (by decide) (by decide) (by decide) (by decide) (by decide), hM3, hmask.1]
    · rw [St.set_reg, St.set_reg, if_neg (by decide), if_neg (by decide),
        e8 _ (by decide) (by decide) (by decide) (by decide) (by decide), hF3', hmask.2]
    · rw [St.set_reg, St.set_reg, if_neg (by decide), if_neg (by decide), hf8 _ (by decide), hτ7, St.set_reg,
        if_neg (by decide), pw _ (by decide), hτ5, St.set_reg, St.set_reg, if_neg (by decide), if_pos rfl]
    · rw [St.set_reg, St.set_reg, if_neg (by decide), if_neg (by decide), hf8 _ (by decide), hτ7, St.set_reg,
        if_pos rfl]
    · rw [St.set_reg, St.set_reg, if_neg (by decide), if_pos rfl]
  · exact harr

end

end SS.Fast.Impl.HL
