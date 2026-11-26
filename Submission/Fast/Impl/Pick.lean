import Submission.Fast.Impl.Vec
import Submission.Fast.Impl.PickMath

/-!
# Utilities (array fill) and the subset picker on the machine
-/

open SS.Prob SS.Prob.Prog

namespace SS.Fast.Impl

scoped notation "kN" => (100 : ℕ)
scoped notation "kC" => (101 : ℕ)
scoped notation "kM" => (102 : ℕ)
scoped notation "kB" => (103 : ℕ)
scoped notation "kQ" => (104 : ℕ)
scoped notation "kX" => (105 : ℕ)
scoped notation "kCnt" => (106 : ℕ)
scoped notation "kF" => (107 : ℕ)
scoped notation "kE" => (108 : ℕ)
scoped notation "kT" => (109 : ℕ)

/-! ### Filling an array -/

/-- `arr a [x] := reg v` for `x` from `reg i` while `x < reg e`. -/
def fillBody (a v i : ℕ) : Stmt := .seq (.st a i v) (inc i)

section
variable (E : Env)

theorem fill_loop (a v i e n V : ℕ) (hie : i ≠ e) (hiv : i ≠ v) (hi1 : i ≠ 1) (hn : n < 2 ^ E.w)
    (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) :
    ∀ (j : ℕ) (σ : St), σ.reg 1 = 1 → σ.reg e = n → σ.reg v = V → σ.reg i + j = n →
      ∃ σ', Ok E (.loop i e (fillBody a v i)) σ σ' (6 * j + 2) ∧ σ'.pos = σ.pos ∧
        (∀ x, σ.reg i ≤ x → x < n → σ'.arr a x = V) ∧ (∀ x, (x < σ.reg i ∨ n ≤ x) → σ'.arr a x = σ.arr a x) ∧
        FrameA [i] [a] σ σ'
  | 0, σ, _, he, _, hj => ⟨σ, Ok.loop_exit (by rw [he]; omega), rfl, fun x h1 h2 => by omega,
      fun _ _ => rfl, FrameA.refl _ _ _⟩
  | j + 1, σ, h1, he, hv, hj => by
    set x0 := σ.reg i with hx0
    set σ2 := (σ.setA a x0 V).set i (x0 + 1) with hσ2
    have hB : Ok E (fillBody a v i) σ σ2 4 := by
      unfold fillBody
      refine Ok.mono (Ok.seq (Ok.congr (σ₂ := σ.setA a x0 V) (Ok.st a i v σ ?_) (by rw [hv])) (Ok.op' E ?_))
        (by omega)
      · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hA
      · simp only [St.setA_reg, St.set_reg, if_neg (Ne.symm hi1), h1, ← hx0, hσ2]
        rw [opv_add (show x0 + 1 < 2 ^ E.w by omega)]
    obtain ⟨σ', h', hp', hin, hout, hf'⟩ := fill_loop a v i e n V hie hiv hi1 hn hA j σ2
      (by simp [hσ2, h1, hi1.symm]) (by simp [hσ2, he, hie.symm]) (by simp [hσ2, hv, hiv.symm])
      (by simp [hσ2]; omega)
    have hI2 : σ2.reg i = x0 + 1 := by simp [hσ2]
    refine ⟨σ', Ok.mono (Ok.loop_step (by rw [he]; omega) hB h') (by rw [Nat.mul_succ]; omega),
      by rw [hp']; simp [hσ2], fun x hx1 hx2 => ?_, fun x hx => ?_,
      FrameA.trans (FrameA.trans (FrameA.setA (by simp) _ _) (FrameA.set (by simp) _)) hf'⟩
    · rcases Nat.lt_or_ge x (x0 + 1) with h | h
      · rw [hout x (by omega)]; simp [hσ2, show x = x0 by omega]
      · exact hin x (by omega) hx2
    · rw [hout x (by omega)]; simp [hσ2]; intro h; omega

end

/-! ### Finding `nth G d` by a counting scan -/

def cntG (G : Finset ℕ) (x : ℕ) : ℕ := ((List.range x).filter fun y => decide (y ∈ G)).length

def RepSet (ag n : ℕ) (G : Finset ℕ) (σ : St) : Prop := ∀ x < n, σ.arr ag x = if x ∈ G then 1 else 0

def scanBody (ag : ℕ) : Stmt :=
  .seq (.ld kT ag kX) (.seq (.ite 0 kT (.ite kCnt uV (inc kCnt) (.seq (mov kF kX) (clr kE))) .skip) (inc kX))

section
variable (E : Env)

theorem scan_loop (ag n d : ℕ) (G : Finset ℕ) (hG : ∀ x ∈ G, x < n) (hd : d < G.card) (hdn : d < n) (hn : n < 2 ^ E.w)
    (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) :
    ∀ (j : ℕ) (σ : St), σ.reg 0 = 0 → σ.reg 1 = 1 → σ.reg uV = d → σ.reg kE = n → RepSet ag n G σ →
      σ.reg kCnt = cntG G (σ.reg kX) → σ.reg kCnt ≤ d → σ.reg kX + j = n →
      ∃ σ', Ok E (.loop kX kE (scanBody ag)) σ σ' (13 * j + 2) ∧ σ'.pos = σ.pos ∧ σ'.reg kF ∈ G ∧
        nth G d = σ'.reg kF ∧ Frame [kX, kCnt, kF, kE, kT] σ σ'
  | 0, σ, _, _, _, _, _, hc, hcd, hj => by
    exfalso
    rw [hc, show σ.reg kX = n by omega, cntG, length_filter_range_mem G n hG] at hcd
    omega
  | j + 1, σ, h0, h1, hV, hE, hR, hc, hcd, hj => by
    set x := σ.reg kX with hx
    clear_value x
    have hxn : x < n := by omega
    have hx1 : x + 1 < 2 ^ E.w := by omega
    have hx0 : x + 0 < 2 ^ E.w := by omega
    have h00 : 0 + 0 < 2 ^ E.w := by omega
    have hcx : σ.reg kCnt < 2 ^ E.w := by omega
    have hld : E.A * (σ.reg kX + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
    set σ1 := σ.set kT (σ.arr ag x) with hσ1
    have hL1 : Ok E (.ld kT ag kX) σ σ1 3 := Ok.congr (Ok.ld kT ag kX σ hld) (by rw [← hx])
    have hT1 : σ1.reg kT = if x ∈ G then 1 else 0 := by simp [hσ1, hR x hxn]
    by_cases hm : x ∈ G
    · rw [if_pos hm] at hT1
      by_cases hlt : σ.reg kCnt < d
      · -- a member before the target: count it
        set σ3 := (σ1.set kCnt (σ.reg kCnt + 1)).set kX (x + 1) with hσ3
        have hB : Ok E (scanBody ag) σ σ3 9 := by
          unfold scanBody
          refine Ok.mono (Ok.seq hL1 (Ok.seq (Ok.iteT ?_ (Ok.iteT ?_ (Ok.op' E rfl))) (Ok.op' E ?_))) (by omega)
          · rw [hT1]; simp [hσ1, h0]
          · simp [hσ1, hV, hlt]
          · simp [hσ3, hσ1, h1, ← hx, opv_add (show σ.reg kCnt + 1 < 2 ^ E.w by omega),
              opv_add hx1]
        obtain ⟨σ', h', hp', hm', hn', hf'⟩ := scan_loop ag n d G hG hd hdn hn hA j σ3
          (by simp [hσ3, hσ1, h0]) (by simp [hσ3, hσ1, h1]) (by simp [hσ3, hσ1, hV])
          (by simp [hσ3, hσ1, hE]) (fun y hy => by simp [hσ3, hσ1]; exact hR y hy)
          (by simp [hσ3, hσ1, ← hx, cntG, length_filter_range_succ, hm]; rw [hc]; rfl)
          (by simp [hσ3, hσ1, ← hx]; omega) (by simp [hσ3, hσ1, ← hx]; omega)
        refine ⟨σ', Ok.mono (Ok.loop_step (by rw [hE]; omega) hB h') (by rw [Nat.mul_succ]; omega),
          by rw [hp']; simp [hσ3, hσ1], hm', hn', Frame.trans ?_ hf'⟩
        refine ⟨by simp [hσ3, hσ1], fun y hy => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        simp [hσ3, hσ1, hy.1, hy.2.1, hy.2.2.2.2]
      · -- the target
        have hcd' : σ.reg kCnt = d := by omega
        set σ3 := ((σ1.set kF x).set kE 0).set kX (x + 1) with hσ3
        have hB : Ok E (scanBody ag) σ σ3 11 := by
          unfold scanBody
          refine Ok.mono (Ok.seq hL1 (Ok.seq (Ok.iteT ?_ (Ok.iteF ?_ (Ok.seq (Ok.op' E rfl) (Ok.op' E rfl))))
            (Ok.op' E ?_))) (by omega)
          · rw [hT1]; simp [hσ1, h0]
          · simp [hσ1, hV, hcd']
          · simp [hσ3, hσ1, h0, h1, ← hx, opv_add hx0,
              opv_add h00, opv_add hx1]
        refine ⟨σ3, Ok.mono (Ok.loop_step (by rw [hE]; omega) hB (Ok.loop_exit (by simp [hσ3]))) (by omega),
          by simp [hσ3, hσ1], by simp [hσ3]; exact hm, ?_, ?_⟩
        · simp [hσ3]
          rw [← hcd', hc]; exact nth_eq_scan G n x hG hm
        · refine ⟨by simp [hσ3, hσ1], fun y hy => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
          simp [hσ3, hσ1, hy.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2]
    · rw [if_neg hm] at hT1
      set σ3 := σ1.set kX (x + 1) with hσ3
      have hB : Ok E (scanBody ag) σ σ3 7 := by
        unfold scanBody
        refine Ok.mono (Ok.seq hL1 (Ok.seq (Ok.iteF ?_ (Ok.skip (E := E) _)) (Ok.op' E ?_))) (by omega)
        · rw [hT1]; simp [hσ1, h0]
        · simp [hσ3, hσ1, h1, ← hx, opv_add hx1]
      obtain ⟨σ', h', hp', hm', hn', hf'⟩ := scan_loop ag n d G hG hd hdn hn hA j σ3
        (by simp [hσ3, hσ1, h0]) (by simp [hσ3, hσ1, h1]) (by simp [hσ3, hσ1, hV])
        (by simp [hσ3, hσ1, hE]) (fun y hy => by simp [hσ3, hσ1]; exact hR y hy)
        (by simp [hσ3, hσ1, ← hx, cntG, length_filter_range_succ, hm]; rw [hc]; rfl)
        (by simp [hσ3, hσ1, ← hx]; omega) (by simp [hσ3, hσ1, ← hx]; omega)
      refine ⟨σ', Ok.mono (Ok.loop_step (by rw [hE]; omega) hB h') (by rw [Nat.mul_succ]; omega),
        by rw [hp']; simp [hσ3, hσ1], hm', hn', Frame.trans ?_ hf'⟩
      refine ⟨by simp [hσ3, hσ1], fun y hy => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp [hσ3, hσ1, hy.1, hy.2.2.2.2]

end

/-! ### `bitsFor` by doubling -/

def bitsBody : Stmt := .seq (.op .add kQ kQ kQ) (inc kB)
def bitsCode : Stmt := .seq (.op .add kB 1 0) (.seq (.op .add kQ 1 1) (.loop kQ kC bitsBody))

section
variable (E : Env)

theorem bits_loop (c : ℕ) (hc : 2 * c < 2 ^ E.w) :
    ∀ (j L : ℕ) (σ : St), σ.reg 1 = 1 → σ.reg kC = c → σ.reg kQ = 2 ^ L → σ.reg kB = L → 1 ≤ L →
      (L = 1 ∨ 2 ^ (L - 1) < c) → c ≤ 2 ^ (L + j) →
      ∃ σ', Ok E (.loop kQ kC bitsBody) σ σ' (4 * j + 2) ∧ σ'.pos = σ.pos ∧ σ'.reg kB = bitsFor c ∧
        Frame [kQ, kB] σ σ'
  | 0, L, σ, _, hC, hQ, hB, hL, hlo, hcj =>
    ⟨σ, Ok.loop_exit (by rw [hC, hQ]; simpa using hcj), rfl, by rw [hB]; exact (bitsFor_eq c L hL (by simpa using hcj) hlo).symm,
      Frame.refl _ _⟩
  | j + 1, L, σ, h1, hC, hQ, hB, hL, hlo, hcj => by
    by_cases hlt : 2 ^ L < c
    · have hLw : L + 1 < 2 ^ E.w := by
        have := Nat.lt_two_pow_self (n := L); omega
      set σ2 := (σ.set kQ (2 ^ (L + 1))).set kB (L + 1) with hσ2
      have hBd : Ok E bitsBody σ σ2 2 := by
        unfold bitsBody
        refine Ok.seq (Ok.op' E rfl) (Ok.op' E ?_)
        simp [hσ2, hQ, hB, h1, opv_add (show 2 ^ L + 2 ^ L < 2 ^ E.w by omega),
            opv_add (show L + 1 < 2 ^ E.w by omega), pow_succ]; ring
      obtain ⟨σ', h', hp', hb', hf'⟩ := bits_loop c hc j (L + 1) σ2 (by simp [hσ2, h1]) (by simp [hσ2, hC])
        (by simp [hσ2]) (by simp [hσ2]) (by omega) (Or.inr (by simpa using hlt)) (by rw [show L + 1 + j = L + (j + 1) by omega]; exact hcj)
      refine ⟨σ', Ok.mono (Ok.loop_step (by rw [hC, hQ]; exact hlt) hBd h') (by omega), by rw [hp']; simp [hσ2], hb',
        Frame.trans ⟨by simp [hσ2], fun y hy => ?_⟩ hf'⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp [hσ2, hy.1, hy.2]
    · exact ⟨σ, Ok.mono (Ok.loop_exit (by rw [hC, hQ]; exact hlt)) (by omega), rfl,
        by rw [hB]; exact (bitsFor_eq c L hL (by omega) hlo).symm, Frame.refl _ _⟩

/-- `kB := bitsFor c`, cost at most `4 bitsFor c + 6`. -/
theorem bits_code (c : ℕ) (hc : 2 * c < 2 ^ E.w) (hw : 4 ≤ 2 ^ E.w) (σ : St) (h0 : σ.reg 0 = 0)
    (h1 : σ.reg 1 = 1) (hC : σ.reg kC = c) :
    ∃ σ', Ok E bitsCode σ σ' (4 * bitsFor c + 6) ∧ σ'.pos = σ.pos ∧ σ'.reg kB = bitsFor c ∧ Frame [kQ, kB] σ σ' := by
  set σ2 := (σ.set kB 1).set kQ 2 with hσ2
  have hle := bitsFor_le c
  obtain ⟨σ', h', hp', hb', hf'⟩ := bits_loop E c hc (bitsFor c) 1 σ2 (by simp [hσ2, h1]) (by simp [hσ2, hC])
    (by simp [hσ2]) (by simp [hσ2]) le_rfl (Or.inl rfl)
    (le_trans hle (Nat.pow_le_pow_right (by norm_num) (by omega)))
  refine ⟨σ', Ok.mono (Ok.seq (Ok.op' E (σ' := σ.set kB 1) ?_) (Ok.seq (Ok.op' E (σ' := σ2) ?_) h')) (by omega),
    by rw [hp']; simp [hσ2], hb', Frame.trans ⟨by simp [hσ2], fun y hy => ?_⟩ hf'⟩
  · simp [h0, h1, opv_add (show 1 + 0 < 2 ^ E.w by omega)]
  · simp [hσ2, h1, opv_add (show 1 + 1 < 2 ^ E.w by omega)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [hσ2, hy.1, hy.2]

end

/-! ### The picker -/

def scanCode (ag : ℕ) : Stmt :=
  .seq (clr kX) (.seq (clr kCnt) (.seq (mov kE kN) (.loop kX kE (scanBody ag))))

def pickBody (ag : ℕ) : Stmt :=
  .seq bitsCode (.seq (mov uM kC) (.seq (mov uL kB) (.seq unifCode
    (.ite 0 uOK (.seq (scanCode ag) (.seq (.st ag kF 0) (.seq (.op .sub kC kC 1) (.op .sub kM kM 1))))
      (clr kM)))))

def pickR : List ℕ := [kQ, kB, uM, uL, uP, uT, uX, uOK, uV, kX, kCnt, kF, kE, kT, kC, kM]

theorem bitsFor_le_succ (c : ℕ) : bitsFor c ≤ c + 1 := by
  unfold bitsFor
  have := Nat.log2_le_self (c - 1)
  omega

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

theorem runP_pickSub_succ (G : Finset ℕ) (m K r : ℕ) :
    runP (Fast.pickSub (w := E.w) G (m + 1) K) ρw r =
      match (runP (unifCapped (w := E.w) G.card (bitsFor G.card) K) ρw r).1 with
      | none => (none, (runP (unifCapped (w := E.w) G.card (bitsFor G.card) K) ρw r).2)
      | some d => ((runP (Fast.pickSub (w := E.w) (G.erase (nth G d)) m K) ρw
            (runP (unifCapped (w := E.w) G.card (bitsFor G.card) K) ρw r).2).1.map (insert (nth G d)),
          (runP (Fast.pickSub (w := E.w) (G.erase (nth G d)) m K) ρw
            (runP (unifCapped (w := E.w) G.card (bitsFor G.card) K) ρw r).2).2) := by
  simp only [Fast.pickSub, runP_bind]
  rcases (runP (unifCapped (w := E.w) G.card (bitsFor G.card) K) ρw r).1 with _ | d
  · rfl
  · simp only [runP_bind, runP_ret]

theorem scan_code (ag n d : ℕ) (G : Finset ℕ) (hG : ∀ x ∈ G, x < n) (hd : d < G.card) (hn : n < 2 ^ E.w)
    (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (σ : St) (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hV : σ.reg uV = d)
    (hN : σ.reg kN = n) (hR : RepSet ag n G σ) :
    ∃ σ', Ok E (scanCode ag) σ σ' (13 * n + 5) ∧ σ'.pos = σ.pos ∧ σ'.reg kF ∈ G ∧ nth G d = σ'.reg kF ∧
      Frame [kX, kCnt, kF, kE, kT] σ σ' := by
  have hGn : G.card ≤ n := by
    have := Finset.card_le_card (show G ⊆ Finset.range n from fun x hx => Finset.mem_range.mpr (hG x hx))
    simpa using this
  have hz : opv E.w .add 0 0 = 0 := opv_add (by omega)
  set σ3 := ((σ.set kX 0).set kCnt 0).set kE n with hσ3
  obtain ⟨σ', h', hp', hm', hn', hf'⟩ := scan_loop E ag n d G hG hd (by omega) hn hA n σ3
    (by simp [hσ3, h0]) (by simp [hσ3, h1]) (by simp [hσ3, hV]) (by simp [hσ3]) (fun y hy => by simp [hσ3]; exact hR y hy)
    (by simp [hσ3, cntG]) (by simp [hσ3]) (by simp [hσ3])
  refine ⟨σ', Ok.mono (Ok.seq (Ok.op' E (σ' := σ.set kX 0) ?_) (Ok.seq (Ok.op' E (σ' := (σ.set kX 0).set kCnt 0) ?_)
    (Ok.seq (Ok.op' E (σ' := σ3) ?_) h'))) (by omega), by rw [hp']; simp [hσ3], hm', hn', Frame.trans ?_ hf'⟩
  · simp [h0, hz]
  · simp [h0, hz]
  · simp [hσ3, hN, h0, opv_add (show n + 0 < 2 ^ E.w by omega)]
  · refine ⟨by simp [hσ3], fun y hy => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [hσ3, hy.1, hy.2.1, hy.2.2.2.1]

theorem pow_bitsFor_le (c : ℕ) : 2 ^ bitsFor c ≤ 2 * c + 2 := by
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h; simp [bitsFor]
  · have := bitsFor_ge c h; omega

/-- The picker's output: the picked set `S ⊆ G`, with `G \ S` left in the membership array. -/
def PickOut (ag n : ℕ) (G : Finset ℕ) (o : Option (Finset ℕ)) (σ : St) : Prop :=
  match o with
  | none => σ.reg uOK = 0
  | some S => σ.reg uOK = 1 ∧ S ⊆ G ∧ RepSet ag n (G \ S) σ

theorem frame_get {R : List ℕ} {σ σ' : St} (h : Frame R σ σ') (x : ℕ) (hx : x ∉ R) : σ'.reg x = σ.reg x := h.2 x hx

include hρ in
theorem pick_loop (ag n K : ℕ) (hK : K < 2 ^ E.w) (hn4 : 4 * n + 4 < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) :
    ∀ (m : ℕ) (G : Finset ℕ) (σ : St), m < 2 ^ E.w → (∀ x ∈ G, x < n) → σ.reg 0 = 0 → σ.reg 1 = 1 → σ.reg uK = K →
      σ.reg kN = n → σ.reg kC = G.card → σ.reg kM = m → σ.reg uOK = 1 → RepSet ag n G σ →
      ∃ σ', Ok E (.loop 0 kM (pickBody ag)) σ σ' ((17 * n + 10 * K + 40) * m + 2) ∧
        σ'.pos = (runP (Fast.pickSub (w := E.w) G m K) ρw σ.pos).2 ∧
        PickOut ag n G (runP (Fast.pickSub (w := E.w) G m K) ρw σ.pos).1 σ' ∧ FrameA pickR [ag] σ σ'
  | 0, G, σ, _, _, h0, _, _, _, _, hM, hOK, hR =>
    ⟨σ, Ok.loop_exit (by rw [hM, h0]; omega), by simp [Fast.pickSub],
      by simp [Fast.pickSub, PickOut, hOK]; exact hR, FrameA.refl _ _ _⟩
  | m + 1, G, σ, hmw, hG, h0, h1, hK', hN, hC, hM, hOK, hR => by
    have hGn : G.card ≤ n := by
      have := Finset.card_le_card (show G ⊆ Finset.range n from fun x hx => Finset.mem_range.mpr (hG x hx))
      simpa using this
    set c := G.card with hc
    have hbc := pow_bitsFor_le c
    have hbs := bitsFor_le_succ c
    -- bitsFor
    obtain ⟨σ1, hb1, hp1, hB1, hf1⟩ := bits_code E c (by omega) (by omega) σ h0 h1 hC
    have g1 : ∀ y, y ≠ kQ → y ≠ kB → σ1.reg y = σ.reg y := fun y a b => frame_get hf1 y (by simp [a, b])
    set σ3 := (σ1.set uM c).set uL (bitsFor c) with hσ3
    have hm1 : Ok E (mov uM kC) σ1 (σ1.set uM c) 1 := Ok.op' E (by
      simp [g1 kC (by decide) (by decide), hC, g1 0 (by decide) (by decide), h0,
        opv_add (show c + 0 < 2 ^ E.w by omega)])
    have hm2 : Ok E (mov uL kB) (σ1.set uM c) σ3 1 := Ok.op' E (by
      simp [hσ3, g1 0 (by decide) (by decide), h0, hB1, opv_add (show bitsFor c + 0 < 2 ^ E.w by omega)])
    have g3 : ∀ y, y ≠ kQ → y ≠ kB → y ≠ uM → y ≠ uL → σ3.reg y = σ.reg y := fun y a b c' d => by
      simp [hσ3, c', d]; exact g1 y a b
    -- the draw
    obtain ⟨σ4, hu4, hp4, ho4, hf4⟩ := unif_code E ρw hρ c (bitsFor c) K hK (by omega) (by omega) σ3
      (by rw [g3 0 (by decide) (by decide) (by decide) (by decide), h0])
      (by rw [g3 1 (by decide) (by decide) (by decide) (by decide), h1]) (by simp [hσ3])
      (by simp [hσ3]) (by rw [g3 uK (by decide) (by decide) (by decide) (by decide), hK'])
    have g4 : ∀ y, y ∉ pickR → σ4.reg y = σ.reg y := fun y hy => by
      rw [frame_get hf4 y (fun h => hy (by simp [pickR] at h ⊢; tauto))]
      exact g3 y (fun h => hy (by simp [pickR, h])) (fun h => hy (by simp [pickR, h]))
        (fun h => hy (by simp [pickR, h])) (fun h => hy (by simp [pickR, h]))
    have r40 : σ4.reg 0 = 0 := by rw [g4 0 (by decide)]; exact h0
    have r41 : σ4.reg 1 = 1 := by rw [g4 1 (by decide)]; exact h1
    have r4C : σ4.reg kC = c := by
      rw [frame_get hf4 kC (by decide), g3 kC (by decide) (by decide) (by decide) (by decide), hC]
    have r4M : σ4.reg kM = m + 1 := by
      rw [frame_get hf4 kM (by decide), g3 kM (by decide) (by decide) (by decide) (by decide), hM]
    have a4 : σ4.arr = σ.arr := by rw [hf4.1]; simp [hσ3, hf1.1]
    have hF4 : FrameA pickR [ag] σ σ4 := ⟨fun a _ => by rw [a4], fun y hy => g4 y hy⟩
    have hp3 : σ3.pos = σ.pos := by simp [hσ3, hp1]
    rw [hp3] at ho4 hp4
    have hpos4 : σ4.pos = (runP (unifCapped (w := E.w) c (bitsFor c) K) ρw σ.pos).2 := hp4
    rw [runP_pickSub_succ, ← hc]
    revert ho4
    rcases hr : (runP (unifCapped (w := E.w) c (bitsFor c) K) ρw σ.pos).1 with _ | d
    · intro ho4
      simp only [OptOut] at ho4
      have hB : Ok E (pickBody ag) σ (σ4.set kM 0) (4 * bitsFor c + 6 + (1 + (1 + (10 * K + 5 + (1 + 2))))) := by
        unfold pickBody
        refine Ok.seq hb1 (Ok.seq hm1 (Ok.seq hm2 (Ok.seq hu4 (Ok.iteF (by rw [ho4, r40]; omega) (Ok.op' E ?_)))))
        simp [r40, opv_add (show 0 + 0 < 2 ^ E.w by omega)]
      refine ⟨σ4.set kM 0, Ok.mono (Ok.loop_step (by rw [hM, h0]; omega) hB (Ok.loop_exit (by simp [r40])))
        ?_, by simp [hpos4], by simp [PickOut, ho4], FrameA.trans hF4 (FrameA.set (by simp [pickR]) _)⟩
      have : 17 * n + 10 * K + 40 ≤ (17 * n + 10 * K + 40) * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · intro ho4
      simp only [OptOut] at ho4
      have hdc : d < c := unifCapped_lt E ρw _ _ _ _ _ hr
      obtain ⟨σ5, hs5, hp5, hx5, hn5, hf5⟩ := scan_code E ag n d G hG hdc (by omega) hA σ4 r40 r41 ho4.2
        (by rw [g4 kN (by decide), hN]) (fun y hy => by rw [a4]; exact hR y hy)
      set x := σ5.reg kF with hx
      have hxn : x < n := hG x hx5
      have g5 : ∀ y, y ∉ pickR → σ5.reg y = σ.reg y := fun y hy => by
        rw [frame_get hf5 y (fun h => hy (by simp [pickR] at h ⊢; tauto))]; exact g4 y hy
      have r50 : σ5.reg 0 = 0 := by rw [g5 0 (by decide)]; exact h0
      have r51 : σ5.reg 1 = 1 := by rw [g5 1 (by decide)]; exact h1
      have r5C : σ5.reg kC = c := by rw [frame_get hf5 kC (by decide)]; exact r4C
      have r5M : σ5.reg kM = m + 1 := by rw [frame_get hf5 kM (by decide)]; exact r4M
      set σ8 := ((σ5.setA ag x 0).set kC (c - 1)).set kM m with hσ8
      have hB : Ok E (pickBody ag) σ σ8 (4 * bitsFor c + 13 * n + 10 * K + 27) := by
        unfold pickBody
        refine Ok.mono (Ok.seq hb1 (Ok.seq hm1 (Ok.seq hm2 (Ok.seq hu4 (Ok.iteT (by rw [ho4.1, r40]; omega)
          (Ok.seq hs5 (Ok.seq (Ok.congr (σ₂ := σ5.setA ag x 0) (Ok.st ag kF 0 σ5
            (le_trans (Nat.mul_le_mul_left _ (by omega)) hA)) (by rw [r50]))
          (Ok.seq (Ok.op' E rfl) (Ok.op' E ?_))))))))) (by omega)
        simp [hσ8, r5C, r5M, r51, opv_sub (show 1 ≤ c by omega) (show c < 2 ^ E.w by omega),
          opv_sub (show 1 ≤ m + 1 by omega) hmw]
      have g8 : ∀ y, y ∉ pickR → σ8.reg y = σ.reg y := fun y hy => by
        have a : y ≠ kC := fun h => hy (by simp [pickR, h])
        have b : y ≠ kM := fun h => hy (by simp [pickR, h])
        simp [hσ8, a, b]; exact g5 y hy
      have hxG : x ∈ G := hx5
      have hcard : (G.erase x).card = c - 1 := by rw [Finset.card_erase_of_mem hxG]
      have hOK8 : σ8.reg uOK = 1 := by
        simp [hσ8]; rw [frame_get hf5 uOK (by decide)]; exact ho4.1
      have hR8 : RepSet ag n (G.erase x) σ8 := fun y hy => by
        simp only [hσ8, St.set_arr, St.setA_arr]
        rw [hf5.1, a4]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [hyx, hR y hy]
      obtain ⟨σ', h', hp', ho', hf'⟩ := pick_loop ag n K hK hn4 hA m (G.erase x) σ8 (by omega)
        (fun y hy => hG y (Finset.mem_of_mem_erase hy)) (by rw [g8 0 (by decide), h0]) (by rw [g8 1 (by decide), h1])
        (by rw [g8 uK (by decide), hK']) (by rw [g8 kN (by decide), hN]) (by simp [hσ8, hcard])
        (by simp [hσ8]) hOK8 hR8
      have hpos8 : σ8.pos = (runP (unifCapped (w := E.w) c (bitsFor c) K) ρw σ.pos).2 := by
        simp [hσ8]; rw [hp5, hpos4]
      dsimp only
      rw [hn5, ← hpos8]
      refine ⟨σ', Ok.mono (Ok.loop_step (by rw [hM, h0]; omega) hB h') (by rw [Nat.mul_succ]; omega), hp', ?_,
        FrameA.trans (FrameA.trans hF4 (FrameA.trans (Frame.mono hf5 (by decide)).toA
          (FrameA.trans (FrameA.setA (by simp) _ _) (FrameA.trans (FrameA.set (by simp [pickR]) _)
            (FrameA.set (by simp [pickR]) _))))) hf'⟩
      revert ho'
      rcases (runP (Fast.pickSub (w := E.w) (G.erase x) m K) ρw σ8.pos).1 with _ | S
      · simp [PickOut]
      · intro ho'
        simp only [PickOut, Option.map_some] at ho' ⊢
        refine ⟨ho'.1, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with h | h
          · rw [h]; exact hxG
          · exact Finset.mem_of_mem_erase (ho'.2.1 h)
        · have e : G.erase x \ S = G \ insert x S := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
          rw [← e]; exact ho'.2.2

def pickCode (ag : ℕ) : Stmt :=
  .seq (clr kX) (.seq (.loop kX kN (fillBody ag 1 kX)) (.seq (mov kC kN) (.seq (.op .shr kM kN 1)
    (.seq (.op .add uOK 1 0) (.loop 0 kM (pickBody ag))))))

include hρ in
/-- The picker block: `pickSub (range n) (n/2) K`; the complement of the picked set is left in array `ag`. -/
theorem pick_code (ag n K : ℕ) (hK : K < 2 ^ E.w) (hn4 : 4 * n + 4 < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (σ : St) (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hK' : σ.reg uK = K) (hN : σ.reg kN = n) :
    ∃ σ', Ok E (pickCode ag) σ σ' ((17 * n + 10 * K + 40) * (n / 2) + 6 * n + 10) ∧
      σ'.pos = (runP (Fast.pickSub (w := E.w) (Finset.range n) (n / 2) K) ρw σ.pos).2 ∧
      PickOut ag n (Finset.range n) (runP (Fast.pickSub (w := E.w) (Finset.range n) (n / 2) K) ρw σ.pos).1 σ' ∧
      FrameA pickR [ag] σ σ' := by
  set σ0 := σ.set kX 0 with hσ0
  obtain ⟨σ1, hf, hp1, hin, -, hF1⟩ := fill_loop E ag 1 kX kN n 1 (by decide) (by decide) (by decide) (by omega) hA
    n σ0 (by simp [hσ0, h1]) (by simp [hσ0, hN]) (by simp [hσ0, h1]) (by simp [hσ0])
  have g1 : ∀ y, y ≠ kX → σ1.reg y = σ.reg y := fun y hy => by
    rw [hF1.2 y (by simp [hy])]; simp [hσ0, hy]
  set σ4 := ((σ1.set kC n).set kM (n / 2)).set uOK 1 with hσ4
  have g4 : ∀ y, y ∉ pickR → σ4.reg y = σ.reg y := fun y hy => by
    have a : y ≠ kC := fun h => hy (by simp [pickR, h])
    have b : y ≠ kM := fun h => hy (by simp [pickR, h])
    have c : y ≠ uOK := fun h => hy (by simp [pickR, h])
    have d : y ≠ kX := fun h => hy (by simp [pickR, h])
    simp [hσ4, a, b, c]; exact g1 y d
  obtain ⟨σ', h', hp', ho', hf'⟩ := pick_loop E ρw hρ ag n K hK hn4 hA (n / 2) (Finset.range n) σ4 (by omega)
    (fun y hy => Finset.mem_range.mp hy) (by rw [g4 0 (by decide), h0]) (by rw [g4 1 (by decide), h1])
    (by rw [g4 uK (by decide), hK']) (by rw [g4 kN (by decide), hN]) (by simp [hσ4]) (by simp [hσ4]) (by simp [hσ4])
    (fun y hy => by simp [hσ4]; rw [hin y (by simp [hσ0]) hy]; simpa using hy)
  have hpos : σ4.pos = σ.pos := by simp [hσ4, hp1, hσ0]
  refine ⟨σ', Ok.mono (Ok.seq (Ok.op' E (σ' := σ0) ?_) (Ok.seq hf (Ok.seq (Ok.op' E (σ' := σ1.set kC n) ?_)
    (Ok.seq (Ok.op' E (σ' := (σ1.set kC n).set kM (n / 2)) ?_) (Ok.seq (Ok.op' E (σ' := σ4) ?_) h'))))) (by omega),
    by rw [hp', hpos], by rw [← hpos]; exact ho', FrameA.trans ?_ hf'⟩
  · simp [hσ0, h0, opv_add (show 0 + 0 < 2 ^ E.w by omega)]
  · simp [g1 kN (by decide), g1 0 (by decide), hN, h0, opv_add (show n + 0 < 2 ^ E.w by omega)]
  · simp [g1 kN (by decide), g1 1 (by decide), hN, h1, opv_shr]
  · simp [hσ4, g1 1 (by decide), g1 0 (by decide), h1, h0, opv_add (show 1 + 0 < 2 ^ E.w by omega)]
  · exact ⟨fun a ha => by simp [hσ4]; rw [hF1.1 a ha]; simp [hσ0],
      fun y hy => g4 y hy⟩

end

end SS.Fast.Impl
