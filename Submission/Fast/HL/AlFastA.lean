import Submission.Fast.HL.AlOut
import Submission.Fast.HL.ChkPre
import Submission.Fast.HL.Sort
import Submission.Fast.HL.Search

/-!
# Fast alias output, part A: amortized loops, the split index lists

* `repD_am`, `rep_am`: counted loops whose step costs are bounded up to a potential `e` (amortized).
* `g3C aGA aGB`: with `Mm` in `apM`, `n` in `afN` and bounds `a1 ≤ b1 ≤ b2` in `fA1 fB1 fB2`, writes
  `lsA Mm a1 b1 n` (indices outside `M` whose rank among the non-`M` indices is in `[a1, b1)`) into `aGA` and
  `lsB Mm b1 b2 n` (indices in `M`, or of rank in `[b1, b2)`) into `aGB`, lengths in `fNA`, `fNB`.
Registers 1600–1606.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "fJ" => (1600 : ℕ)
scoped notation "fCn" => (1601 : ℕ)
scoped notation "fA1" => (1602 : ℕ)
scoped notation "fB1" => (1603 : ℕ)
scoped notation "fB2" => (1604 : ℕ)
scoped notation "fNA" => (1605 : ℕ)
scoped notation "fNB" => (1606 : ℕ)

section
variable {E : Env}

/-- Amortized counted loop: step costs bounded up to a potential. -/
theorem repD_am (f : St → R × ℕ) (c N C : ℕ) (e : ℕ → ℕ) (I : ℕ → St → Prop)
    (hstep : ∀ k < N, ∀ τ, I k τ → ∃ τ' c1, f (τ.set c k) = (.ok τ', c1) ∧ c1 + e k ≤ C + e (k + 1) ∧ I (k + 1) τ') :
    ∀ r k τ, k + r = N → I k τ →
      ∃ τ' c', repD f c r k τ = (.ok (τ'.set c N), c') ∧ c' + e k ≤ r * (C + 3) + 2 + e N ∧ I N τ'
  | 0, k, τ, hk, hI => ⟨τ, 2, by simp only [repD]; rw [show k = N by omega],
      by rw [show k = N by omega]; omega, by rw [← show k = N by omega]; exact hI⟩
  | r + 1, k, τ, hk, hI => by
    obtain ⟨τ1, c1, hf, hc1, hI1⟩ := hstep k (by omega) τ hI
    obtain ⟨τ', c', hr, hc', hI'⟩ := repD_am f c N C e I hstep r (k + 1) τ1 (by omega) hI1
    refine ⟨τ', c1 + 3 + c', ?_, ?_, hI'⟩
    · simp only [repD, hf, hr]
    · have : (r + 1) * (C + 3) = r * (C + 3) + (C + 3) := by ring
      omega

theorem rep_am {s : Cm} {c n : ℕ} {σ : St} (hN : σ.reg n < 2 ^ E.w) (C : ℕ) (e : ℕ → ℕ) (I : ℕ → St → Prop)
    (hI0 : I 0 σ)
    (hstep : ∀ k < σ.reg n, ∀ τ, I k τ → ∃ τ' c1, den E s (τ.set c k) = (.ok τ', c1) ∧ c1 + e k ≤ C + e (k + 1) ∧
      I (k + 1) τ') :
    ∃ τ c', den E (.rep c n s) σ = (.ok (τ.set c (σ.reg n)), c') ∧ c' + e 0 ≤ σ.reg n * (C + 3) + 3 + e (σ.reg n) ∧
      I (σ.reg n) τ := by
  obtain ⟨τ, c', hr, hc, hI⟩ := repD_am (den E s) c (σ.reg n) C e I hstep (σ.reg n) 0 σ (by omega) hI0
  refine ⟨τ, 1 + c', ?_, by omega, hI⟩
  simp only [den, if_pos hN, hr]

end

/-! ## The split index lists -/

def lsA (Mm a1 b1 N : ℕ) : List ℕ :=
  (List.range N).filter fun j => !Mm.testBit j && decide (a1 ≤ nmC Mm j) && decide (nmC Mm j < b1)
def lsB (Mm b1 b2 N : ℕ) : List ℕ :=
  (List.range N).filter fun j => Mm.testBit j || (decide (b1 ≤ nmC Mm j) && decide (nmC Mm j < b2))

theorem lsA_succ (Mm a1 b1 N : ℕ) : lsA Mm a1 b1 (N + 1) =
    lsA Mm a1 b1 N ++ (if (!Mm.testBit N && decide (a1 ≤ nmC Mm N) && decide (nmC Mm N < b1)) then [N] else []) := by
  unfold lsA; rw [List.range_succ, List.filter_append]; split_ifs with h <;> simp [h]

theorem lsB_succ (Mm b1 b2 N : ℕ) : lsB Mm b1 b2 (N + 1) =
    lsB Mm b1 b2 N ++ (if (Mm.testBit N || (decide (b1 ≤ nmC Mm N) && decide (nmC Mm N < b2))) then [N] else []) := by
  unfold lsB; rw [List.range_succ, List.filter_append]; split_ifs with h <;> simp [h]

theorem mem_lsA (Mm a1 b1 N j : ℕ) : j ∈ lsA Mm a1 b1 N ↔ j < N ∧ Mm.testBit j = false ∧ a1 ≤ nmC Mm j ∧ nmC Mm j < b1 := by
  simp [lsA]; tauto

theorem mem_lsB (Mm b1 b2 N j : ℕ) : j ∈ lsB Mm b1 b2 N ↔ j < N ∧ (Mm.testBit j = true ∨ (b1 ≤ nmC Mm j ∧ nmC Mm j < b2)) := by
  simp [lsB]

theorem lsA_len_le (Mm a1 b1 N : ℕ) : (lsA Mm a1 b1 N).length ≤ N := (List.length_filter_le _ _).trans (by simp)
theorem lsB_len_le (Mm b1 b2 N : ℕ) : (lsB Mm b1 b2 N).length ≤ N := (List.length_filter_le _ _).trans (by simp)
theorem lsA_nodup (Mm a1 b1 N : ℕ) : (lsA Mm a1 b1 N).Nodup := List.nodup_range.filter _
theorem lsB_nodup (Mm b1 b2 N : ℕ) : (lsB Mm b1 b2 N).Nodup := List.nodup_range.filter _
theorem lsA_lt (Mm a1 b1 N : ℕ) : ∀ g ∈ lsA Mm a1 b1 N, g < N := fun g hg => ((mem_lsA _ _ _ _ _).mp hg).1
theorem lsB_lt (Mm b1 b2 N : ℕ) : ∀ g ∈ lsB Mm b1 b2 N, g < N := fun g hg => ((mem_lsB _ _ _ _ _).mp hg).1

def fput (a ri : ℕ) : Cm := .seq (.sto a (.r ri) (.r fJ)) (.asg ri (.bin .add (.r ri) (.k 1)))

def g3In (aGA aGB : ℕ) : Cm :=
  .ite (.r fCn) (.r fA1) .skip (.ite (.r fCn) (.r fB1) (fput aGA fNA) (.ite (.r fCn) (.r fB2) (fput aGB fNB) .skip))

def g3Body (aGA aGB : ℕ) : Cm :=
  .ite (.k 0) (bitE (.r apM) (.r fJ)) (fput aGB fNB) (.seq (g3In aGA aGB) (.asg fCn (.bin .add (.r fCn) (.k 1))))

def g3C (aGA aGB : ℕ) : Cm :=
  .seq (.asg fCn (.k 0)) (.seq (.asg fNA (.k 0)) (.seq (.asg fNB (.k 0)) (.rep fJ afN (g3Body aGA aGB))))

section
variable {E : Env}

theorem fput_den (a ri : ℕ) (σ : St) (hi : σ.reg ri + 1 < 2 ^ E.w) (hj : σ.reg fJ < 2 ^ E.w)
    (hA : E.A * (σ.reg ri + 1) ≤ 2 ^ (E.w - 1)) (hne : ri ≠ fJ) :
    den E (fput a ri) σ = (.ok ((σ.setA a (σ.reg ri) (σ.reg fJ)).set ri (σ.reg ri + 1)), 11) := by
  rw [fput, den_seq_ok (al_sto σ a ri fJ (by omega) hj hA), al_inc _ ri (by simpa using hi)]; simp

/-- The state of the split-list loop after `j` passes (only what changes). -/
def G3Inv (aGA aGB : ℕ) (Mm a1 b1 b2 : ℕ) (j : ℕ) (τ : St) : Prop :=
  τ.reg fCn = nmC Mm j ∧ τ.reg fNA = (lsA Mm a1 b1 j).length ∧
    τ.reg fNB = (lsB Mm b1 b2 j).length ∧ ArrL aGA (lsA Mm a1 b1 j) τ ∧ ArrL aGB (lsB Mm b1 b2 j) τ

theorem g3_step (aGA aGB : ℕ) (Mm a1 b1 b2 N : ℕ) (σ : St) (hw : 1 ≤ E.w) (hne : aGA ≠ aGB)
    (hab : a1 ≤ b1) (hbb : b1 ≤ b2)
    (hNw : N + 1 < 2 ^ E.w) (hA : E.A * (N + 1) ≤ 2 ^ (E.w - 1))
    (j : ℕ) (hj : j < N) (τ : St) (hI : G3Inv aGA aGB Mm a1 b1 b2 j τ)
    (hM : τ.reg apM = Mm) (hMw : Mm < 2 ^ E.w) (h1 : τ.reg fA1 = a1) (h2 : τ.reg fB1 = b1) (h3 : τ.reg fB2 = b2)
    (hbw : b2 < 2 ^ E.w) :
    ∃ τ' c1, den E (g3Body aGA aGB) (τ.set fJ j) = (.ok τ', c1) ∧ c1 ≤ 40 ∧ G3Inv aGA aGB Mm a1 b1 b2 (j + 1) τ' := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI
  set τ1 := τ.set fJ j with hτ1
  have lA := lsA_len_le Mm a1 b1 j
  have lB := lsB_len_le Mm b1 b2 j
  have lC := nmC_le Mm j
  have r1 : τ1.reg apM = Mm := by simp [τ1, hM]
  have r2 : τ1.reg fJ = j := by simp [τ1]
  have r4 : τ1.reg fCn = nmC Mm j := by simp [τ1, i1]
  have r5 : τ1.reg fNA = (lsA Mm a1 b1 j).length := by simp [τ1, i2]
  have r6 : τ1.reg fNB = (lsB Mm b1 b2 j).length := by simp [τ1, i3]
  have q1 : τ1.reg fA1 = a1 := by simp [τ1, h1]
  have q2 : τ1.reg fB1 = b1 := by simp [τ1, h2]
  have q3 : τ1.reg fB2 = b2 := by simp [τ1, h3]
  have a4 : ArrL aGA (lsA Mm a1 b1 j) τ1 := i4.set _ _
  have a5 : ArrL aGB (lsB Mm b1 b2 j) τ1 := i5.set _ _
  have hjw : j < 2 ^ E.w := by omega
  have AL : E.A * ((lsA Mm a1 b1 j).length + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
  have AR : E.A * ((lsB Mm b1 b2 j).length + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
  have bx := ev_bitE (E := E) τ1 apM fJ (by rw [r1]; exact hMw) (by rw [r2]; exact hjw) hw
  rw [r1, r2] at bx
  have sfx : sf E τ1 (bitE (.r apM) (.r fJ)) = true := by simp [bitE, sf]
  have gA' := lsA_succ Mm a1 b1 j
  have gB' := lsB_succ Mm b1 b2 j
  have nS := nmC_succ Mm j
  have hCw : nmC Mm j < 2 ^ E.w := by omega
  have ec : ev E τ1 (.r fCn) = nmC Mm j := ev_r' r4 hCw
  by_cases hm : Mm.testBit j = true
  · rw [if_pos hm] at bx
    have d1 := fput_den (E := E) aGB fNB τ1 (by rw [r6]; omega) (by rw [r2]; exact hjw) (by rw [r6]; exact AR)
      (by decide)
    refine ⟨_, _, by rw [g3Body, al_ite_e1 sfx bx hw, d1], by simp [bitE], ?_⟩
    simp only [hm, Bool.true_or, if_true, Bool.not_true, Bool.false_and, if_false, List.append_nil, Bool.false_eq_true] at gA' gB'
    simp only [hm, if_true, add_zero] at nS
    refine ⟨by simp [r4, nS], by simp [r5, gA'], by simp [r6, gB'], ?_, ?_⟩
    · rw [gA']; exact (a4.other hne _ _).set _ _
    · rw [gB', r6, r2]; exact (a5.push _).set _ _
  · rw [if_neg hm] at bx
    have hm' : Mm.testBit j = false := by simpa using hm
    simp only [hm', Bool.false_or, Bool.not_false, Bool.true_and] at gA' gB'
    simp only [hm', if_false, Bool.false_eq_true] at nS
    set τ2c := fun τ2 : St => τ2.set fCn (τ2.reg fCn + 1)
    have fin : ∀ τ2 c2, den E (g3In aGA aGB) τ1 = (.ok τ2, c2) → τ2.reg fCn = nmC Mm j →
        den E (g3Body aGA aGB) τ1 = (.ok (τ2.set fCn (nmC Mm j + 1)), 1 + ecost (bitE (.r apM) (.r fJ)) + 2 + (c2 + 6)) := by
      intro τ2 c2 hd hc
      rw [g3Body, al_ite_e0 sfx bx hw, den_seq_ok hd, al_inc _ fCn (by rw [hc]; omega), hc]
    by_cases c1 : nmC Mm j < a1
    · have hd : den E (g3In aGA aGB) τ1 = (.ok τ1, 1 + 1 + 1 + 0) := by
        rw [g3In, den_ite_lt rfl rfl ec (ev_r' q1 (by omega)) c1]; simp [den]
      refine ⟨_, _, fin τ1 _ hd r4, by simp [bitE], ?_⟩
      simp only [show ¬ a1 ≤ nmC Mm j by omega, show ¬ b1 ≤ nmC Mm j by omega, decide_false, Bool.false_and,
        Bool.and_false, if_false, List.append_nil, Bool.false_eq_true] at gA' gB'
      refine ⟨by simp [nS], by simp [r5, gA'], by simp [r6, gB'], ?_, ?_⟩
      · rw [gA']; exact a4.set _ _
      · rw [gB']; exact a5.set _ _
    by_cases c2 : nmC Mm j < b1
    · have d1 := fput_den (E := E) aGA fNA τ1 (by rw [r5]; omega) (by rw [r2]; exact hjw) (by rw [r5]; exact AL)
        (by decide)
      have hd : den E (g3In aGA aGB) τ1 = (.ok ((τ1.setA aGA (τ1.reg fNA) (τ1.reg fJ)).set fNA (τ1.reg fNA + 1)),
          1 + 1 + 2 + (1 + 1 + 1 + 11)) := by
        rw [g3In, den_ite_ge rfl rfl ec (ev_r' q1 (by omega)) c1, den_ite_lt rfl rfl ec (ev_r' q2 (by omega)) c2, d1]; rfl
      refine ⟨_, _, fin _ _ hd (by simp [r4]), by simp [bitE], ?_⟩
      simp only [show a1 ≤ nmC Mm j by omega, c2, decide_true, Bool.true_and, if_true,
        show ¬ b1 ≤ nmC Mm j by omega, decide_false, Bool.false_and, if_false, List.append_nil, Bool.false_eq_true] at gA' gB'
      refine ⟨by simp [nS], by simp [r5, gA'], by simp [r6, gB'], ?_, ?_⟩
      · rw [gA', r5, r2]; exact ((a4.push _).set _ _).set _ _
      · rw [gB']; exact ((a5.other (Ne.symm hne) _ _).set _ _).set _ _
    by_cases c3 : nmC Mm j < b2
    · have d1 := fput_den (E := E) aGB fNB τ1 (by rw [r6]; omega) (by rw [r2]; exact hjw) (by rw [r6]; exact AR)
        (by decide)
      have hd : den E (g3In aGA aGB) τ1 = (.ok ((τ1.setA aGB (τ1.reg fNB) (τ1.reg fJ)).set fNB (τ1.reg fNB + 1)),
          1 + 1 + 2 + (1 + 1 + 2 + (1 + 1 + 1 + 11))) := by
        rw [g3In, den_ite_ge rfl rfl ec (ev_r' q1 (by omega)) c1, den_ite_ge rfl rfl ec (ev_r' q2 (by omega)) c2,
          den_ite_lt rfl rfl ec (ev_r' q3 (by omega)) c3, d1]; rfl
      refine ⟨_, _, fin _ _ hd (by simp [r4]), by simp [bitE], ?_⟩
      simp only [show a1 ≤ nmC Mm j by omega, show ¬ nmC Mm j < b1 by omega, show b1 ≤ nmC Mm j by omega, c3,
        decide_true, decide_false, Bool.true_and, Bool.and_false, if_true, if_false, List.append_nil,
        Bool.false_eq_true] at gA' gB'
      refine ⟨by simp [nS], by simp [r5, gA'], by simp [r6, gB'], ?_, ?_⟩
      · rw [gA']; exact ((a4.other hne _ _).set _ _).set _ _
      · rw [gB', r6, r2]; exact ((a5.push _).set _ _).set _ _
    · have hd : den E (g3In aGA aGB) τ1 = (.ok τ1, 1 + 1 + 2 + (1 + 1 + 2 + (1 + 1 + 2 + 0))) := by
        rw [g3In, den_ite_ge rfl rfl ec (ev_r' q1 (by omega)) c1, den_ite_ge rfl rfl ec (ev_r' q2 (by omega)) c2,
          den_ite_ge rfl rfl ec (ev_r' q3 (by omega)) c3]; simp [den]
      refine ⟨_, _, fin τ1 _ hd r4, by simp [bitE], ?_⟩
      simp only [show a1 ≤ nmC Mm j by omega, show ¬ nmC Mm j < b1 by omega, show ¬ nmC Mm j < b2 by omega,
        decide_true, decide_false, Bool.true_and, Bool.and_false, if_false, List.append_nil, Bool.false_eq_true] at gA' gB'
      refine ⟨by simp [nS], by simp [r5, gA'], by simp [r6, gB'], ?_, ?_⟩
      · rw [gA']; exact a4.set _ _
      · rw [gB']; exact a5.set _ _

theorem g3C_den (aGA aGB : ℕ) (Mm a1 b1 b2 N : ℕ) (σ : St) (hw : 1 ≤ E.w) (hne : aGA ≠ aGB)
    (hab : a1 ≤ b1) (hbb : b1 ≤ b2) (hN : σ.reg afN = N) (hNw : N + 1 < 2 ^ E.w) (hA : E.A * (N + 1) ≤ 2 ^ (E.w - 1))
    (hM : σ.reg apM = Mm) (hMw : Mm < 2 ^ E.w) (h1 : σ.reg fA1 = a1) (h2 : σ.reg fB1 = b1) (h3 : σ.reg fB2 = b2)
    (hbw : b2 < 2 ^ E.w) :
    ∃ τ c, den E (g3C aGA aGB) σ = (.ok τ, c) ∧ c ≤ 43 * N + 10 ∧
      τ.reg fNA = (lsA Mm a1 b1 N).length ∧ τ.reg fNB = (lsB Mm b1 b2 N).length ∧
      ArrL aGA (lsA Mm a1 b1 N) τ ∧ ArrL aGB (lsB Mm b1 b2 N) τ ∧
      (∀ y, y ∉ [fCn, fNA, fNB, fJ] → τ.reg y = σ.reg y) := by
  set σ1 := ((σ.set fCn 0).set fNA 0).set fNB 0 with hσ1
  have hN1 : σ1.reg afN = N := by simp [σ1, hN]
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := g3Body aGA aGB) (c := fJ) (n := afN) (σ := σ1)
    (by rw [hN1]; omega) 40
    (fun j τ => G3Inv aGA aGB Mm a1 b1 b2 j τ ∧ ∀ y, y ∉ [fCn, fNA, fNB, fJ] → τ.reg y = σ1.reg y)
    ⟨⟨by simp [σ1, nmC], by simp [σ1, lsA], by simp [σ1, lsB], by simp [ArrL, lsA], by simp [ArrL, lsB]⟩,
      fun _ _ => rfl⟩
    (fun j hj τ hI => by
      have fr := hI.2
      have g := fun y (hy : y ∈ [apM, fA1, fB1, fB2]) => fr y (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; omega)
      obtain ⟨τ', c1, hd, hc1, hI'⟩ := g3_step (E := E) aGA aGB Mm a1 b1 b2 N σ1 hw hne hab hbb hNw hA j
        (by rw [hN1] at hj; exact hj) τ hI.1 (by rw [g _ (by simp)]; simp [σ1, hM]) hMw
        (by rw [g _ (by simp)]; simp [σ1, h1]) (by rw [g _ (by simp)]; simp [σ1, h2])
        (by rw [g _ (by simp)]; simp [σ1, h3]) hbw
      refine ⟨τ', c1, hd, hc1, hI', fun y hy => ?_⟩
      have := den_frame (E := E) (g3Body aGA aGB) _ τ' (by rw [hd]) y (by
        simp [g3Body, g3In, fput, wr] at hy ⊢; omega)
      rw [this]; simp only [St.set_reg]; rw [if_neg (by simp at hy; omega)]; exact fr y hy)
  rw [hN1] at hr hc hI
  obtain ⟨⟨i1, i2, i3, i4, i5⟩, i6⟩ := hI
  refine ⟨τ.set fJ N, 2 + (2 + (2 + c')), ?_, by omega, by simp [i2], by simp [i3], i4.set _ _, i5.set _ _, ?_⟩
  · rw [g3C, den_seq_ok (al_set0 _ _), den_seq_ok (al_set0 _ _), den_seq_ok (al_set0 _ _), hr]
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [St.set_reg, if_neg hy.2.2.2]; rw [i6 y (by simp; omega)]; simp [σ1, hy.1, hy.2.1, hy.2.2.1]

end

end SS.Fast.Impl.HL
