import Submission.Fast.HL.AlStage
import Submission.Fast.HL.AlOutMath

/-!
# The index lists of the alias trial's two halves on the machine

Small command lemmas (`al_inc`, `al_sto`, `al_ldr`, `al_ite_e1/e0`), and `glC aGL aGR aBal`: with the mask
`Mm` in `apM`, `k` in `atk`, `n` in `afN` and `aBal[k] = b`, writes `glL Mm b n` into `aGL` and `grL Mm b n`
into `aGR`, with lengths in `gNL`, `gNR`.  Registers 1380–1384.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "lgJ" => (1380 : ℕ)
scoped notation "lgC" => (1381 : ℕ)
scoped notation "lgB" => (1382 : ℕ)
scoped notation "gNL" => (1383 : ℕ)
scoped notation "gNR" => (1384 : ℕ)

section
variable {E : Env}

theorem al_inc (σ : St) (x : ℕ) (h : σ.reg x + 1 < 2 ^ E.w) :
    den E (.asg x (.bin .add (.r x) (.k 1))) σ = (.ok (σ.set x (σ.reg x + 1)), 6) := by
  have m1 : 1 < 2 ^ E.w := by omega
  simp [den, ev, sf, opv, Nat.mod_eq_of_lt m1, Nat.mod_eq_of_lt (by omega : σ.reg x < 2 ^ E.w), Nat.mod_eq_of_lt h]

theorem al_sto (σ : St) (a i v : ℕ) (hi : σ.reg i < 2 ^ E.w) (hv : σ.reg v < 2 ^ E.w)
    (hA : E.A * (σ.reg i + 1) ≤ 2 ^ (E.w - 1)) :
    den E (.sto a (.r i) (.r v)) σ = (.ok (σ.setA a (σ.reg i) (σ.reg v)), 5) := by
  simp [den, ev, sf, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hv, hA]

theorem al_ldr (σ : St) (x a i : ℕ) (hi : σ.reg i < 2 ^ E.w) (hA : E.A * (σ.reg i + 1) ≤ 2 ^ (E.w - 1))
    (hv : σ.arr a (σ.reg i) < 2 ^ E.w) :
    den E (.asg x (.ld a (.r i))) σ = (.ok (σ.set x (σ.arr a (σ.reg i))), 5) := by
  simp [den, ev, sf, Nat.mod_eq_of_lt hi, hA, Nat.mod_eq_of_lt hv]

theorem al_ite_e1 {e : Ex} {s t : Cm} {σ : St} (hs : sf E σ e = true) (h : ev E σ e = 1) (hw : 1 ≤ E.w) :
    den E (.ite (.k 0) e s t) σ = ((den E s σ).1, 1 + ecost e + 1 + (den E s σ).2) := by
  rw [al_ite_t rfl hs (by rw [evK _ _ (by positivity), h]; omega)]; simp

theorem al_ite_e0 {e : Ex} {s t : Cm} {σ : St} (hs : sf E σ e = true) (h : ev E σ e = 0) (hw : 1 ≤ E.w) :
    den E (.ite (.k 0) e s t) σ = ((den E t σ).1, 1 + ecost e + 2 + (den E t σ).2) := by
  rw [al_ite_f rfl hs (by rw [evK _ _ (by positivity), h]; omega)]; simp

theorem al_ite_rr_t {a b : ℕ} {s t : Cm} {σ : St} (ha : σ.reg a < 2 ^ E.w) (hb : σ.reg b < 2 ^ E.w)
    (h : σ.reg a < σ.reg b) : den E (.ite (.r a) (.r b) s t) σ = ((den E s σ).1, 3 + (den E s σ).2) := by
  rw [al_ite_t rfl rfl (by rw [al_evr σ a ha, al_evr σ b hb]; exact h)]; simp

theorem al_ite_rr_f {a b : ℕ} {s t : Cm} {σ : St} (ha : σ.reg a < 2 ^ E.w) (hb : σ.reg b < 2 ^ E.w)
    (h : ¬ σ.reg a < σ.reg b) : den E (.ite (.r a) (.r b) s t) σ = ((den E t σ).1, 4 + (den E t σ).2) := by
  rw [al_ite_f rfl rfl (by rw [al_evr σ a ha, al_evr σ b hb]; exact h)]; simp

end

/-- Append `lgJ` to array `a` at the position held in `ri`. -/
def putC (a ri : ℕ) : Cm := .seq (.sto a (.r ri) (.r lgJ)) (.asg ri (.bin .add (.r ri) (.k 1)))

def glBody (aGL aGR : ℕ) : Cm :=
  .ite (.k 0) (bitE (.r apM) (.r lgJ)) (.seq (putC aGL gNL) (putC aGR gNR))
    (.seq (.ite (.r lgC) (.r lgB) (putC aGL gNL) (putC aGR gNR)) (.asg lgC (.bin .add (.r lgC) (.k 1))))

def glC (aGL aGR aBal : ℕ) : Cm :=
  .seq (.asg lgB (.ld aBal (.r atk))) (.seq (.asg lgC (.k 0)) (.seq (.asg gNL (.k 0)) (.seq (.asg gNR (.k 0))
    (.rep lgJ afN (glBody aGL aGR)))))

def glW : List ℕ := [lgB, lgC, gNL, gNR, lgJ]

theorem glC_wr (aGL aGR aBal y : ℕ) (h : y ∈ wr (glC aGL aGR aBal)) : y ∈ glW := by
  simp [glC, glBody, putC, wr, glW] at h ⊢; omega

section
variable {E : Env}

theorem putC_den (a ri : ℕ) (σ : St) (hi : σ.reg ri + 1 < 2 ^ E.w) (hj : σ.reg lgJ < 2 ^ E.w)
    (hA : E.A * (σ.reg ri + 1) ≤ 2 ^ (E.w - 1)) (hne : ri ≠ lgJ) :
    den E (putC a ri) σ = (.ok ((σ.setA a (σ.reg ri) (σ.reg lgJ)).set ri (σ.reg ri + 1)), 11) := by
  rw [putC, den_seq_ok (al_sto σ a ri lgJ (by omega) hj hA), al_inc _ ri (by simpa using hi)]; simp

theorem arr_push (σ : St) (a : ℕ) (l : List ℕ) (v : ℕ) (h : ∀ i (hi : i < l.length), σ.arr a i = l[i]) :
    ∀ i (hi : i < (l ++ [v]).length), (σ.setA a l.length v).arr a i = (l ++ [v])[i] := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  simp only [St.setA_arr, true_and]
  rcases Nat.lt_or_ge i l.length with hi' | hi'
  · rw [if_neg (by omega), h i hi', List.getElem_append_left hi']
  · rw [if_pos (by omega)]; simp [show i = l.length by omega]

theorem arr_keep (σ : St) (a a' p v : ℕ) (h : a' ≠ a) : (σ.setA a p v).arr a' = σ.arr a' := by
  funext i; simp [h]

/-- The index-list loop's state after `j` passes. -/
def GInv (aGL aGR : ℕ) (Mm b : ℕ) (σ : St) (j : ℕ) (τ : St) : Prop :=
  τ.reg lgC = nmC Mm j ∧ τ.reg gNL = (glL Mm b j).length ∧ τ.reg gNR = (grL Mm b j).length ∧
    (∀ i (hi : i < (glL Mm b j).length), τ.arr aGL i = (glL Mm b j)[i]) ∧
    (∀ i (hi : i < (grL Mm b j).length), τ.arr aGR i = (grL Mm b j)[i]) ∧
    (∀ y, y ≠ lgC → y ≠ gNL → y ≠ gNR → y ≠ lgJ → τ.reg y = σ.reg y) ∧
    (∀ a', a' ≠ aGL → a' ≠ aGR → τ.arr a' = σ.arr a') ∧ τ.pos = σ.pos

theorem length_glL_le (Mm b j : ℕ) : (glL Mm b j).length ≤ j := by
  unfold glL; exact (List.length_filter_le _ _).trans (by simp)
theorem length_grL_le (Mm b j : ℕ) : (grL Mm b j).length ≤ j := by
  unfold grL; exact (List.length_filter_le _ _).trans (by simp)
theorem nmC_le (Mm j : ℕ) : nmC Mm j ≤ j := by
  unfold nmC; exact (List.length_filter_le _ _).trans (by simp)

theorem gl_step (aGL aGR : ℕ) (Mm b N : ℕ) (σ : St) (hw : 1 ≤ E.w) (hne : aGL ≠ aGR)
    (hM : σ.reg apM = Mm) (hMw : Mm < 2 ^ E.w) (hB : σ.reg lgB = b) (hbw : b < 2 ^ E.w)
    (hNw : N + 1 < 2 ^ E.w) (hA : E.A * (N + 1) ≤ 2 ^ (E.w - 1))
    (j : ℕ) (hj : j < N) (τ : St) (hI : GInv aGL aGR Mm b σ j τ) :
    ∃ τ' c1, den E (glBody aGL aGR) (τ.set lgJ j) = (.ok τ', c1) ∧ c1 ≤ 40 ∧ GInv aGL aGR Mm b σ (j + 1) τ' := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hI
  set τ1 := τ.set lgJ j with hτ1
  have lL := length_glL_le Mm b j
  have lR := length_grL_le Mm b j
  have lC := nmC_le Mm j
  have r1 : τ1.reg apM = Mm := by simp [τ1, i6 apM (by decide) (by decide) (by decide) (by decide), hM]
  have r2 : τ1.reg lgJ = j := by simp [τ1]
  have r3 : τ1.reg lgB = b := by simp [τ1, i6 lgB (by decide) (by decide) (by decide) (by decide), hB]
  have r4 : τ1.reg lgC = nmC Mm j := by simp [τ1, i1]
  have r5 : τ1.reg gNL = (glL Mm b j).length := by simp [τ1, i2]
  have r6 : τ1.reg gNR = (grL Mm b j).length := by simp [τ1, i3]
  have a4 : ∀ i (hi : i < (glL Mm b j).length), τ1.arr aGL i = (glL Mm b j)[i] := fun i hi => by simp [τ1, i4 i hi]
  have a5 : ∀ i (hi : i < (grL Mm b j).length), τ1.arr aGR i = (grL Mm b j)[i] := fun i hi => by simp [τ1, i5 i hi]
  have hjw : j < 2 ^ E.w := by omega
  have AL : E.A * ((glL Mm b j).length + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
  have AR : E.A * ((grL Mm b j).length + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
  have bx := ev_bitE (E := E) τ1 apM lgJ (by rw [r1]; exact hMw) (by rw [r2]; exact hjw) hw
  rw [r1, r2] at bx
  have sfx : sf E τ1 (bitE (.r apM) (.r lgJ)) = true := by simp [bitE, sf]
  have gL := glL_succ Mm b j
  have gR := grL_succ Mm b j
  have nS := nmC_succ Mm j
  have fr : ∀ τ2 : St, (∀ y, y ≠ lgC → y ≠ gNL → y ≠ gNR → y ≠ lgJ → τ2.reg y = τ1.reg y) →
      ∀ y, y ≠ lgC → y ≠ gNL → y ≠ gNR → y ≠ lgJ → τ2.reg y = σ.reg y := by
    intro τ2 h y h1 h2 h3 h4; rw [h y h1 h2 h3 h4, hτ1, St.set_reg, if_neg h4]; exact i6 y h1 h2 h3 h4
  by_cases hm : Mm.testBit j = true
  · rw [if_pos hm] at bx
    have d1 := putC_den (E := E) aGL gNL τ1 (by rw [r5]; omega) (by rw [r2]; exact hjw) (by rw [r5]; exact AL)
      (by decide)
    set τ2 := (τ1.setA aGL (τ1.reg gNL) (τ1.reg lgJ)).set gNL (τ1.reg gNL + 1) with hτ2
    have s6 : τ2.reg gNR = (grL Mm b j).length := by simp [τ2, r6]
    have s2 : τ2.reg lgJ = j := by simp [τ2, r2]
    have d2 := putC_den (E := E) aGR gNR τ2 (by rw [s6]; omega) (by rw [s2]; exact hjw) (by rw [s6]; exact AR)
      (by decide)
    refine ⟨_, _, by rw [glBody, al_ite_e1 sfx bx hw, den_seq_ok d1, d2], by simp [bitE], ?_⟩
    simp only [hm, Bool.true_or, if_true] at gL gR
    simp only [hm, if_true, add_zero] at nS
    refine ⟨by simp [τ2, r4, nS], by simp [τ2, r5, gL], by simp [s6, gR], ?_, ?_, ?_, ?_, by simp [τ2, τ1, i8]⟩
    · rw [gL]; intro i hi
      have := arr_push τ1 aGL _ j a4 i hi
      simp only [St.set_arr, s6, s2, arr_keep _ _ _ _ _ hne, hτ2, r5, r2]; exact this
    · rw [gR]; intro i hi
      have := arr_push τ2 aGR _ j (fun i hi => by simp only [hτ2, St.set_arr, arr_keep _ _ _ _ _ (Ne.symm hne)]; exact a5 i hi) i hi
      simp only [St.set_arr, s6, s2]; exact this
    · exact fr _ (fun y h1 h2 h3 h4 => by simp [τ2, h1, h2, h3, h4])
    · intro a' h1 h2; simp only [St.set_arr, arr_keep _ _ _ _ _ h1, arr_keep _ _ _ _ _ h2, hτ2, hτ1]; exact i7 a' h1 h2
  · rw [if_neg hm] at bx
    simp only [hm, Bool.false_or] at gL gR
    simp only [hm, if_false] at nS
    have hCw : nmC Mm j < 2 ^ E.w := by omega
    by_cases hb : nmC Mm j < b
    · have d1 := putC_den (E := E) aGL gNL τ1 (by rw [r5]; omega) (by rw [r2]; exact hjw) (by rw [r5]; exact AL)
        (by decide)
      set τ2 := (τ1.setA aGL (τ1.reg gNL) (τ1.reg lgJ)).set gNL (τ1.reg gNL + 1) with hτ2
      have s4 : τ2.reg lgC = nmC Mm j := by simp [τ2, r4]
      have di := al_inc (E := E) τ2 lgC (by rw [s4]; omega)
      have hdI : den E (.ite (.r lgC) (.r lgB) (putC aGL gNL) (putC aGR gNR)) τ1 = (.ok τ2, 3 + 11) := by
        rw [al_ite_rr_t (by rw [r4]; exact hCw) (by rw [r3]; exact hbw) (by rw [r4, r3]; exact hb), d1]
      refine ⟨_, _, by rw [glBody, al_ite_e0 sfx bx hw, den_seq_ok hdI, di], by simp [bitE], ?_⟩
      rw [s4]
      simp only [hb, decide_true, if_true, show ¬ b ≤ nmC Mm j by omega, decide_false, if_false,
        List.append_nil, Bool.false_eq_true] at gL gR
      refine ⟨by simp [nS], by simp [τ2, r5, gL], by simp [τ2, r6, gR], ?_, ?_, ?_, ?_, by simp [τ2, τ1, i8]⟩
      · rw [gL]; intro i hi
        have := arr_push τ1 aGL _ j a4 i hi
        simp only [St.set_arr, hτ2, r5, r2]; exact this
      · rw [gR]; intro i hi
        simp only [St.set_arr, hτ2, arr_keep _ _ _ _ _ (Ne.symm hne)]; exact a5 i hi
      · exact fr _ (fun y h1 h2 h3 h4 => by simp [τ2, h1, h2, h3, h4])
      · intro a' h1 h2; simp only [St.set_arr, arr_keep _ _ _ _ _ h1, hτ2, hτ1]; exact i7 a' h1 h2
    · have d1 := putC_den (E := E) aGR gNR τ1 (by rw [r6]; omega) (by rw [r2]; exact hjw) (by rw [r6]; exact AR)
        (by decide)
      set τ2 := (τ1.setA aGR (τ1.reg gNR) (τ1.reg lgJ)).set gNR (τ1.reg gNR + 1) with hτ2
      have s4 : τ2.reg lgC = nmC Mm j := by simp [τ2, r4]
      have di := al_inc (E := E) τ2 lgC (by rw [s4]; omega)
      have hdI : den E (.ite (.r lgC) (.r lgB) (putC aGL gNL) (putC aGR gNR)) τ1 = (.ok τ2, 4 + 11) := by
        rw [al_ite_rr_f (by rw [r4]; exact hCw) (by rw [r3]; exact hbw) (by rw [r4, r3]; exact hb), d1]
      refine ⟨_, _, by rw [glBody, al_ite_e0 sfx bx hw, den_seq_ok hdI, di], by simp [bitE], ?_⟩
      rw [s4]
      simp only [hb, decide_false, if_false, show b ≤ nmC Mm j by omega, decide_true, if_true,
        List.append_nil, Bool.false_eq_true] at gL gR
      refine ⟨by simp [nS], by simp [τ2, r5, gL], by simp [τ2, r6, gR], ?_, ?_, ?_, ?_, by simp [τ2, τ1, i8]⟩
      · rw [gL]; intro i hi
        simp only [St.set_arr, hτ2, arr_keep _ _ _ _ _ hne]; exact a4 i hi
      · rw [gR]; intro i hi
        have := arr_push τ1 aGR _ j a5 i hi
        simp only [St.set_arr, hτ2, r6, r2]; exact this
      · exact fr _ (fun y h1 h2 h3 h4 => by simp [τ2, h1, h2, h3, h4])
      · intro a' h1 h2; simp only [St.set_arr, arr_keep _ _ _ _ _ h2, hτ2, hτ1]; exact i7 a' h1 h2

theorem glC_den (aGL aGR aBal : ℕ) (Mm b k N : ℕ) (σ : St) (hw : 1 ≤ E.w) (hne : aGL ≠ aGR)
    (hM : σ.reg apM = Mm) (hMw : Mm < 2 ^ E.w) (hk : σ.reg atk = k) (hkw : k < 2 ^ E.w)
    (hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1)) (hbal : σ.arr aBal k = b) (hbw : b < 2 ^ E.w)
    (hN : σ.reg afN = N) (hNw : N + 1 < 2 ^ E.w) (hA : E.A * (N + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E (glC aGL aGR aBal) σ = (.ok τ, c) ∧ c ≤ 43 * N + 20 ∧
      τ.reg gNL = (glL Mm b N).length ∧ τ.reg gNR = (grL Mm b N).length ∧
      (∀ i (hi : i < (glL Mm b N).length), τ.arr aGL i = (glL Mm b N)[i]) ∧
      (∀ i (hi : i < (grL Mm b N).length), τ.arr aGR i = (grL Mm b N)[i]) ∧
      (∀ y, y ∉ glW → τ.reg y = σ.reg y) ∧ (∀ a', a' ≠ aGL → a' ≠ aGR → τ.arr a' = σ.arr a') ∧
      τ.pos = σ.pos := by
  have d0 := al_ldr (E := E) σ lgB aBal atk (by rw [hk]; exact hkw) (by rw [hk]; exact hAk) (by rw [hk, hbal]; exact hbw)
  rw [hk, hbal] at d0
  set σ1 := (((σ.set lgB b).set lgC 0).set gNL 0).set gNR 0 with hσ1
  have hN1 : σ1.reg afN = N := by simp [σ1, hN]
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := glBody aGL aGR) (c := lgJ) (n := afN) (σ := σ1)
    (by rw [hN1]; omega) 40 (GInv aGL aGR Mm b σ1)
    ⟨by simp [σ1, nmC], by simp [σ1, glL], by simp [σ1, grL], by simp [glL], by simp [grL],
      fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
    (fun j hj τ hI => gl_step aGL aGR Mm b N σ1 hw hne (by simp [σ1, hM]) hMw (by simp [σ1]) hbw hNw hA j
      (by rw [hN1] at hj; exact hj) τ hI)
  rw [hN1] at hr hc hI
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hI
  refine ⟨τ.set lgJ N, 5 + (2 + (2 + (2 + c'))), ?_, by omega, by simp [i2], by simp [i3], by simpa using i4,
    by simpa using i5, ?_, by simpa [σ1] using i7, by simp [i8, σ1]⟩
  · rw [glC, den_seq_ok d0, den_seq_ok (al_set0 _ _), den_seq_ok (al_set0 _ _), den_seq_ok (al_set0 _ _), hr]
  · intro y hy
    simp only [glW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := hy
    simp only [St.set_reg, if_neg h5]; rw [i6 y h2 h3 h4 h5]; simp [σ1, h1, h2, h3, h4]

end

end SS.Fast.Impl.HL
