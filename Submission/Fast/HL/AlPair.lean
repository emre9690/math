import Submission.Fast.HL.AlEnum

/-!
# The pairing loop of the alias trial on the machine

`pairC aLX aLB aLC aRX aRB aRC aFnd`: for every pair (left index `a`, right index `b`) tests the reduced sum
(`aLB[a] + aRB[b] = lpTB`) and the unreduced sum (`aLC[a] + aRC[b] ≠ lpTC`); each such pair is counted in `lpCnt`,
and when the two masks are disjoint, `(x ||| y) ^^^ Fm` is appended to `aFnd` at `asF`.  Registers 1400–1406.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "lpA" => (1400 : ℕ)
scoped notation "lpB" => (1401 : ℕ)
scoped notation "lpX" => (1402 : ℕ)
scoped notation "lpY" => (1403 : ℕ)
scoped notation "lpCnt" => (1404 : ℕ)
scoped notation "lpTB" => (1405 : ℕ)
scoped notation "lpTC" => (1406 : ℕ)
scoped notation "lpNL" => (1407 : ℕ)
scoped notation "lpNR" => (1408 : ℕ)

/-- The pair test. -/
def qP (fb fc : ℕ → ℤ) (TB TC : ℤ) (x y : ℕ) : Bool := decide (fb x + fb y = TB) && !decide (fc x + fc y = TC)

/-- The masks emitted for the left mask `x` against `R`. -/
def inn (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm x : ℕ) (R : List ℕ) : List ℕ :=
  ((R.filter (qP fb fc TB TC x)).filter fun y => x &&& y = 0).map fun y => (x ||| y) ^^^ Fm

def pcntL (fb fc : ℕ → ℤ) (TB TC : ℤ) (LL RL : List ℕ) : ℕ := (LL.map fun x => (RL.filter (qP fb fc TB TC x)).length).sum

def pfndL (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm : ℕ) (LL RL : List ℕ) : List ℕ := LL.flatMap fun x => inn fb fc TB TC Fm x RL

def sumE (a1 a2 : ℕ) : Ex := .bin .add (.ld a1 (.r lpA)) (.ld a2 (.r lpB))

def pHit (aFnd : ℕ) : Cm :=
  .seq (.asg lpCnt (.bin .add (.r lpCnt) (.k 1))) (.ite (.k 0) (.bin .and (.r lpX) (.r lpY)) .skip
    (.seq (.sto aFnd (.r asF) (.bin .xor (.bin .or (.r lpX) (.r lpY)) (.r afF))) (.asg asF (.bin .add (.r asF) (.k 1)))))

def pIn (aLB aLC aRX aRB aRC aFnd : ℕ) : Cm :=
  .seq (.asg lpY (.ld aRX (.r lpB))) (.ite (.k 0) (.bin .xor (sumE aLB aRB) (.r lpTB)) .skip
    (.ite (.k 0) (.bin .xor (sumE aLC aRC) (.r lpTC)) (pHit aFnd) .skip))

def pOut (aLX aLB aLC aRX aRB aRC aFnd : ℕ) : Cm :=
  .seq (.asg lpX (.ld aLX (.r lpA))) (.rep lpB lpNR (pIn aLB aLC aRX aRB aRC aFnd))

def pairC (aLX aLB aLC aRX aRB aRC aFnd : ℕ) : Cm := .rep lpA lpNL (pOut aLX aLB aLC aRX aRB aRC aFnd)

def lpW : List ℕ := [lpA, lpB, lpX, lpY, lpCnt, asF]

theorem pairC_wr (aLX aLB aLC aRX aRB aRC aFnd y : ℕ) (h : y ∈ wr (pairC aLX aLB aLC aRX aRB aRC aFnd)) :
    y ∈ lpW := by
  simp [pairC, pOut, pIn, pHit, wr, lpW] at h ⊢; omega

theorem inn_succ (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm x : ℕ) (R : List ℕ) (b : ℕ) (hb : b < R.length) :
    inn fb fc TB TC Fm x (R.take (b + 1)) = inn fb fc TB TC Fm x (R.take b) ++
      (if qP fb fc TB TC x R[b] ∧ x &&& R[b] = 0 then [(x ||| R[b]) ^^^ Fm] else []) := by
  unfold inn; rw [take_succ_eq R b hb, List.filter_append, List.filter_append, List.map_append]
  by_cases h1 : qP fb fc TB TC x R[b] = true
  · by_cases h2 : x &&& R[b] = 0 <;> simp [h1, h2]
  · simp [h1]

theorem cnt_succ (q : ℕ → Bool) (R : List ℕ) (b : ℕ) (hb : b < R.length) :
    ((R.take (b + 1)).filter q).length = ((R.take b).filter q).length + (if q R[b] then 1 else 0) := by
  rw [take_succ_eq R b hb, List.filter_append, List.length_append]; split_ifs with h <;> simp [h]

theorem length_inn_le (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm x : ℕ) (R : List ℕ) :
    (inn fb fc TB TC Fm x R).length ≤ R.length := by
  unfold inn; rw [List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_filter_le _ _)

section
variable {E : Env}

theorem ev_sumE (σ : St) (a1 a2 i j : ℕ) (u v : ℤ) (hi : σ.reg lpA = i) (hj : σ.reg lpB = j) (hiw : i < 2 ^ E.w)
    (hjw : j < 2 ^ E.w) (h1 : σ.arr a1 i = zenc E.w u) (h2 : σ.arr a2 j = zenc E.w v) :
    ev E σ (sumE a1 a2) = zenc E.w (u + v) := by
  simp only [sumE, ev, hi, hj, Nat.mod_eq_of_lt hiw, Nat.mod_eq_of_lt hjw, h1, h2]; exact zenc_add _ _ _

theorem sf_sumE (σ : St) (a1 a2 i j : ℕ) (hi : σ.reg lpA = i) (hj : σ.reg lpB = j) (hiw : i < 2 ^ E.w)
    (hjw : j < 2 ^ E.w) (hAi : E.A * (i + 1) ≤ 2 ^ (E.w - 1)) (hAj : E.A * (j + 1) ≤ 2 ^ (E.w - 1)) :
    sf E σ (sumE a1 a2) = true := by
  simp [sumE, sf, ev, hi, hj, Nat.mod_eq_of_lt hiw, Nat.mod_eq_of_lt hjw, hAi, hAj]

/-- `zenc` equality as a xor test. -/
theorem zxor_iff (hw : 1 ≤ E.w) (a b : ℤ) (ha1 : -2 ^ (E.w - 1) ≤ a) (ha2 : a < 2 ^ (E.w - 1))
    (hb1 : -2 ^ (E.w - 1) ≤ b) (hb2 : b < 2 ^ (E.w - 1)) : zenc E.w a ^^^ zenc E.w b = 0 ↔ a = b := by
  rw [xor_eq_zero_iff']
  exact ⟨zenc_inj E.w hw a b ha1 ha2 hb1 hb2, fun h => by rw [h]⟩

/-- The inner loop's state after `b` passes. -/
def JInv (aFnd : ℕ) (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm x : ℕ) (RL : List ℕ) (f0 c0 : ℕ) (em0 : List ℕ) (σ : St)
    (b : ℕ) (τ : St) : Prop :=
  τ.reg lpCnt = c0 + ((RL.take b).filter (qP fb fc TB TC x)).length ∧
    τ.reg asF = f0 + (em0 ++ inn fb fc TB TC Fm x (RL.take b)).length ∧
    (∀ i (hi : i < (em0 ++ inn fb fc TB TC Fm x (RL.take b)).length),
      τ.arr aFnd (f0 + i) = (em0 ++ inn fb fc TB TC Fm x (RL.take b))[i]) ∧
    (∀ i, i < f0 → τ.arr aFnd i = σ.arr aFnd i) ∧
    (∀ y, y ≠ lpCnt → y ≠ asF → y ≠ lpY → y ≠ lpB → τ.reg y = σ.reg y) ∧
    (∀ a', a' ≠ aFnd → τ.arr a' = σ.arr a') ∧ τ.pos = σ.pos

theorem pIn_step (aLB aLC aRX aRB aRC aFnd : ℕ) (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm x a : ℕ) (RL : List ℕ)
    (f0 c0 : ℕ) (em0 : List ℕ) (σ : St) (hw : 1 ≤ E.w)
    (hFa : aFnd ≠ aLB ∧ aFnd ≠ aLC ∧ aFnd ≠ aRX ∧ aFnd ≠ aRB ∧ aFnd ≠ aRC)
    (hXr : σ.reg lpX = x) (hx : x < 2 ^ E.w) (hAr : σ.reg lpA = a) (haw : a < 2 ^ E.w)
    (hAa : E.A * (a + 1) ≤ 2 ^ (E.w - 1)) (hF : σ.reg afF = Fm) (hFw : Fm < 2 ^ E.w)
    (hLB : σ.arr aLB a = zenc E.w (fb x)) (hLC : σ.arr aLC a = zenc E.w (fc x))
    (hRX : ∀ b (hb : b < RL.length), σ.arr aRX b = RL[b]) (hRw : ∀ v ∈ RL, v < 2 ^ E.w)
    (hRB : ∀ b (hb : b < RL.length), σ.arr aRB b = zenc E.w (fb RL[b]))
    (hRC : ∀ b (hb : b < RL.length), σ.arr aRC b = zenc E.w (fc RL[b]))
    (hRl : RL.length < 2 ^ E.w) (hAR : E.A * (RL.length + 1) ≤ 2 ^ (E.w - 1))
    (hTB : σ.reg lpTB = zenc E.w TB) (hTC : σ.reg lpTC = zenc E.w TC)
    (hbd : ∀ v, |fb v| ≤ 2 ^ (E.w - 3) ∧ |fc v| ≤ 2 ^ (E.w - 3)) (hw3 : 3 ≤ E.w)
    (hTBb : |TB| < 2 ^ (E.w - 1)) (hTCb : |TC| < 2 ^ (E.w - 1))
    (hcw : c0 + RL.length + 1 < 2 ^ E.w) (hfw : f0 + em0.length + RL.length + 1 < 2 ^ E.w)
    (hAf : E.A * (f0 + em0.length + RL.length + 1) ≤ 2 ^ (E.w - 1))
    (b : ℕ) (hb : b < RL.length) (τ : St)
    (hI : JInv aFnd fb fc TB TC Fm x RL f0 c0 em0 σ b τ) :
    ∃ τ' c1, den E (pIn aLB aLC aRX aRB aRC aFnd) (τ.set lpB b) = (.ok τ', c1) ∧ c1 ≤ 80 ∧
      JInv aFnd fb fc TB TC Fm x RL f0 c0 em0 σ (b + 1) τ' := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
  set τ1 := τ.set lpB b with hτ1
  have hbw : b < 2 ^ E.w := by omega
  have hAb : E.A * (b + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAR
  set y := RL[b] with hy
  have hyw : y < 2 ^ E.w := hRw y (List.getElem_mem _)
  have r1 : ∀ z, z ≠ lpCnt → z ≠ asF → z ≠ lpY → z ≠ lpB → τ1.reg z = σ.reg z := by
    intro z h1 h2 h3 h4; rw [hτ1, St.set_reg, if_neg h4]; exact i5 z h1 h2 h3 h4
  have ar1 : ∀ a', a' ≠ aFnd → τ1.arr a' = σ.arr a' := fun a' h => by simp [τ1, i6 a' h]
  have t1B : τ1.reg lpB = b := by simp [τ1]
  have d1 := al_ldr (E := E) τ1 lpY aRX lpB (by rw [t1B]; exact hbw) (by rw [t1B]; exact hAb)
    (by rw [t1B, ar1 _ (Ne.symm hFa.2.2.1), hRX b hb]; exact hyw)
  rw [t1B, ar1 _ (Ne.symm hFa.2.2.1), hRX b hb] at d1
  set τ2 := (τ.set lpB b).set lpY y with hτ2
  have r2 : ∀ z, z ≠ lpCnt → z ≠ asF → z ≠ lpY → z ≠ lpB → τ2.reg z = σ.reg z := by
    intro z h1 h2 h3 h4; rw [hτ2, St.set_reg, if_neg h3]; exact r1 z h1 h2 h3 h4
  have ar2 : ∀ a', a' ≠ aFnd → τ2.arr a' = σ.arr a' := fun a' h => by simp [τ2, i6 a' h]
  have t2A : τ2.reg lpA = a := by rw [r2 _ (by decide) (by decide) (by decide) (by decide), hAr]
  have t2B : τ2.reg lpB = b := by simp [τ2]
  have p3 : (2 : ℤ) ^ (E.w - 1) = 4 * 2 ^ (E.w - 3) := by
    rw [show E.w - 1 = (E.w - 3) + 2 by omega, pow_add]; ring
  have bnd : ∀ u v : ℕ → ℤ, (∀ z, |u z| ≤ 2 ^ (E.w - 3)) → -2 ^ (E.w - 1) ≤ u x + u y ∧ u x + u y < 2 ^ (E.w - 1) := by
    intro u v hu
    have h1 := abs_le.mp (hu x); have h2 := abs_le.mp (hu y)
    have h0 : (0 : ℤ) < 2 ^ (E.w - 3) := by positivity
    rw [p3]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have bB := bnd fb fb (fun z => (hbd z).1)
  have bC := bnd fc fc (fun z => (hbd z).2)
  have zB := zxor_iff (E := E) hw (fb x + fb y) TB bB.1 bB.2 (by rw [abs_lt] at hTBb; linarith) (abs_lt.mp hTBb).2
  have zC := zxor_iff (E := E) hw (fc x + fc y) TC bC.1 bC.2 (by rw [abs_lt] at hTCb; linarith) (abs_lt.mp hTCb).2
  have e1 : ev E τ2 (.bin .xor (sumE aLB aRB) (.r lpTB)) = zenc E.w (fb x + fb y) ^^^ zenc E.w TB := by
    have := ev_sumE (E := E) τ2 aLB aRB a b (fb x) (fb y) t2A t2B haw hbw
      (by rw [ar2 _ (Ne.symm hFa.1), hLB]) (by rw [ar2 _ (Ne.symm hFa.2.2.2.1), hRB b hb])
    simp only [ev] at this ⊢; rw [this, r2 _ (by decide) (by decide) (by decide) (by decide), hTB,
      Nat.mod_eq_of_lt (zenc_lt _ _)]; rfl
  have e2 : ev E τ2 (.bin .xor (sumE aLC aRC) (.r lpTC)) = zenc E.w (fc x + fc y) ^^^ zenc E.w TC := by
    have := ev_sumE (E := E) τ2 aLC aRC a b (fc x) (fc y) t2A t2B haw hbw
      (by rw [ar2 _ (Ne.symm hFa.2.1), hLC]) (by rw [ar2 _ (Ne.symm hFa.2.2.2.2), hRC b hb])
    simp only [ev] at this ⊢; rw [this, r2 _ (by decide) (by decide) (by decide) (by decide), hTC,
      Nat.mod_eq_of_lt (zenc_lt _ _)]; rfl
  have sf1 : sf E τ2 (.bin .xor (sumE aLB aRB) (.r lpTB)) = true := by
    simp only [sf, sf_sumE (E := E) τ2 aLB aRB a b t2A t2B haw hbw hAa hAb]; rfl
  have sf2 : sf E τ2 (.bin .xor (sumE aLC aRC) (.r lpTC)) = true := by
    simp only [sf, sf_sumE (E := E) τ2 aLC aRC a b t2A t2B haw hbw hAa hAb]; rfl
  have cS := cnt_succ (qP fb fc TB TC x) RL b hb
  have iS := inn_succ fb fc TB TC Fm x RL b hb
  rw [← hy] at cS iS
  have lI := length_inn_le fb fc TB TC Fm x (RL.take b)
  have lT : (RL.take b).length ≤ b := List.length_take_le _ _
  have lF : ((RL.take b).filter (qP fb fc TB TC x)).length ≤ b := (List.length_filter_le _ _).trans lT
  -- the no-hit cases
  have noHit : qP fb fc TB TC x y = false → ∀ c, den E (pIn aLB aLC aRX aRB aRC aFnd) τ1 = (.ok τ2, c) →
      c ≤ 80 → ∃ τ' c1, den E (pIn aLB aLC aRX aRB aRC aFnd) (τ.set lpB b) = (.ok τ', c1) ∧ c1 ≤ 80 ∧
        JInv aFnd fb fc TB TC Fm x RL f0 c0 em0 σ (b + 1) τ' := by
    intro hq c hd hc
    refine ⟨τ2, c, hd, hc, ?_⟩
    unfold JInv; rw [cS, iS]; simp only [hq, if_false, Bool.false_eq_true, false_and, List.append_nil, add_zero]
    refine ⟨by simp [τ2, i1], by simp [τ2, i2], fun i hi => by simp [τ2]; exact i3 i hi,
      fun i hi => by simp [τ2]; exact i4 i hi, r2, ar2, by simp [τ2, i7]⟩
  by_cases hB : fb x + fb y = TB
  · have e1' : ev E τ2 (.bin .xor (sumE aLB aRB) (.r lpTB)) = 0 := by rw [e1]; exact zB.mpr hB
    by_cases hC : fc x + fc y = TC
    · have e2' : ev E τ2 (.bin .xor (sumE aLC aRC) (.r lpTC)) = 0 := by rw [e2]; exact zC.mpr hC
      have hd0 : den E (pIn aLB aLC aRX aRB aRC aFnd) τ1 = (.ok τ2, 5 + (1 + ecost (.bin .xor (sumE aLB aRB)
          (.r lpTB)) + 2 + (1 + ecost (.bin .xor (sumE aLC aRC) (.r lpTC)) + 2 + 0))) := by
        rw [pIn, den_seq_ok d1, al_ite_e0 sf1 e1' hw, al_ite_e0 sf2 e2' hw]; simp only [den]
      exact noHit (by simp [qP, hB, hC]) _ hd0 (by simp [sumE])
    · have e2' : 0 < ev E τ2 (.bin .xor (sumE aLC aRC) (.r lpTC)) := by
        rw [e2]; exact Nat.pos_of_ne_zero (fun h => hC (zC.mp h))
      have hq : qP fb fc TB TC x y = true := by simp [qP, hB, hC]
      -- the hit
      have t2C : τ2.reg lpCnt = c0 + ((RL.take b).filter (qP fb fc TB TC x)).length := by simp [τ2, i1]
      have dC := al_inc (E := E) τ2 lpCnt (by rw [t2C]; omega)
      set τ3 := τ2.set lpCnt (τ2.reg lpCnt + 1) with hτ3
      have t3X : τ3.reg lpX = x := by
        rw [hτ3, St.set_reg, if_neg (by decide), r2 _ (by decide) (by decide) (by decide) (by decide), hXr]
      have t3Y : τ3.reg lpY = y := by simp [τ3, τ2]
      have eA : ev E τ3 (.bin .and (.r lpX) (.r lpY)) = x &&& y := by
        simp [ev, opv, t3X, t3Y, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hyw]
      have sfA : sf E τ3 (.bin .and (.r lpX) (.r lpY)) = true := rfl
      by_cases hd : x &&& y = 0
      · have t3F : τ3.reg asF = f0 + (em0 ++ inn fb fc TB TC Fm x (RL.take b)).length := by simp [τ3, τ2, i2]
        have t3f : τ3.reg afF = Fm := by
          rw [hτ3, St.set_reg, if_neg (by decide), r2 _ (by decide) (by decide) (by decide) (by decide), hF]
        have hlen : (em0 ++ inn fb fc TB TC Fm x (RL.take b)).length ≤ em0.length + RL.length := by
          simp only [List.length_append]; omega
        have hFw' : τ3.reg asF < 2 ^ E.w := by rw [t3F]; omega
        have hAF : E.A * (τ3.reg asF + 1) ≤ 2 ^ (E.w - 1) := by
          rw [t3F]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAf
        set v := (x ||| y) ^^^ Fm with hv
        have hvw : v < 2 ^ E.w := Nat.xor_lt_two_pow (Nat.or_lt_two_pow hx hyw) hFw
        have dS : den E (.sto aFnd (.r asF) (.bin .xor (.bin .or (.r lpX) (.r lpY)) (.r afF))) τ3 =
            (.ok (τ3.setA aFnd (τ3.reg asF) v), 9) := by
          simp [den, ev, sf, opv, t3X, t3Y, t3f, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hyw, Nat.mod_eq_of_lt hFw,
            Nat.mod_eq_of_lt hFw', hAF, hv]
        have hdI := al_inc (E := E) (τ3.setA aFnd (τ3.reg asF) v) asF (by simp; omega)
        refine ⟨_, _, by rw [pIn, den_seq_ok d1, al_ite_e0 sf1 e1' hw, al_ite_pos sf2 e2' hw, pHit, den_seq_ok dC,
          al_ite_e0 sfA (by rw [eA]; exact hd) hw, den_seq_ok dS, hdI], by simp [sumE], ?_⟩
        unfold JInv; rw [cS, iS]; simp only [hq, hd, and_self, if_true, ← hv, ← List.append_assoc]
        have e : (em0 ++ inn fb fc TB TC Fm x (RL.take b) ++ [v]).length =
            (em0 ++ inn fb fc TB TC Fm x (RL.take b)).length + 1 := by simp; omega
        refine ⟨by simp [τ3, t2C, Nat.add_assoc], by simp [t3F, e, Nat.add_assoc], ?_, ?_, ?_, ?_,
          by simp [τ3, τ2, i7]⟩
        · intro i hi
          rw [e] at hi
          simp only [St.set_arr, St.setA_arr, true_and, t3F]
          rcases Nat.lt_or_ge i (em0 ++ inn fb fc TB TC Fm x (RL.take b)).length with hi' | hi'
          · rw [if_neg (by omega), List.getElem_append_left hi']; simp [τ3, τ2]; exact i3 i hi'
          · rw [if_pos (by omega)]; simp [show i = (em0 ++ inn fb fc TB TC Fm x (RL.take b)).length by omega]
        · intro i hi; simp only [St.set_arr, St.setA_arr, true_and, t3F]; rw [if_neg (by omega)]
          simp [τ3, τ2]; exact i4 i hi
        · intro z h1 h2 h3 h4; simp [τ3, h1, h2]; exact r2 z h1 h2 h3 h4
        · intro a' h; simp only [St.set_arr, St.setA_arr, h, false_and, if_false]
          funext i; simp [τ3, τ2, h, i6 a' h]
      · have eA' : 0 < ev E τ3 (.bin .and (.r lpX) (.r lpY)) := by rw [eA]; exact Nat.pos_of_ne_zero hd
        refine ⟨_, _, by rw [pIn, den_seq_ok d1, al_ite_e0 sf1 e1' hw, al_ite_pos sf2 e2' hw, pHit, den_seq_ok dC,
          al_ite_pos sfA eA' hw]; simp only [den]; rfl, by simp [sumE], ?_⟩
        unfold JInv; rw [cS, iS]; simp only [hq, hd, and_false, if_true, if_false, List.append_nil]
        refine ⟨by simp [τ3, t2C, Nat.add_assoc], by simp [τ3, τ2, i2], fun i hi => by simp [τ3, τ2]; exact i3 i hi,
          fun i hi => by simp [τ3, τ2]; exact i4 i hi, ?_, fun a' h => by simp [τ3, ar2 a' h], by simp [τ3, τ2, i7]⟩
        intro z h1 h2 h3 h4; simp [τ3, h1]; exact r2 z h1 h2 h3 h4
  · have e1' : 0 < ev E τ2 (.bin .xor (sumE aLB aRB) (.r lpTB)) := by
      rw [e1]; exact Nat.pos_of_ne_zero (fun h => hB (zB.mp h))
    have hd0 : den E (pIn aLB aLC aRX aRB aRC aFnd) τ1 = (.ok τ2, 5 + (1 + ecost (.bin .xor (sumE aLB aRB)
        (.r lpTB)) + 1 + 0)) := by
      rw [pIn, den_seq_ok d1, al_ite_pos sf1 e1' hw]; simp only [den]
    exact noHit (by simp [qP, hB]) _ hd0 (by simp [sumE])

theorem pcntL_take_succ (fb fc : ℕ → ℤ) (TB TC : ℤ) (LL RL : List ℕ) (a : ℕ) (ha : a < LL.length) :
    pcntL fb fc TB TC (LL.take (a + 1)) RL = pcntL fb fc TB TC (LL.take a) RL +
      (RL.filter (qP fb fc TB TC LL[a])).length := by
  unfold pcntL; rw [take_succ_eq LL a ha, List.map_append, List.sum_append]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem pfndL_take_succ (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm : ℕ) (LL RL : List ℕ) (a : ℕ) (ha : a < LL.length) :
    pfndL fb fc TB TC Fm (LL.take (a + 1)) RL = pfndL fb fc TB TC Fm (LL.take a) RL ++ inn fb fc TB TC Fm LL[a] RL := by
  unfold pfndL; rw [take_succ_eq LL a ha, List.flatMap_append]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem pcntL_le (fb fc : ℕ → ℤ) (TB TC : ℤ) (RL : List ℕ) : ∀ LL : List ℕ,
    pcntL fb fc TB TC LL RL ≤ LL.length * RL.length
  | [] => by simp [pcntL]
  | x :: l => by
    have := pcntL_le fb fc TB TC RL l
    have h2 : (RL.filter (qP fb fc TB TC x)).length ≤ RL.length := List.length_filter_le _ _
    simp only [pcntL, List.map_cons, List.sum_cons, List.length_cons] at this ⊢; nlinarith

theorem pfndL_le (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm : ℕ) (RL : List ℕ) : ∀ LL : List ℕ,
    (pfndL fb fc TB TC Fm LL RL).length ≤ LL.length * RL.length
  | [] => by simp [pfndL]
  | x :: l => by
    have := pfndL_le fb fc TB TC Fm RL l
    have h2 := length_inn_le fb fc TB TC Fm x RL
    simp only [pfndL, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢; nlinarith

/-- The pairing loop's state after `a` outer passes. -/
def KInv (aFnd : ℕ) (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm : ℕ) (LL RL : List ℕ) (f0 c0 : ℕ) (σ : St) (a : ℕ)
    (τ : St) : Prop :=
  τ.reg lpCnt = c0 + pcntL fb fc TB TC (LL.take a) RL ∧
    τ.reg asF = f0 + (pfndL fb fc TB TC Fm (LL.take a) RL).length ∧
    (∀ i (hi : i < (pfndL fb fc TB TC Fm (LL.take a) RL).length),
      τ.arr aFnd (f0 + i) = (pfndL fb fc TB TC Fm (LL.take a) RL)[i]) ∧
    (∀ i, i < f0 → τ.arr aFnd i = σ.arr aFnd i) ∧
    (∀ y, y ∉ lpW → τ.reg y = σ.reg y) ∧
    (∀ a', a' ≠ aFnd → τ.arr a' = σ.arr a') ∧ τ.pos = σ.pos

theorem pairC_den (aLX aLB aLC aRX aRB aRC aFnd : ℕ) (fb fc : ℕ → ℤ) (TB TC : ℤ) (Fm : ℕ) (LL RL : List ℕ)
    (f0 c0 : ℕ) (σ : St) (hw : 1 ≤ E.w)
    (hFa : aFnd ≠ aLX ∧ aFnd ≠ aLB ∧ aFnd ≠ aLC ∧ aFnd ≠ aRX ∧ aFnd ≠ aRB ∧ aFnd ≠ aRC)
    (hF : σ.reg afF = Fm) (hFw : Fm < 2 ^ E.w)
    (hLX : ∀ a (ha : a < LL.length), σ.arr aLX a = LL[a]) (hLw : ∀ v ∈ LL, v < 2 ^ E.w)
    (hLB : ∀ a (ha : a < LL.length), σ.arr aLB a = zenc E.w (fb LL[a]))
    (hLC : ∀ a (ha : a < LL.length), σ.arr aLC a = zenc E.w (fc LL[a]))
    (hRX : ∀ b (hb : b < RL.length), σ.arr aRX b = RL[b]) (hRw : ∀ v ∈ RL, v < 2 ^ E.w)
    (hRB : ∀ b (hb : b < RL.length), σ.arr aRB b = zenc E.w (fb RL[b]))
    (hRC : ∀ b (hb : b < RL.length), σ.arr aRC b = zenc E.w (fc RL[b]))
    (hNL : σ.reg lpNL = LL.length) (hNR : σ.reg lpNR = RL.length)
    (hLl : LL.length < 2 ^ E.w) (hAL : E.A * (LL.length + 1) ≤ 2 ^ (E.w - 1))
    (hRl : RL.length < 2 ^ E.w) (hAR : E.A * (RL.length + 1) ≤ 2 ^ (E.w - 1))
    (hTB : σ.reg lpTB = zenc E.w TB) (hTC : σ.reg lpTC = zenc E.w TC)
    (hbd : ∀ v, |fb v| ≤ 2 ^ (E.w - 3) ∧ |fc v| ≤ 2 ^ (E.w - 3)) (hw3 : 3 ≤ E.w)
    (hTBb : |TB| < 2 ^ (E.w - 1)) (hTCb : |TC| < 2 ^ (E.w - 1))
    (hC0 : σ.reg lpCnt = c0) (hF0 : σ.reg asF = f0)
    (hcw : c0 + LL.length * RL.length + RL.length + 1 < 2 ^ E.w)
    (hfw : f0 + LL.length * RL.length + RL.length + 1 < 2 ^ E.w)
    (hAf : E.A * (f0 + LL.length * RL.length + RL.length + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E (pairC aLX aLB aLC aRX aRB aRC aFnd) σ = (.ok τ, c) ∧
      c ≤ LL.length * (83 * RL.length + 11) + 3 ∧
      τ.reg lpCnt = c0 + pcntL fb fc TB TC LL RL ∧
      τ.reg asF = f0 + (pfndL fb fc TB TC Fm LL RL).length ∧
      (∀ i (hi : i < (pfndL fb fc TB TC Fm LL RL).length), τ.arr aFnd (f0 + i) = (pfndL fb fc TB TC Fm LL RL)[i]) ∧
      (∀ i, i < f0 → τ.arr aFnd i = σ.arr aFnd i) ∧
      (∀ y, y ∉ lpW → τ.reg y = σ.reg y) ∧ (∀ a', a' ≠ aFnd → τ.arr a' = σ.arr a') ∧ τ.pos = σ.pos := by
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := pOut aLX aLB aLC aRX aRB aRC aFnd) (c := lpA) (n := lpNL)
    (σ := σ) (by rw [hNL]; exact hLl) (83 * RL.length + 8) (KInv aFnd fb fc TB TC Fm LL RL f0 c0 σ)
    ⟨by simp [hC0, pcntL], by simp [hF0, pfndL], by simp [pfndL], fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    (by
      intro a ha τ hI
      rw [hNL] at ha
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hI
      set τ1 := τ.set lpA a with hτ1
      have haw : a < 2 ^ E.w := by omega
      have hAa : E.A * (a + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAL
      have t1A : τ1.reg lpA = a := by simp [τ1]
      have ar1 : ∀ a', a' ≠ aFnd → τ1.arr a' = σ.arr a' := fun a' h => by simp [τ1, k6 a' h]
      set x := LL[a] with hx
      have hxw : x < 2 ^ E.w := hLw x (List.getElem_mem _)
      have d1 := al_ldr (E := E) τ1 lpX aLX lpA (by rw [t1A]; exact haw) (by rw [t1A]; exact hAa)
        (by rw [t1A, ar1 _ (Ne.symm hFa.1), hLX a ha]; exact hxw)
      rw [t1A, ar1 _ (Ne.symm hFa.1), hLX a ha] at d1
      set τ2 := τ1.set lpX x with hτ2
      have r2 : ∀ y, y ∉ lpW → τ2.reg y = σ.reg y := by
        intro y hy; simp only [lpW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        rw [hτ2, St.set_reg, if_neg hy.2.2.1, hτ1, St.set_reg, if_neg hy.1]
        exact k5 y (by simp only [lpW, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hy)
      have ar2 : ∀ a', a' ≠ aFnd → τ2.arr a' = σ.arr a' := fun a' h => by simp [τ2, ar1 a' h]
      have nb : ∀ y : ℕ, y ∈ [afF, lpNR, lpTB, lpTC] → τ2.reg y = σ.reg y := by
        intro y hy; apply r2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        simp only [lpW, List.mem_cons, List.not_mem_nil, or_false]; omega
      have lc := pcntL_le fb fc TB TC RL (LL.take a)
      have lf := pfndL_le fb fc TB TC Fm RL (LL.take a)
      have lt : (LL.take a).length ≤ a := List.length_take_le _ _
      have hmul : (LL.take a).length * RL.length + RL.length ≤ LL.length * RL.length := by
        have : (LL.take a).length + 1 ≤ LL.length := by omega
        nlinarith
      have hNR2 : τ2.reg lpNR = RL.length := by rw [nb _ (by simp), hNR]
      obtain ⟨τ', c2, hr2, hc2, hJ⟩ := rep_inv (E := E) (s := pIn aLB aLC aRX aRB aRC aFnd) (c := lpB) (n := lpNR)
        (σ := τ2) (by rw [hNR2]; exact hRl) 80
        (JInv aFnd fb fc TB TC Fm x RL f0 (c0 + pcntL fb fc TB TC (LL.take a) RL)
          (pfndL fb fc TB TC Fm (LL.take a) RL) τ2)
        ⟨by simp [τ2, τ1, k1], by simp [τ2, τ1, k2, inn], by simpa [τ2, τ1, inn] using k3, fun _ _ => rfl,
          fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩
        (fun b hb τ hJ => pIn_step aLB aLC aRX aRB aRC aFnd fb fc TB TC Fm x a RL f0
          (c0 + pcntL fb fc TB TC (LL.take a) RL) (pfndL fb fc TB TC Fm (LL.take a) RL) τ2 hw
          hFa.2 (by simp [τ2]) hxw (by simp [τ2, τ1]) haw hAa (by rw [nb _ (by simp), hF]) hFw
          (by rw [ar2 _ (Ne.symm hFa.2.1), hLB a ha]) (by rw [ar2 _ (Ne.symm hFa.2.2.1), hLC a ha])
          (fun b hb => by rw [ar2 _ (Ne.symm hFa.2.2.2.1)]; exact hRX b hb) hRw
          (fun b hb => by rw [ar2 _ (Ne.symm hFa.2.2.2.2.1)]; exact hRB b hb)
          (fun b hb => by rw [ar2 _ (Ne.symm hFa.2.2.2.2.2)]; exact hRC b hb) hRl hAR
          (by rw [nb _ (by simp), hTB]) (by rw [nb _ (by simp), hTC]) hbd hw3 hTBb hTCb (by omega) (by omega)
          (le_trans (Nat.mul_le_mul_left _ (by omega)) hAf) b (by rw [hNR2] at hb; exact hb) τ hJ)
      rw [hNR2] at hr2 hc2 hJ
      obtain ⟨hj1, hj2, hj3, hj4, hj5, hj6, hj7⟩ := hJ
      rw [List.take_length] at hj1 hj2 hj3
      refine ⟨τ'.set lpB RL.length, 5 + c2, ?_, by omega, ?_⟩
      · rw [pOut, den_seq_ok d1, hr2]
      have pc := pcntL_take_succ fb fc TB TC LL RL a ha
      have pf := pfndL_take_succ fb fc TB TC Fm LL RL a ha
      rw [← hx] at pc pf
      refine ⟨by simp [hj1, pc, Nat.add_assoc], by simp [hj2, pf], ?_, ?_, ?_, ?_, by simp [hj7, τ2, τ1, k7]⟩
      · rw [pf]; intro i hi; simp only [St.set_arr]; exact hj3 i hi
      · intro i hi; simp only [St.set_arr]; rw [hj4 i hi]; simp [τ2, τ1, k4 i hi]
      · intro y hy; simp only [lpW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        rw [St.set_reg, if_neg hy.2.1, hj5 y hy.2.2.2.2.1 hy.2.2.2.2.2 hy.2.2.2.1 hy.2.1]
        exact r2 y (by simp only [lpW, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hy)
      · intro a' h; simp only [St.set_arr]; rw [hj6 a' h]; exact ar2 a' h)
  rw [hNL] at hr hc hI
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hI
  rw [List.take_length] at k1 k2 k3
  refine ⟨τ.set lpA LL.length, c', hr, by omega, by simp [k1], by simp [k2], by simpa using k3,
    by simpa using k4, ?_, by simpa using k6, by simp [k7]⟩
  intro y hy; simp only [lpW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  rw [St.set_reg, if_neg hy.1]; exact k5 y (by simp only [lpW, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hy)

end

end SS.Fast.Impl.HL
