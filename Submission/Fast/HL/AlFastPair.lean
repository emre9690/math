import Submission.Fast.HL.AlFastJoin

/-!
# Fast alias output: the pairing by a sorted join

With the left list in `yaLX/yaLB/yaLC` and the right list in `yaRX/yaRB/yaRC`, the right masks are keyed by
`((b + W) * SC + (c + W)) * NR + i` and sorted; for each left mask `x` two blocks of the sorted keys are visited:
those whose `b`-part matches `TB - b(x)` and whose `c`-part is below, resp. above, `TC - c(x)`.  Every visited
pair is counted (`lpCnt`) and its mask emitted as in `pHit`; a block pair that would take the count past `cap`
saturates the count at `cap + 1` instead.  Registers 1630–1643, arrays 1610–1617.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "ypT" => (1630 : ℕ)
scoped notation "ypI" => (1631 : ℕ)
scoped notation "ypSC" => (1632 : ℕ)
scoped notation "ypBt" => (1633 : ℕ)
scoped notation "ypG" => (1634 : ℕ)
scoped notation "ypL1" => (1635 : ℕ)
scoped notation "ypN1" => (1636 : ℕ)
scoped notation "ypL2" => (1637 : ℕ)
scoped notation "ypN2" => (1638 : ℕ)
scoped notation "ypD" => (1639 : ℕ)
scoped notation "ypK" => (1640 : ℕ)
scoped notation "ypLo" => (1641 : ℕ)
scoped notation "ypLn" => (1642 : ℕ)
scoped notation "ypF0" => (1643 : ℕ)

scoped notation "yaLX" => (1610 : ℕ)
scoped notation "yaLB" => (1611 : ℕ)
scoped notation "yaLC" => (1612 : ℕ)
scoped notation "yaRX" => (1613 : ℕ)
scoped notation "yaRB" => (1614 : ℕ)
scoped notation "yaRC" => (1615 : ℕ)
scoped notation "yaRK" => (1616 : ℕ)
scoped notation "yaRS" => (1617 : ℕ)

/-- The state after one visited pair. -/
def hitSt (τ : St) (x y Fm : ℕ) : St :=
  if x &&& y = 0 then
    ((τ.set lpCnt (τ.reg lpCnt + 1)).setA zaFnd (τ.reg asF) ((x ||| y) ^^^ Fm)).set asF (τ.reg asF + 1)
  else τ.set lpCnt (τ.reg lpCnt + 1)

theorem emL_snoc (Fm x : ℕ) (l : List ℕ) (y : ℕ) :
    emL Fm x (l ++ [y]) = emL Fm x l ++ (if x &&& y = 0 then [(x ||| y) ^^^ Fm] else []) := by
  unfold emL; rw [List.filter_append, List.map_append]; by_cases h : x &&& y = 0 <;> simp [h]

theorem emL_len_le (Fm x : ℕ) (l : List ℕ) : (emL Fm x l).length ≤ l.length := by
  unfold emL; rw [List.length_map]; exact List.length_filter_le _ _

section
variable {E : Env}

theorem pHit_den (τ : St) (x y Fm : ℕ) (hw : 1 ≤ E.w) (hX : τ.reg lpX = x) (hY : τ.reg lpY = y)
    (hF : τ.reg afF = Fm) (hx : x < 2 ^ E.w) (hy : y < 2 ^ E.w) (hFw : Fm < 2 ^ E.w)
    (hc : τ.reg lpCnt + 1 < 2 ^ E.w) (hf : τ.reg asF + 1 < 2 ^ E.w) (hA : E.A * (τ.reg asF + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ c, den E (pHit zaFnd) τ = (.ok (hitSt τ x y Fm), c) ∧ c ≤ 30 := by
  have dC := al_inc (E := E) τ lpCnt hc
  set τ3 := τ.set lpCnt (τ.reg lpCnt + 1) with hτ3
  have t3X : τ3.reg lpX = x := by simp [τ3, hX]
  have t3Y : τ3.reg lpY = y := by simp [τ3, hY]
  have eA : ev E τ3 (.bin .and (.r lpX) (.r lpY)) = x &&& y := by
    simp [ev, opv, t3X, t3Y, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  have sfA : sf E τ3 (.bin .and (.r lpX) (.r lpY)) = true := rfl
  by_cases hd : x &&& y = 0
  · have t3F : τ3.reg asF = τ.reg asF := by simp [τ3]
    have t3f : τ3.reg afF = Fm := by simp [τ3, hF]
    have hvw : (x ||| y) ^^^ Fm < 2 ^ E.w := Nat.xor_lt_two_pow (Nat.or_lt_two_pow hx hy) hFw
    have dS : den E (.sto zaFnd (.r asF) (.bin .xor (.bin .or (.r lpX) (.r lpY)) (.r afF))) τ3 =
        (.ok (τ3.setA zaFnd (τ3.reg asF) ((x ||| y) ^^^ Fm)), 9) := by
      simp [den, ev, sf, opv, t3X, t3Y, t3f, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hFw,
        Nat.mod_eq_of_lt (show τ3.reg asF < 2 ^ E.w by rw [t3F]; omega), t3F, hA, hvw,
        Nat.mod_eq_of_lt (show τ.reg asF < 2 ^ E.w by omega)]
    have hdI := al_inc (E := E) (τ3.setA zaFnd (τ3.reg asF) ((x ||| y) ^^^ Fm)) asF (by simp [t3F]; omega)
    have e : hitSt τ x y Fm = (τ3.setA zaFnd (τ3.reg asF) ((x ||| y) ^^^ Fm)).set asF
        ((τ3.setA zaFnd (τ3.reg asF) ((x ||| y) ^^^ Fm)).reg asF + 1) := by
      simp only [hitSt, if_pos hd]; simp [τ3]
    rw [e]
    refine ⟨_, by rw [pHit, den_seq_ok dC, al_ite_e0 sfA (by rw [eA]; exact hd) hw, den_seq_ok dS, hdI], ?_⟩
    simp
  · have eA' : 0 < ev E τ3 (.bin .and (.r lpX) (.r lpY)) := by rw [eA]; exact Nat.pos_of_ne_zero hd
    refine ⟨_, by rw [pHit, den_seq_ok dC, al_ite_pos sfA eA' hw]; simp only [den, hitSt, if_neg hd]; rfl, by simp⟩

/-- One visited pair of a block. -/
def emBody : Cm :=
  .seq (.asg ypK (.bin .rem (.ld yaRS (.bin .add (.r ypLo) (.r ypD))) (.r lpNR)))
    (.seq (.asg lpY (.ld yaRX (.r ypK))) (pHit zaFnd))

/-- A block of visited pairs. -/
def emB : Cm := .rep ypD ypLn emBody

/-- The visited right masks of a block. -/
def blY (S R : List ℕ) (NR lo d : ℕ) : List ℕ := ((S.drop lo).take d).map fun k => gD R (k % NR)

def EBI (S R : List ℕ) (NR lo x Fm c0 f0 : ℕ) (em0 : List ℕ) (σ0 : St) (d : ℕ) (τ : St) : Prop :=
  τ.reg lpCnt = c0 + d ∧ τ.reg asF = f0 + (em0 ++ emL Fm x (blY S R NR lo d)).length ∧
    (∀ i (hi : i < (em0 ++ emL Fm x (blY S R NR lo d)).length),
      τ.arr zaFnd (f0 + i) = (em0 ++ emL Fm x (blY S R NR lo d))[i]) ∧
    (∀ i < f0, τ.arr zaFnd i = σ0.arr zaFnd i) ∧
    (∀ y, y ≠ ypD → y ≠ ypK → y ≠ lpY → y ≠ lpCnt → y ≠ asF → τ.reg y = σ0.reg y) ∧
    (∀ a, a ≠ zaFnd → τ.arr a = σ0.arr a) ∧ τ.pos = σ0.pos

theorem blY_succ (S R : List ℕ) (NR lo d : ℕ) (h : lo + d < S.length) :
    blY S R NR lo (d + 1) = blY S R NR lo d ++ [gD R (S[lo + d] % NR)] := by
  unfold blY; rw [take_drop_succ S lo d h, List.map_append]; rfl

theorem emB_den (S R : List ℕ) (NR lo len x Fm c0 f0 : ℕ) (em0 : List ℕ) (σ0 : St)
    (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w) (hS : ArrL yaRS S σ0) (hR : ArrL yaRX R σ0)
    (hlo : σ0.reg ypLo = lo) (hln : σ0.reg ypLn = len) (hNR : σ0.reg lpNR = NR) (hld : lo + len ≤ S.length)
    (hNRw : NR < 2 ^ E.w) (hAS : E.A * (S.length + 1) ≤ 2 ^ (E.w - 1)) (hSk : ∀ k ∈ S, k % NR < R.length)
    (hAR : E.A * (R.length + 1) ≤ 2 ^ (E.w - 1)) (hRw : ∀ y ∈ R, y < 2 ^ E.w)
    (hX : σ0.reg lpX = x) (hx : x < 2 ^ E.w) (hF : σ0.reg afF = Fm) (hFw : Fm < 2 ^ E.w)
    (hc0 : σ0.reg lpCnt = c0) (hf0 : σ0.reg asF = f0 + em0.length)
    (he0 : ∀ i (hi : i < em0.length), σ0.arr zaFnd (f0 + i) = em0[i])
    (hcw : c0 + len + 1 < 2 ^ E.w) (hfw : f0 + em0.length + len + 1 < 2 ^ E.w)
    (hAf : E.A * (f0 + em0.length + len + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E emB σ0 = (.ok (τ.set ypD len), c) ∧ c ≤ len * 60 + 3 ∧
      EBI S R NR lo x Fm c0 f0 em0 σ0 len τ := by
  have hlnw : len < 2 ^ E.w := by omega
  have hSl : S.length < 2 ^ E.w := lt_of_A hA1 hw hAS
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := emBody) (c := ypD) (n := ypLn) (σ := σ0)
    (by rw [hln]; exact hlnw) 57 (EBI S R NR lo x Fm c0 f0 em0 σ0)
    ⟨by rw [hc0]; rfl, by simp [blY, emL, hf0], fun i hi => by simp [blY, emL] at hi ⊢; exact he0 i hi,
      fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩
    (fun d hd τ hI => by
      rw [hln] at hd
      obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
      set τ1 := τ.set ypD d
      have r1 : ∀ y, y ≠ ypD → y ≠ ypK → y ≠ lpY → y ≠ lpCnt → y ≠ asF → τ1.reg y = σ0.reg y :=
        fun y h1 h2 h3 h4 h5 => by simp [τ1, h1, i5 y h1 h2 h3 h4 h5]
      have a1 : ∀ a, a ≠ zaFnd → τ1.arr a = σ0.arr a := fun a h => by simp [τ1, i6 a h]
      have hld' : lo + d < S.length := by omega
      have hix : ev E τ1 (.bin .add (.r ypLo) (.r ypD)) = lo + d :=
        ev_add (ev_r' (by rw [r1 _ (by decide) (by decide) (by decide) (by decide) (by decide), hlo]) (by omega))
          (ev_r' (by simp [τ1]) (by omega)) (by omega)
      have hAi : E.A * (lo + d + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAS
      have hvS : ev E τ1 (.ld yaRS (.bin .add (.r ypLo) (.r ypD))) = S[lo + d] := by
        rw [ev_ld hix, a1 _ (by decide), hS _ hld']
      have hk := hSk _ (List.getElem_mem hld')
      have hv1 : ev E τ1 (.bin .rem (.ld yaRS (.bin .add (.r ypLo) (.r ypD))) (.r lpNR)) = S[lo + d] % NR :=
        ev_rem hvS (ev_r' (by rw [r1 _ (by decide) (by decide) (by decide) (by decide) (by decide), hNR]) hNRw)
      have hs1 : sf E τ1 (.bin .rem (.ld yaRS (.bin .add (.r ypLo) (.r ypD))) (.r lpNR)) = true := by
        simp only [sf, hix, Bool.and_true, Bool.true_and, decide_eq_true_eq]; exact hAi
      have hRl : R.length < 2 ^ E.w := lt_of_A hA1 hw hAR
      have d1 := den_asg_eq (E := E) (x := ypK) hs1 hv1 (by omega)
      set τ2 := τ1.set ypK (S[lo + d] % NR)
      have hAk : E.A * (τ2.reg ypK + 1) ≤ 2 ^ (E.w - 1) := by
        simp only [τ2, St.set_reg, if_true]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAR
      have hyv : τ2.arr yaRX (τ2.reg ypK) = R[S[lo + d] % NR] := by
        simp only [τ2, St.set_arr, St.set_reg, if_true]; rw [a1 _ (by decide), hR _ hk]
      have hyw : R[S[lo + d] % NR] < 2 ^ E.w := hRw _ (List.getElem_mem _)
      have d2 := al_ldr (E := E) τ2 lpY yaRX ypK (by simp [τ2]; omega) hAk (by rw [hyv]; exact hyw)
      rw [hyv] at d2
      set τ3 := τ2.set lpY R[S[lo + d] % NR]
      have r3 : ∀ y, y ≠ ypD → y ≠ ypK → y ≠ lpY → y ≠ lpCnt → y ≠ asF → τ3.reg y = σ0.reg y :=
        fun y h1 h2 h3 h4 h5 => by simp [τ3, τ2, h2, h3]; exact r1 y h1 h2 h3 h4 h5
      have t3C : τ3.reg lpCnt = c0 + d := by simp [τ3, τ2, τ1, i1]
      have t3F : τ3.reg asF = f0 + (em0 ++ emL Fm x (blY S R NR lo d)).length := by simp [τ3, τ2, τ1, i2]
      have hlb : (em0 ++ emL Fm x (blY S R NR lo d)).length ≤ em0.length + d := by
        have := emL_len_le Fm x (blY S R NR lo d)
        have : (blY S R NR lo d).length ≤ d := by simp [blY]
        simp only [List.length_append]; omega
      obtain ⟨c3, d3, hc3⟩ := pHit_den (E := E) τ3 x R[S[lo + d] % NR] Fm hw
        (by rw [r3 _ (by decide) (by decide) (by decide) (by decide) (by decide), hX]) (by simp [τ3]) 
        (by rw [r3 _ (by decide) (by decide) (by decide) (by decide) (by decide), hF]) hx hyw hFw
        (by rw [t3C]; omega) (by rw [t3F]; omega) (by rw [t3F]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAf)
      refine ⟨_, _, by rw [emBody, den_seq_ok d1, den_seq_ok d2, d3], by simp [ecost]; omega, ?_⟩
      have hbs := blY_succ S R NR lo d hld'
      rw [gD_eq R _ hk] at hbs
      have hgS : (S.drop lo).length ≥ d + 1 := by simp; omega
      unfold EBI; rw [hbs, emL_snoc, ← List.append_assoc]
      by_cases hd0 : x &&& R[S[lo + d] % NR] = 0
      · simp only [hitSt, if_pos hd0]
        refine ⟨by simp [t3C]; omega, by simp [t3F]; omega, ?_, ?_, ?_, ?_, by simp [τ3, τ2, τ1, i7]⟩
        · intro i hi
          simp only [St.set_arr, St.setA_arr, true_and, t3F]
          simp only [List.length_append, List.length_singleton] at hi
          rcases Nat.lt_or_ge i (em0 ++ emL Fm x (blY S R NR lo d)).length with hi' | hi'
          · rw [if_neg (by omega), List.getElem_append_left hi']
            simp [τ3, τ2, τ1]; exact i3 i hi'
          · rw [if_pos (by simp only [List.length_append] at hi' ⊢; omega)]
            simp [show i = (em0 ++ emL Fm x (blY S R NR lo d)).length by simp only [List.length_append] at hi' ⊢; omega]
        · intro i hi; simp only [St.set_arr, St.setA_arr, true_and, t3F]; rw [if_neg (by omega)]
          simp [τ3, τ2, τ1]; exact i4 i hi
        · intro y h1 h2 h3 h4 h5; simp [h4, h5]; exact r3 y h1 h2 h3 h4 h5
        · intro a h; simp only [St.set_arr, St.setA_arr, h, false_and, if_false]
          funext i; simp [τ3, τ2, τ1, h, i6 a h]
      · simp only [hitSt, if_neg hd0, if_neg hd0, List.append_nil]
        refine ⟨by simp [t3C]; omega, by simp [t3F], fun i hi => by simp [τ3, τ2, τ1]; exact i3 i hi,
          fun i hi => by simp [τ3, τ2, τ1]; exact i4 i hi, ?_, fun a h => by simp [τ3, τ2, τ1, i6 a h],
          by simp [τ3, τ2, τ1, i7]⟩
        intro y h1 h2 h3 h4 h5; simp [h4]; exact r3 y h1 h2 h3 h4 h5)
  rw [hln] at hr hc hI
  exact ⟨τ, c', hr, by omega, hI⟩

end

/-! ## The right keys -/

def rkE : Ex :=
  .bin .add (.bin .mul (.bin .add (.bin .mul (.bin .add (.ld yaRB (.r ypI)) (.r zqW)) (.r ypSC))
    (.bin .add (.ld yaRC (.r ypI)) (.r zqW))) (.r lpNR)) (.r ypI)

def rkBody : Cm := .sto yaRK (.r ypI) rkE

def rkC : Cm := .rep ypI lpNR rkBody

/-- The packed `b`/`c` part of a right key. -/
def kvF (w W SC : ℕ) (RB RC : List ℕ) (j : ℕ) : ℕ := (gD RB j + W) % 2 ^ w * SC + (gD RC j + W) % 2 ^ w

section
variable {E : Env}

theorem kvF_lt (w W SC : ℕ) (RB RC : List ℕ) (j : ℕ) (hj : j < RB.length) (hjc : j < RC.length)
    (hB : ∀ v ∈ RB, (v + W) % 2 ^ w < SC) (hC : ∀ v ∈ RC, (v + W) % 2 ^ w < SC) :
    kvF w W SC RB RC j < SC * SC := by
  unfold kvF
  have h1 := hB _ (List.getElem_mem hj)
  have h2 := hC _ (List.getElem_mem hjc)
  rw [gD_eq _ _ hj, gD_eq _ _ hjc]
  generalize (RB[j] + W) % 2 ^ w = a at h1 ⊢
  generalize (RC[j] + W) % 2 ^ w = b at h2 ⊢
  have : a * SC + b < (a + 1) * SC := by rw [Nat.add_mul, one_mul]; omega
  have : (a + 1) * SC ≤ SC * SC := Nat.mul_le_mul_right _ (by omega)
  omega

theorem rkC_den (τ : St) (RB RC : List ℕ) (W SC NR : ℕ) (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hRB : ArrL yaRB RB τ) (hRC : ArrL yaRC RC τ) (hNR : τ.reg lpNR = NR) (hBl : RB.length = NR)
    (hCl : RC.length = NR) (hW : τ.reg zqW = W) (hWw : W < 2 ^ E.w) (hS : τ.reg ypSC = SC)
    (hB : ∀ v ∈ RB, (v + W) % 2 ^ E.w < SC) (hC : ∀ v ∈ RC, (v + W) % 2 ^ E.w < SC)
    (hKw : (SC * SC + 1) * (NR + 1) < 2 ^ E.w) (hAQ : E.A * (NR + 1) ≤ 2 ^ (E.w - 1))
    (hBw : ∀ v ∈ RB, v < 2 ^ E.w) (hCw : ∀ v ∈ RC, v < 2 ^ E.w) :
    ∃ τ' c, den E rkC τ = (.ok τ', c) ∧ c ≤ NR * 40 + 3 ∧
      ArrL yaRK (keyL NR (kvF E.w W SC RB RC) NR) τ' ∧
      (∀ y, y ≠ ypI → τ'.reg y = τ.reg y) ∧ (∀ a, a ≠ yaRK → τ'.arr a = τ.arr a) ∧ τ'.pos = τ.pos := by
  have hNw : NR < 2 ^ E.w := lt_of_A hA1 hw hAQ
  have hSC : SC * SC < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) hKw
  have hSw : SC < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_self SC) hSC
  obtain ⟨τ', c', hr, hc, hI⟩ := rep_inv (E := E) (s := rkBody) (c := ypI) (n := lpNR) (σ := τ)
    (by rw [hNR]; exact hNw) 37
    (fun j τ1 => (∀ i < j, τ1.arr yaRK i = kvF E.w W SC RB RC i * NR + i) ∧ (∀ y, y ≠ ypI → τ1.reg y = τ.reg y) ∧
      (∀ a, a ≠ yaRK → τ1.arr a = τ.arr a) ∧ τ1.pos = τ.pos)
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    (fun j hj τ1 hI => by
      rw [hNR] at hj
      obtain ⟨i1, i2, i3, i4⟩ := hI
      set τ2 := τ1.set ypI j
      have r2 : ∀ y, y ≠ ypI → τ2.reg y = τ.reg y := fun y hy => by simp [τ2, hy, i2 y hy]
      have hvI : ev E τ2 (.r ypI) = j := ev_r' (by simp [τ2]) (by omega)
      have hjB : j < RB.length := by omega
      have hjC : j < RC.length := by omega
      have hb := hBw _ (List.getElem_mem hjB)
      have hcv := hCw _ (List.getElem_mem hjC)
      have hvW : ev E τ2 (.r zqW) = W := ev_r' (by rw [r2 _ (by decide), hW]) hWw
      have hvB : ev E τ2 (.bin .add (.ld yaRB (.r ypI)) (.r zqW)) = (RB[j] + W) % 2 ^ E.w := by
        rw [show ev E τ2 (.bin .add (.ld yaRB (.r ypI)) (.r zqW)) =
          opv E.w .add (ev E τ2 (.ld yaRB (.r ypI))) (ev E τ2 (.r zqW)) from rfl, ev_ld hvI, hvW]
        simp only [τ2, St.set_arr]; rw [i3 _ (by decide), hRB j hjB]; rfl
      have hvC : ev E τ2 (.bin .add (.ld yaRC (.r ypI)) (.r zqW)) = (RC[j] + W) % 2 ^ E.w := by
        rw [show ev E τ2 (.bin .add (.ld yaRC (.r ypI)) (.r zqW)) =
          opv E.w .add (ev E τ2 (.ld yaRC (.r ypI))) (ev E τ2 (.r zqW)) from rfl, ev_ld hvI, hvW]
        simp only [τ2, St.set_arr]; rw [i3 _ (by decide), hRC j hjC]; rfl
      have kl := kvF_lt E.w W SC RB RC j hjB hjC hB hC
      have e1 : kvF E.w W SC RB RC j = (RB[j] + W) % 2 ^ E.w * SC + (RC[j] + W) % 2 ^ E.w := by
        unfold kvF; rw [gD_eq _ _ hjB, gD_eq _ _ hjC]
      have hb1 := hB _ (List.getElem_mem hjB)
      have hm1 : (RB[j] + W) % 2 ^ E.w * SC < 2 ^ E.w := by
        have : (RB[j] + W) % 2 ^ E.w * SC ≤ SC * SC := Nat.mul_le_mul_right _ hb1.le
        omega
      have hvM := ev_mul hvB (ev_r' (i := ypSC) (by rw [r2 _ (by decide), hS]) hSw) hm1
      have hvA := ev_add hvM hvC (by rw [← e1]; omega)
      rw [← e1] at hvA
      have hkey : kvF E.w W SC RB RC j * NR + j < 2 ^ E.w := by
        have : kvF E.w W SC RB RC j * NR + j ≤ (SC * SC + 1) * (NR + 1) := by nlinarith
        omega
      have hvM2 := ev_mul hvA (ev_r' (i := lpNR) (by rw [r2 _ (by decide), hNR]) hNw)
        (show kvF E.w W SC RB RC j * NR < 2 ^ E.w by omega)
      have hv4 : ev E τ2 rkE = kvF E.w W SC RB RC j * NR + j := ev_add hvM2 hvI hkey
      have hAj : E.A * (j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAQ
      have hs4 : sf E τ2 rkE = true := by
        simp [rkE, sf, hvI, hAj]
      have d := den_sto_eq (a := yaRK) (E := E) (σ := τ2) rfl hs4 hvI hv4 hAj
      refine ⟨_, _, d, by simp [rkE, ecost], ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp only [St.setA_arr]
        by_cases hij : i = j
        · subst hij; simp
        · simp only [τ2, St.set_arr]; rw [if_neg (by omega)]; exact i1 i (by omega)
      · intro y hy; simp only [St.setA_reg]; exact r2 y hy
      · intro a ha; funext k; simp only [St.setA_arr]; rw [if_neg (fun h => ha h.1)]; exact congrFun (i3 a ha) k
      · simp [τ2, i4])
  rw [hNR] at hr hc hI
  obtain ⟨i1, i2, i3, i4⟩ := hI
  refine ⟨τ'.set ypI NR, c', hr, by omega, ?_, ?_, ?_, by simp [i4]⟩
  · intro i hi
    simp only [keyL, List.length_map, List.length_range] at hi
    simp only [keyL, List.getElem_map, List.getElem_range, St.set_arr]; exact i1 i hi
  · intro y hy; simp [hy, i2 y hy]
  · intro a ha; simp [i3 a ha]

end

/-! ## The searches for one left mask -/

def bsq (e : Ex) : Cm := .seq (.asg bV e) (bsC yaRS)

def eA1 : Ex := .bin .mul (.bin .mul (.r ypBt) (.r ypSC)) (.r lpNR)
def eA2 : Ex := .bin .mul (.bin .add (.bin .mul (.r ypBt) (.r ypSC)) (.r ypG)) (.r lpNR)
def eA3 : Ex := .bin .mul (.bin .add (.bin .add (.bin .mul (.r ypBt) (.r ypSC)) (.r ypG)) (.k 1)) (.r lpNR)
def eA4 : Ex := .bin .mul (.bin .mul (.bin .add (.r ypBt) (.k 1)) (.r ypSC)) (.r lpNR)

def srch : Cm :=
  .seq (bsq eA1) (.seq (asR ypL1 bLo) (.seq (bsq eA2) (.seq (.asg ypN1 (.bin .sub (.r bLo) (.r ypL1)))
    (.seq (bsq eA3) (.seq (asR ypL2 bLo) (.seq (bsq eA4)
    (.ite (.r bLo) (.r ypL2) (.asg ypN2 (.k 0)) (.asg ypN2 (.bin .sub (.r bLo) (.r ypL2))))))))))

def zer : Cm := .seq (.asg ypL1 (.k 0)) (.seq (.asg ypN1 (.k 0)) (.seq (.asg ypL2 (.k 0)) (.asg ypN2 (.k 0))))

def pPre : Cm :=
  .seq (.asg lpX (.ld yaLX (.r ypT))) (.seq (.asg ypBt (.bin .add (.bin .sub (.r lpTB) (.ld yaLB (.r ypT))) (.r zqW)))
    (.seq (.asg ypG (.bin .add (.bin .sub (.r lpTC) (.ld yaLC (.r ypT))) (.r zqW)))
    (.seq (.ite (.r ypG) (.r ypSC) .skip (asR ypG ypSC)) (.ite (.r ypBt) (.r ypSC) srch zer))))

def flen (S : List ℕ) (A : ℕ) : ℕ := (S.filter (· < A)).length

theorem flen_mono (S : List ℕ) (A B : ℕ) (h : A ≤ B) : flen S A ≤ flen S B := by
  unfold flen
  have e : (S.filter (· < B)).filter (· < A) = S.filter (· < A) := by
    rw [List.filter_filter]; apply List.filter_congr; intro x _; simp; omega
  rw [← e]; exact List.length_filter_le _ _

theorem flen_le (S : List ℕ) (A : ℕ) : flen S A ≤ S.length := List.length_filter_le _ _

section
variable {E : Env}

theorem bsq_den (τ : St) (e : Ex) (v : ℕ) (S : List ℕ) (K : ℕ) (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hs : sf E τ e = true) (hv : ev E τ e = v) (hvw : v < 2 ^ E.w)
    (hAS : E.A * (2 * S.length + 2) ≤ 2 ^ (E.w - 1)) (hS : ArrL yaRS S τ) (hSs : S.Pairwise (· ≤ ·))
    (hN : τ.reg bN = S.length) (hK : τ.reg bS = K) (hKw : K < 2 ^ E.w) (hSK : S.length < 2 ^ K) :
    ∃ τ' c, den E (bsq e) τ = (.ok τ', c) ∧ c ≤ ecost e + 1 + (43 * K + 7) ∧ τ'.reg bLo = flen S v ∧
      (∀ y, y ≠ bV → y ≠ bLo → y ≠ bHi → y ≠ bMid → y ≠ bR → τ'.reg y = τ.reg y) ∧ τ'.arr = τ.arr ∧
      τ'.pos = τ.pos := by
  have d1 := den_asg_eq (E := E) (x := bV) hs hv hvw
  obtain ⟨τ', c, d2, hc, h1, h2, h3, h4⟩ := bs_den (E := E) yaRS S v K (τ.set bV v) hA1 hw hAS hS hSs
    (by simp [hN]) (by simp) hvw (by simp [hK]) hKw hSK
  refine ⟨τ', _, by rw [bsq, den_seq_ok d1, d2], by omega, h1, ?_, by rw [h3]; rfl, by rw [h4]; rfl⟩
  intro y g1 g2 g3 g4 g5; rw [h2 y g2 g3 g4 g5]; simp [g1]

def srW : List ℕ := [bV, bLo, bHi, bMid, bR, ypL1, ypN1, ypL2, ypN2]

theorem srch_den (τ : St) (S : List ℕ) (K β γ SC NR : ℕ) (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hAS : E.A * (2 * S.length + 2) ≤ 2 ^ (E.w - 1)) (hS : ArrL yaRS S τ) (hSs : S.Pairwise (· ≤ ·))
    (hN : τ.reg bN = S.length) (hK : τ.reg bS = K) (hKw : K < 2 ^ E.w) (hSK : S.length < 2 ^ K)
    (hB : τ.reg ypBt = β) (hG : τ.reg ypG = γ) (hSC : τ.reg ypSC = SC) (hNR : τ.reg lpNR = NR)
    (hβ : β < SC) (hγ : γ ≤ SC) (hKw2 : (SC * SC + 1) * (NR + 1) < 2 ^ E.w) :
    ∃ τ' c, den E srch τ = (.ok τ', c) ∧ c ≤ 4 * (43 * K + 7) + 80 ∧
      τ'.reg ypL1 = flen S (β * SC * NR) ∧ τ'.reg ypN1 = flen S ((β * SC + γ) * NR) - flen S (β * SC * NR) ∧
      τ'.reg ypL2 = flen S ((β * SC + γ + 1) * NR) ∧
      τ'.reg ypN2 = flen S ((β + 1) * SC * NR) - flen S ((β * SC + γ + 1) * NR) ∧
      (∀ y, y ∉ srW → τ'.reg y = τ.reg y) ∧ τ'.arr = τ.arr ∧ τ'.pos = τ.pos := by
  have hSl : S.length < 2 ^ E.w := lt_of_A hA1 hw (le_trans (Nat.mul_le_mul_left _ (by omega)) hAS)
  have hSCw : SC * SC < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) hKw2
  have hSw : SC < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_self SC) hSCw
  have hNw : NR < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) hKw2
  have b1 : β * SC + SC ≤ SC * SC := by
    have := Nat.mul_le_mul_right SC (show β + 1 ≤ SC by omega); rw [Nat.add_mul, one_mul] at this; exact this
  have big : (β * SC + γ + 1) * NR < 2 ^ E.w := by
    have : (β * SC + γ + 1) * NR ≤ (SC * SC + 1) * (NR + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsm : β * SC + γ + 1 < 2 ^ E.w := by
    have : SC * SC + 1 ≤ (SC * SC + 1) * (NR + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have v1 : (β * SC) * NR ≤ (β * SC + γ + 1) * NR := Nat.mul_le_mul_right _ (by omega)
  have v2 : (β * SC + γ) * NR ≤ (β * SC + γ + 1) * NR := Nat.mul_le_mul_right _ (by omega)
  have v4 : (β + 1) * SC * NR < 2 ^ E.w := by
    have : (β + 1) * SC * NR ≤ (SC * SC + 1) * (NR + 1) := by
      rw [Nat.add_mul, one_mul]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hbs : β * SC < 2 ^ E.w := by
    have : β * SC ≤ SC * SC := Nat.mul_le_mul_right _ hβ.le
    omega
  -- first search
  have e1 : ∀ σ : St, σ.reg ypBt = β → σ.reg ypSC = SC → σ.reg lpNR = NR → ev E σ eA1 = β * SC * NR :=
    fun σ h1 h2 h3 => ev_mul (ev_mul (ev_r' h1 (by omega)) (ev_r' h2 hSw) hbs) (ev_r' h3 hNw) (by omega)
  obtain ⟨τ1, c1, d1, hc1, l1, f1, a1, p1⟩ := bsq_den (E := E) τ eA1 _ S K hA1 hw rfl (e1 τ hB hSC hNR) (by omega)
    hAS hS hSs hN hK hKw hSK
  have g1 : ∀ y, y ∉ srW → τ1.reg y = τ.reg y := fun y hy => f1 y
    (fun h => hy (by simp [srW, h])) (fun h => hy (by simp [srW, h])) (fun h => hy (by simp [srW, h]))
    (fun h => hy (by simp [srW, h])) (fun h => hy (by simp [srW, h]))
  have d2 := al_movr (E := E) τ1 ypL1 bLo (by rw [l1]; exact lt_of_le_of_lt (flen_le _ _) hSl)
  set τ2 := τ1.set ypL1 (τ1.reg bLo)
  have g2 : ∀ y, y ∉ srW → τ2.reg y = τ.reg y := fun y hy => by
    have : y ≠ ypL1 := fun h => hy (by simp [srW, h])
    simp [τ2, this, g1 y hy]
  -- second search
  have e2 : ev E τ2 eA2 = (β * SC + γ) * NR :=
    ev_mul (ev_add (ev_mul (ev_r' (i := ypBt) (by rw [g2 _ (by decide), hB]) (by omega))
      (ev_r' (i := ypSC) (by rw [g2 _ (by decide), hSC]) hSw) hbs) (ev_r' (i := ypG) (by rw [g2 _ (by decide), hG])
      (by omega)) (by omega)) (ev_r' (i := lpNR) (by rw [g2 _ (by decide), hNR]) hNw) (by omega)
  obtain ⟨τ3, c3, d3, hc3, l3, f3, a3, p3⟩ := bsq_den (E := E) τ2 eA2 _ S K hA1 hw rfl e2 (by omega)
    hAS (by intro i hi; simp only [τ2, St.set_arr]; rw [a1]; exact hS i hi) hSs
    (by rw [g2 _ (by decide), hN]) (by rw [g2 _ (by decide), hK]) hKw hSK
  have g3 : ∀ y, y ∉ srW → τ3.reg y = τ.reg y := fun y hy => by
    rw [f3 y (fun h => hy (by simp [srW, h])) (fun h => hy (by simp [srW, h])) (fun h => hy (by simp [srW, h]))
      (fun h => hy (by simp [srW, h])) (fun h => hy (by simp [srW, h]))]; exact g2 y hy
  have t3L1 : τ3.reg ypL1 = flen S (β * SC * NR) := by
    rw [f3 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [τ2, l1]
  have m12 := flen_mono S (β * SC * NR) ((β * SC + γ) * NR) (Nat.mul_le_mul_right _ (by omega))
  have d4 := den_asg_eq (E := E) (x := ypN1) (e := .bin .sub (.r bLo) (.r ypL1)) (σ := τ3) rfl
    (ev_sub (ev_r' l3 (lt_of_le_of_lt (flen_le _ _) hSl)) (ev_r' t3L1 (lt_of_le_of_lt (flen_le _ _) hSl)) m12
      (lt_of_le_of_lt (flen_le _ _) hSl)) (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (flen_le _ _) hSl))
  set τ4 := τ3.set ypN1 (flen S ((β * SC + γ) * NR) - flen S (β * SC * NR))
  have g4 : ∀ y, y ∉ srW → τ4.reg y = τ.reg y := fun y hy => by
    have : y ≠ ypN1 := fun h => hy (by simp [srW, h])
    simp [τ4, this, g3 y hy]
  -- third search
  have e3 : ev E τ4 eA3 = (β * SC + γ + 1) * NR :=
    ev_mul (ev_add (ev_add (ev_mul (ev_r' (i := ypBt) (by rw [g4 _ (by decide), hB]) (by omega))
      (ev_r' (i := ypSC) (by rw [g4 _ (by decide), hSC]) hSw) hbs) (ev_r' (i := ypG) (by rw [g4 _ (by decide), hG])
      (by omega)) (by omega)) (ev_k (by omega)) hsm) (ev_r' (i := lpNR) (by rw [g4 _ (by decide), hNR]) hNw)
      big
  obtain ⟨τ5, c5, d5, hc5, l5, f5, a5, p5⟩ := bsq_den (E := E) τ4 eA3 _ S K hA1 hw rfl e3 big
    hAS (by intro i hi; simp only [τ4, St.set_arr]; rw [a3]; simp only [τ2, St.set_arr]; rw [a1]; exact hS i hi) hSs
    (by rw [g4 _ (by decide), hN]) (by rw [g4 _ (by decide), hK]) hKw hSK
  have g5 : ∀ y, y ∉ srW → τ5.reg y = τ.reg y := fun y hy => by
    rw [f5 y (fun h => hy (by simp [srW, h])) (fun h => hy (by simp [srW, h])) (fun h => hy (by simp [srW, h]))
      (fun h => hy (by simp [srW, h])) (fun h => hy (by simp [srW, h]))]; exact g4 y hy
  have d6 := al_movr (E := E) τ5 ypL2 bLo (by rw [l5]; exact lt_of_le_of_lt (flen_le _ _) hSl)
  set τ6 := τ5.set ypL2 (τ5.reg bLo)
  have g6 : ∀ y, y ∉ srW → τ6.reg y = τ.reg y := fun y hy => by
    have : y ≠ ypL2 := fun h => hy (by simp [srW, h])
    simp [τ6, this, g5 y hy]
  -- fourth search
  have e4 : ev E τ6 eA4 = (β + 1) * SC * NR :=
    ev_mul (ev_mul (ev_add (ev_r' (i := ypBt) (by rw [g6 _ (by decide), hB]) (by omega)) (ev_k (by omega))
      (by omega)) (ev_r' (i := ypSC) (by rw [g6 _ (by decide), hSC]) hSw) (by
        have : (β + 1) * SC ≤ SC * SC := Nat.mul_le_mul_right _ (by omega)
        omega)) (ev_r' (i := lpNR) (by rw [g6 _ (by decide), hNR]) hNw) v4
  have a6 : τ6.arr = τ.arr := by
    simp only [τ6, St.set_arr]; rw [a5]; simp only [τ4, St.set_arr]; rw [a3]; simp only [τ2, St.set_arr]; rw [a1]
  obtain ⟨τ7, c7, d7, hc7, l7, f7, a7, p7⟩ := bsq_den (E := E) τ6 eA4 _ S K hA1 hw rfl e4 v4
    hAS (by intro i hi; rw [a6]; exact hS i hi) hSs
    (by rw [g6 _ (by decide), hN]) (by rw [g6 _ (by decide), hK]) hKw hSK
  have t7L2 : τ7.reg ypL2 = flen S ((β * SC + γ + 1) * NR) := by
    rw [f7 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [τ6, l5]
  have hl7 : flen S ((β + 1) * SC * NR) < 2 ^ E.w := lt_of_le_of_lt (flen_le _ _) hSl
  have hl2 : flen S ((β * SC + γ + 1) * NR) < 2 ^ E.w := lt_of_le_of_lt (flen_le _ _) hSl
  have hev7 : ev E τ7 (.r bLo) = flen S ((β + 1) * SC * NR) := ev_r' l7 hl7
  have hev2 : ev E τ7 (.r ypL2) = flen S ((β * SC + γ + 1) * NR) := ev_r' t7L2 hl2
  have hfin : ∃ c8, den E (.ite (.r bLo) (.r ypL2) (.asg ypN2 (.k 0)) (.asg ypN2 (.bin .sub (.r bLo) (.r ypL2)))) τ7 =
      (.ok (τ7.set ypN2 (flen S ((β + 1) * SC * NR) - flen S ((β * SC + γ + 1) * NR))), c8) ∧ c8 ≤ 8 := by
    by_cases hlt : flen S ((β + 1) * SC * NR) < flen S ((β * SC + γ + 1) * NR)
    · refine ⟨_, by rw [al_ite_t rfl rfl (by rw [hev7, hev2]; exact hlt), den_asg_eq rfl (ev_k (by omega)) (by omega),
        show flen S ((β + 1) * SC * NR) - flen S ((β * SC + γ + 1) * NR) = 0 by omega], by simp [ecost]⟩
    · refine ⟨_, by rw [al_ite_f rfl rfl (by rw [hev7, hev2]; exact hlt), den_asg_eq rfl (ev_sub hev7 hev2 (by omega) hl7)
        (by omega)], by simp [ecost]⟩
  obtain ⟨c8, d8, hc8⟩ := hfin
  refine ⟨_, _, by rw [srch, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4, den_seq_ok d5,
    den_seq_ok d6, den_seq_ok d7, d8], ?_, ?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
  · simp only [eA1, eA2, eA3, eA4, ecost, cc_one] at hc1 hc3 hc5 hc7 ⊢; omega
  · rw [St.set_reg, if_neg (by decide), f7 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [τ6, St.set_reg]; rw [if_neg (by decide), f5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [τ4, St.set_reg]; rw [if_neg (by decide), t3L1]
  · rw [St.set_reg, if_neg (by decide), f7 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [τ6, St.set_reg]; rw [if_neg (by decide), f5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [τ4]
  · rw [St.set_reg, if_neg (by decide), t7L2]
  · intro y hy
    have : y ≠ ypN2 := fun h => hy (by simp [srW, h])
    rw [St.set_reg, if_neg this, f7 y (fun h => hy (by simp [srW, h])) (fun h => hy (by simp [srW, h]))
      (fun h => hy (by simp [srW, h])) (fun h => hy (by simp [srW, h])) (fun h => hy (by simp [srW, h]))]
    exact g6 y hy
  · simp only [St.set_arr]; rw [a7, a6]
  · simp only [St.set_pos]; rw [p7]; simp [τ6, τ4, τ2, p5, p3, p1]

end

end SS.Fast.Impl.HL
