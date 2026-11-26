import Submission.Fast.Impl.Merge

/-!
# Two-pointer search for a pair summing to `t`

`P` and `Q` increasing lists in arrays `aP`, `aQ`; `xI` walks `P` up, `xJ` walks `Q` down (it holds one past
the current index). On exit, `xF = 1` exactly when some `x ∈ P`, `y ∈ Q` have `x + y = t`.
-/

namespace SS.Fast.Impl

scoped notation "xI" => (120 : ℕ)
scoped notation "xJ" => (121 : ℕ)
scoped notation "xJm" => (122 : ℕ)
scoped notation "xX" => (123 : ℕ)
scoped notation "xY" => (124 : ℕ)
scoped notation "xS" => (125 : ℕ)
scoped notation "xT" => (126 : ℕ)
scoped notation "xGo" => (127 : ℕ)
scoped notation "xF" => (128 : ℕ)
scoped notation "xL0" => (129 : ℕ)

def matchBody (aP aQ : ℕ) : Stmt :=
  .seq (.ld xX aP xI) (.seq (.op .sub xJm xJ 1) (.seq (.ld xY aQ xJm) (.seq (.op .add xS xX xY)
    (.ite xS xT (.seq (inc xI) (.ite xI xL0 .skip (clr xGo)))
      (.ite xT xS (.seq (mov xJ xJm) (.ite 0 xJ .skip (clr xGo)))
        (.seq (.op .add xF 1 0) (clr xGo)))))))

def matchR : List ℕ := [xI, xJ, xJm, xX, xY, xS, xGo, xF]

def Pair (P Q : List ℕ) (t : ℕ) : Prop := ∃ x ∈ P, ∃ y ∈ Q, x + y = t

instance (P Q : List ℕ) (t : ℕ) : Decidable (Pair P Q t) := by unfold Pair; infer_instance

theorem sorted_le (L : List ℕ) (h : L.Pairwise (· < ·)) {p q : ℕ} (hp : p < L.length) (hq : q < L.length)
    (hpq : p ≤ q) : L[p] ≤ L[q] := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (List.pairwise_iff_getElem.mp h p q hp hq hlt)

/-- Every pair summing to `t` lies at `p ≥ i` in `P` and `q < j` in `Q`. -/
def Win (P Q : List ℕ) (t i j : ℕ) : Prop :=
  ∀ p q (hp : p < P.length) (hq : q < Q.length), P[p] + Q[q] = t → i ≤ p ∧ q < j

theorem no_pair (P Q : List ℕ) (t i j : ℕ) (h : Win P Q t i j) (hij : P.length ≤ i ∨ j = 0) :
    ¬ Pair P Q t := by
  rintro ⟨x, hx, y, hy, hxy⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hy
  have := h p q hp hq hxy
  omega

theorem win_init (P Q : List ℕ) (t : ℕ) : Win P Q t 0 Q.length := fun _ _ _ hq _ => ⟨Nat.zero_le _, hq⟩

structure MtInv (aP aQ : ℕ) (P Q : List ℕ) (t : ℕ) (σ : St) : Prop where
  r0 : σ.reg 0 = 0
  r1 : σ.reg 1 = 1
  arrP : ∀ p (h : p < P.length), σ.arr aP p = P[p]
  arrQ : ∀ q (h : q < Q.length), σ.arr aQ q = Q[q]
  rL : σ.reg xL0 = P.length
  rT : σ.reg xT = t
  st : (σ.reg xGo = 1 ∧ σ.reg xF = 0 ∧ σ.reg xI < P.length ∧ 0 < σ.reg xJ ∧ σ.reg xJ ≤ Q.length ∧
        Win P Q t (σ.reg xI) (σ.reg xJ)) ∨
       (σ.reg xGo = 0 ∧ σ.reg xF = if Pair P Q t then 1 else 0)

section
variable (E : Env)

theorem match_step (aP aQ : ℕ) (P Q : List ℕ) (t : ℕ) (hP : P.Pairwise (· < ·)) (hQ : Q.Pairwise (· < ·))
    (hv : ∀ x ∈ P, ∀ y ∈ Q, x + y < 2 ^ E.w) (hPw : P.length + 1 < 2 ^ E.w) (hQw : Q.length + 1 < 2 ^ E.w)
    (hAP : E.A * (P.length + 1) ≤ 2 ^ (E.w - 1)) (hAQ : E.A * (Q.length + 1) ≤ 2 ^ (E.w - 1))
    (σ : St) (h : MtInv aP aQ P Q t σ) (hgo : σ.reg xGo = 1) :
    ∃ σ', Ok E (matchBody aP aQ) σ σ' 16 ∧ σ'.pos = σ.pos ∧ MtInv aP aQ P Q t σ' ∧
      (σ'.reg xGo = 1 → P.length - σ'.reg xI + σ'.reg xJ < P.length - σ.reg xI + σ.reg xJ) ∧
      Frame matchR σ σ' := by
  rcases h.st with ⟨-, hF, hiP, hj0, hjQ, hW⟩ | ⟨h0, -⟩
  swap; · omega
  set i := σ.reg xI with hi
  set j := σ.reg xJ with hj
  clear_value i j
  have hj1 : j - 1 < Q.length := by omega
  set X := P[i] with hX
  set Y := Q[j - 1] with hY
  have hXY : X + Y < 2 ^ E.w := hv _ (List.getElem_mem _) _ (List.getElem_mem _)
  set σ1 := σ.set xX X with hσ1
  set σ2 := σ1.set xJm (j - 1) with hσ2
  set σ3 := σ2.set xY Y with hσ3
  set σ4 := σ3.set xS (X + Y) with hσ4
  have g4 : ∀ y, y ≠ xX → y ≠ xJm → y ≠ xY → y ≠ xS → σ4.reg y = σ.reg y := fun y a b c d => by
    simp [hσ4, hσ3, hσ2, hσ1, a, b, c, d]
  have a4 : σ4.arr = σ.arr := by simp [hσ4, hσ3, hσ2, hσ1]
  have l1 : Ok E (.ld xX aP xI) σ σ1 3 :=
    Ok.congr (Ok.ld xX aP xI σ (le_trans (Nat.mul_le_mul_left _ (by omega)) hAP))
      (by rw [hσ1, ← hi, h.arrP i hiP])
  have l2 : Ok E (.op .sub xJm xJ 1) σ1 σ2 1 :=
    Ok.op' E (by simp [hσ2, hσ1, h.r1, ← hj, opv_sub (show 1 ≤ j by omega) (show j < 2 ^ E.w by omega)])
  have l3 : Ok E (.ld xY aQ xJm) σ2 σ3 3 :=
    Ok.congr (Ok.ld xY aQ xJm σ2 (le_trans (Nat.mul_le_mul_left _ (by simp [hσ2]; omega)) hAQ))
      (by simp [hσ3, hσ2, hσ1, h.arrQ (j - 1) hj1, hY])
  have l4 : Ok E (.op .add xS xX xY) σ3 σ4 1 :=
    Ok.op' E (by simp [hσ4, hσ3, hσ2, hσ1, opv_add hXY])
  have r4S : σ4.reg xS = X + Y := by simp [hσ4]
  have r4T : σ4.reg xT = t := by rw [g4 xT (by decide) (by decide) (by decide) (by decide), h.rT]
  have r4L : σ4.reg xL0 = P.length := by rw [g4 xL0 (by decide) (by decide) (by decide) (by decide), h.rL]
  have r4I : σ4.reg xI = i := by rw [g4 xI (by decide) (by decide) (by decide) (by decide)]; exact hi.symm
  have r4Jm : σ4.reg xJm = j - 1 := by simp [hσ4, hσ3, hσ2]
  have r40 : σ4.reg 0 = 0 := by rw [g4 0 (by decide) (by decide) (by decide) (by decide), h.r0]
  have r41 : σ4.reg 1 = 1 := by rw [g4 1 (by decide) (by decide) (by decide) (by decide), h.r1]
  have pre : ∀ σ' C, Ok E (.ite xS xT (.seq (inc xI) (.ite xI xL0 .skip (clr xGo)))
      (.ite xT xS (.seq (mov xJ xJm) (.ite 0 xJ .skip (clr xGo)))
        (.seq (.op .add xF 1 0) (clr xGo)))) σ4 σ' C → Ok E (matchBody aP aQ) σ σ' (C + 8) :=
    fun σ' C hc => by unfold matchBody; exact Ok.mono (Ok.seq l1 (Ok.seq l2 (Ok.seq l3 (Ok.seq l4 hc)))) (by omega)
  have hframe : ∀ σ', (∀ y, y ∉ matchR → σ'.reg y = σ4.reg y) → σ'.arr = σ4.arr → Frame matchR σ σ' :=
    fun σ' hr ha => ⟨by rw [ha, a4], fun y hy => by
      simp only [matchR, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [hr y (by simp [matchR, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.1,
        hy.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.2]), g4 y hy.2.2.2.1 hy.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1]⟩
  have nm : ∀ y, y ∉ matchR → y ≠ xI ∧ y ≠ xJ ∧ y ≠ xGo ∧ y ≠ xF := by
    intro y hy; refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [matchR] at hy
  have mk : ∀ σ', (σ'.reg 0 = 0) → σ'.reg 1 = 1 → σ'.arr = σ4.arr → σ'.reg xL0 = P.length → σ'.reg xT = t →
      ((σ'.reg xGo = 1 ∧ σ'.reg xF = 0 ∧ σ'.reg xI < P.length ∧ 0 < σ'.reg xJ ∧ σ'.reg xJ ≤ Q.length ∧
        Win P Q t (σ'.reg xI) (σ'.reg xJ)) ∨ (σ'.reg xGo = 0 ∧ σ'.reg xF = if Pair P Q t then 1 else 0)) →
      MtInv aP aQ P Q t σ' := fun σ' a b c d e f =>
    ⟨a, b, fun p hp => by rw [c, a4]; exact h.arrP p hp, fun q hq => by rw [c, a4]; exact h.arrQ q hq, d, e, f⟩
  by_cases hlt : X + Y < t
  · -- advance `i`
    have hW' : Win P Q t (i + 1) j := by
      intro p q hp hq hpq
      obtain ⟨h1, h2⟩ := hW p q hp hq hpq
      refine ⟨?_, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | h3
      · exfalso
        have := sorted_le Q hQ hq hj1 (by omega)
        simp only [← hX, ← hY] at hpq this; omega
      · exact h3
    set σ5 := σ4.set xI (i + 1) with hσ5
    have l5 : Ok E (inc xI) σ4 σ5 1 := Ok.op' E (by simp [hσ5, r4I, r41, opv_add (show i + 1 < 2 ^ E.w by omega)])
    have r5J : σ5.reg xJ = j := by
      simp [hσ5]; rw [g4 xJ (by decide) (by decide) (by decide) (by decide)]; exact hj.symm
    by_cases hend : i + 1 < P.length
    · refine ⟨σ5, Ok.mono (pre _ _ (Ok.iteT (by rw [r4S, r4T]; exact hlt) (Ok.seq l5
        (Ok.iteT (by simp [hσ5, r4L]; omega) (Ok.skip (E := E) _))))) (by omega),
        by simp [hσ5, hσ4, hσ3, hσ2, hσ1], ?_, fun _ => by rw [show σ5.reg xI = i + 1 by simp [hσ5], r5J]; omega, hframe _ (fun y hy => by simp [hσ5, (nm y hy).1, (nm y hy).2.1])
          (by simp [hσ5])⟩
      refine mk _ (by simp [hσ5, r40]) (by simp [hσ5, r41]) (by simp [hσ5]) (by simp [hσ5, r4L])
        (by simp [hσ5, r4T]) (Or.inl ⟨?_, ?_, by simp [hσ5]; omega, ?_, ?_, ?_⟩)
      · simp [hσ5]; rw [g4 xGo (by decide) (by decide) (by decide) (by decide)]; exact hgo
      · simp [hσ5]; rw [g4 xF (by decide) (by decide) (by decide) (by decide)]; exact hF
      · simp [hσ5]; rw [g4 xJ (by decide) (by decide) (by decide) (by decide), ← hj]; exact hj0
      · simp [hσ5]; rw [g4 xJ (by decide) (by decide) (by decide) (by decide), ← hj]; exact hjQ
      · simp [hσ5]; rw [g4 xJ (by decide) (by decide) (by decide) (by decide), ← hj]; exact hW'
    · set σ6 := σ5.set xGo 0 with hσ6
      refine ⟨σ6, Ok.mono (pre _ _ (Ok.iteT (by rw [r4S, r4T]; exact hlt) (Ok.seq l5
        (Ok.iteF (by simp [hσ5, r4L]; omega)
          (Ok.op' E (by simp [hσ6, hσ5, r40, opv_add (show 0 + 0 < 2 ^ E.w by omega)])))))) (by omega),
        by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1], ?_, fun hg => by simp [hσ6] at hg,
        hframe _ (fun y hy => by simp [hσ6, hσ5, (nm y hy).1, (nm y hy).2.1, (nm y hy).2.2.1, (nm y hy).2.2.2]) (by simp [hσ6, hσ5])⟩
      refine mk _ (by simp [hσ6, hσ5, r40]) (by simp [hσ6, hσ5, r41]) (by simp [hσ6, hσ5])
        (by simp [hσ6, hσ5, r4L]) (by simp [hσ6, hσ5, r4T]) (Or.inr ⟨by simp [hσ6], ?_⟩)
      rw [if_neg (no_pair P Q t _ _ hW' (Or.inl (by omega)))]
      simp [hσ6, hσ5]; rw [g4 xF (by decide) (by decide) (by decide) (by decide)]; exact hF
  by_cases hgt : t < X + Y
  · -- move `j` down
    have hW' : Win P Q t i (j - 1) := by
      intro p q hp hq hpq
      obtain ⟨h1, h2⟩ := hW p q hp hq hpq
      refine ⟨h1, ?_⟩
      by_contra hc
      have hqe : q = j - 1 := by omega
      subst hqe
      have := sorted_le P hP hiP hp h1
      simp only [← hX, ← hY] at hpq this; omega
    set σ5 := σ4.set xJ (j - 1) with hσ5
    have l5 : Ok E (mov xJ xJm) σ4 σ5 1 :=
      Ok.op' E (by simp [hσ5, r4Jm, r40, opv_add (show j - 1 + 0 < 2 ^ E.w by omega)])
    have r4G : σ4.reg xGo = 1 := by rw [g4 xGo (by decide) (by decide) (by decide) (by decide)]; exact hgo
    have r4F : σ4.reg xF = 0 := by rw [g4 xF (by decide) (by decide) (by decide) (by decide)]; exact hF
    by_cases hend : 0 < j - 1
    · refine ⟨σ5, Ok.mono (pre _ _ (Ok.iteF (by rw [r4S, r4T]; exact hlt) (Ok.iteT (by rw [r4S, r4T]; exact hgt)
        (Ok.seq l5 (Ok.iteT (by simp [hσ5, r40]; omega) (Ok.skip (E := E) _)))))) (by omega),
        by simp [hσ5, hσ4, hσ3, hσ2, hσ1], ?_, fun _ => by simp [hσ5, r4I]; omega,
        hframe _ (fun y hy => by simp [hσ5, (nm y hy).1, (nm y hy).2.1]) (by simp [hσ5])⟩
      refine mk _ (by simp [hσ5, r40]) (by simp [hσ5, r41]) (by simp [hσ5]) (by simp [hσ5, r4L])
        (by simp [hσ5, r4T]) (Or.inl ⟨by simp [hσ5, r4G], by simp [hσ5, r4F], by simp [hσ5, r4I]; exact hiP,
          by simp [hσ5]; omega, by simp [hσ5]; omega, by simp [hσ5, r4I]; exact hW'⟩)
    · set σ6 := σ5.set xGo 0 with hσ6
      refine ⟨σ6, Ok.mono (pre _ _ (Ok.iteF (by rw [r4S, r4T]; exact hlt) (Ok.iteT (by rw [r4S, r4T]; exact hgt)
        (Ok.seq l5 (Ok.iteF (by simp [hσ5, r40]; omega)
          (Ok.op' E (by simp [hσ6, hσ5, r40, opv_add (show 0 + 0 < 2 ^ E.w by omega)]))))))) (by omega),
        by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1], ?_, fun hg => by simp [hσ6] at hg,
        hframe _ (fun y hy => by simp [hσ6, hσ5, (nm y hy).1, (nm y hy).2.1, (nm y hy).2.2.1, (nm y hy).2.2.2]) (by simp [hσ6, hσ5])⟩
      refine mk _ (by simp [hσ6, hσ5, r40]) (by simp [hσ6, hσ5, r41]) (by simp [hσ6, hσ5])
        (by simp [hσ6, hσ5, r4L]) (by simp [hσ6, hσ5, r4T]) (Or.inr ⟨by simp [hσ6], ?_⟩)
      rw [if_neg (no_pair P Q t _ _ hW' (Or.inr (by omega)))]
      simp [hσ6, hσ5, r4F]
  · -- found
    have heq : X + Y = t := by omega
    have hpair : Pair P Q t := ⟨X, List.getElem_mem _, Y, List.getElem_mem _, heq⟩
    set σ5 := σ4.set xF 1 with hσ5
    set σ6 := σ5.set xGo 0 with hσ6
    refine ⟨σ6, Ok.mono (pre _ _ (Ok.iteF (by rw [r4S, r4T]; exact hlt) (Ok.iteF (by rw [r4S, r4T]; exact hgt)
        (Ok.seq (Ok.op' E (σ' := σ5) (by simp [hσ5, r40, r41, opv_add (show 1 + 0 < 2 ^ E.w by omega)]))
          (Ok.op' E (σ' := σ6) (by simp [hσ6, hσ5, r40, opv_add (show 0 + 0 < 2 ^ E.w by omega)])))))) (by omega),
        by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1], ?_, fun hg => by simp [hσ6] at hg,
        hframe _ (fun y hy => by simp [hσ6, hσ5, (nm y hy).1, (nm y hy).2.1, (nm y hy).2.2.1, (nm y hy).2.2.2]) (by simp [hσ6, hσ5])⟩
    refine mk _ (by simp [hσ6, hσ5, r40]) (by simp [hσ6, hσ5, r41]) (by simp [hσ6, hσ5])
      (by simp [hσ6, hσ5, r4L]) (by simp [hσ6, hσ5, r4T]) (Or.inr ⟨by simp [hσ6], ?_⟩)
    rw [if_pos hpair]; simp [hσ6, hσ5]

theorem match_loop (aP aQ : ℕ) (P Q : List ℕ) (t : ℕ) (hP : P.Pairwise (· < ·)) (hQ : Q.Pairwise (· < ·))
    (hv : ∀ x ∈ P, ∀ y ∈ Q, x + y < 2 ^ E.w) (hPw : P.length + 1 < 2 ^ E.w) (hQw : Q.length + 1 < 2 ^ E.w)
    (hAP : E.A * (P.length + 1) ≤ 2 ^ (E.w - 1)) (hAQ : E.A * (Q.length + 1) ≤ 2 ^ (E.w - 1)) :
    ∀ (r : ℕ) (σ : St), MtInv aP aQ P Q t σ → (σ.reg xGo = 1 → P.length - σ.reg xI + σ.reg xJ ≤ r) →
      ∃ σ', Ok E (.loop 0 xGo (matchBody aP aQ)) σ σ' (18 * r + 2) ∧ σ'.pos = σ.pos ∧
        σ'.reg xF = (if Pair P Q t then 1 else 0) ∧ Frame matchR σ σ'
  | r, σ, h, hr => by
    rcases h.st with ⟨hg, -⟩ | ⟨hg, hF⟩
    · obtain ⟨σ1, hb, hp, h1, hd, hf⟩ := match_step E aP aQ P Q t hP hQ hv hPw hQw hAP hAQ σ h hg
      have hr0 := hr hg
      have hpos : 0 < r := by
        rcases h1.st with ⟨hg1, -⟩ | ⟨hg1, -⟩
        · have := hd hg1; omega
        · rcases h.st with ⟨-, -, hi, hj, -⟩ | ⟨h0, -⟩
          · omega
          · omega
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨σ', h', hp', hF', hf'⟩ := match_loop aP aQ P Q t hP hQ hv hPw hQw hAP hAQ r' σ1 h1
        (fun hg1 => by have := hd hg1; omega)
      exact ⟨σ', Ok.mono (Ok.loop_step (by rw [h.r0, hg]; omega) hb h') (by omega), by rw [hp', hp], hF',
        Frame.trans hf hf'⟩
    · exact ⟨σ, Ok.mono (Ok.loop_exit (by rw [h.r0, hg]; omega)) (by omega), rfl, hF, Frame.refl _ _⟩
  termination_by r => r

scoped notation "xL1" => (130 : ℕ)

def matchCode (aP aQ : ℕ) : Stmt :=
  .seq (clr xI) (.seq (mov xJ xL1) (.seq (clr xF) (.seq (mov xGo 1) (.loop 0 xGo (matchBody aP aQ)))))

theorem match_code (aP aQ : ℕ) (P Q : List ℕ) (t : ℕ) (hP : P.Pairwise (· < ·)) (hQ : Q.Pairwise (· < ·))
    (hP0 : 0 < P.length) (hQ0 : 0 < Q.length)
    (hv : ∀ x ∈ P, ∀ y ∈ Q, x + y < 2 ^ E.w) (hPw : P.length + 1 < 2 ^ E.w) (hQw : Q.length + 1 < 2 ^ E.w)
    (hAP : E.A * (P.length + 1) ≤ 2 ^ (E.w - 1)) (hAQ : E.A * (Q.length + 1) ≤ 2 ^ (E.w - 1))
    (σ : St) (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1)
    (harrP : ∀ p (h : p < P.length), σ.arr aP p = P[p]) (harrQ : ∀ q (h : q < Q.length), σ.arr aQ q = Q[q])
    (hL0 : σ.reg xL0 = P.length) (hL1 : σ.reg xL1 = Q.length) (hT : σ.reg xT = t) :
    ∃ σ', Ok E (matchCode aP aQ) σ σ' (18 * (P.length + Q.length) + 6) ∧ σ'.pos = σ.pos ∧
        σ'.reg xF = (if Pair P Q t then 1 else 0) ∧ Frame matchR σ σ' := by
  set σ4 := (((σ.set xI 0).set xJ Q.length).set xF 0).set xGo 1 with hσ4
  have g4 : ∀ y, y ∉ matchR → σ4.reg y = σ.reg y := by
    intro y hy
    have a : y ≠ xI := by rintro rfl; simp [matchR] at hy
    have b : y ≠ xJ := by rintro rfl; simp [matchR] at hy
    have c : y ≠ xF := by rintro rfl; simp [matchR] at hy
    have d : y ≠ xGo := by rintro rfl; simp [matchR] at hy
    simp [hσ4, a, b, c, d]
  have hinv : MtInv aP aQ P Q t σ4 := ⟨by rw [g4 0 (by decide), h0], by rw [g4 1 (by decide), h1],
    fun p hp => by simp [hσ4]; exact harrP p hp, fun q hq => by simp [hσ4]; exact harrQ q hq,
    by rw [g4 xL0 (by decide), hL0], by rw [g4 xT (by decide), hT],
    Or.inl ⟨by simp [hσ4], by simp [hσ4], by simp [hσ4]; exact hP0, by simp [hσ4]; exact hQ0, by simp [hσ4],
      by simp [hσ4]; exact win_init P Q t⟩⟩
  obtain ⟨σ', hl, hp, hF, hf⟩ := match_loop E aP aQ P Q t hP hQ hv hPw hQw hAP hAQ (P.length + Q.length) σ4 hinv
    (fun _ => by simp [hσ4])
  refine ⟨σ', ?_, by rw [hp]; simp [hσ4], hF, ⟨by rw [hf.1]; simp [hσ4], fun y hy => by rw [hf.2 y hy, g4 y hy]⟩⟩
  unfold matchCode
  refine Ok.mono (Ok.seq (Ok.op' E rfl) (Ok.seq (Ok.op' E rfl) (Ok.seq (Ok.op' E rfl) (Ok.seq (Ok.op' E ?_) hl))))
    (by omega)
  simp [hσ4, h0, h1, hL1, opv_add (show 0 + 0 < 2 ^ E.w by omega), opv_add (show 1 + 0 < 2 ^ E.w by omega),
    opv_add (show Q.length + 0 < 2 ^ E.w by omega)]

end

end SS.Fast.Impl
