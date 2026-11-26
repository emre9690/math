import Submission.Fast.HL.PatOf
import Submission.Fast.HL.OutBridge

/-!
# The output value of one match key

`valC`: from the match key `x` (register `vaX`) and the sample multiplicity `c` (register `vaC`), set
`vaZ1, vaZ2` to the two's-complement codes of `(OM.vX e F L b φ ω ρ pt c x).1, .2`: the key `keyOf x`, the test
`keyOf x < P`, the pattern test (`patOfC`), the multiplicity `mu` (`muC`), the coefficient `jcA` (`jcC`), the
products by `c` and the floor divisions by `mu` (`sdivC`).
-/

open Finset SS.Fast.Checksum SS.Fast.Det SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Impl.HL

scoped notation "vaC" => (1120 : ℕ)
scoped notation "vaX" => (1121 : ℕ)
scoped notation "vaN" => (1122 : ℕ)
scoped notation "vaRo" => (1123 : ℕ)
scoped notation "vaRB" => (1124 : ℕ)
scoped notation "vaH" => (1125 : ℕ)
scoped notation "vaL" => (1126 : ℕ)
scoped notation "vaK" => (1127 : ℕ)
scoped notation "vaZ1" => (1128 : ℕ)
scoped notation "vaZ2" => (1129 : ℕ)
scoped notation "vaM1" => (1130 : ℕ)
scoped notation "vaM2" => (1131 : ℕ)

/-- The matched case: multiplicity, coefficient, scaling and division. -/
def valWork (aPhi aB aOm aF aG aPA aPE aRZ aCP aCB aRe aIm : ℕ) : Cm :=
  .seq (.asg rH (.r vaH)) (.seq (.asg rLl (.r vaL)) (.seq (muC aPhi aB aOm aF aG aPA aPE aRZ)
  (.seq (.asg jN (.r vaN)) (.seq (.asg jK (.r vaK)) (.seq (.asg jR (.r vaRo)) (.seq (jcC aCP aCB aRe aIm)
  (.seq (.asg vaM1 (.bin .mul (.r jp1) (.r vaC))) (.seq (.asg vaM2 (.bin .mul (.r jp2) (.r vaC)))
  (.seq (sdivC vaZ1 vaM1 rMu fH) (sdivC vaZ2 vaM2 rMu fH))))))))))

/-- `vaZ1, vaZ2 := zenc (OM.vX … c x)`. -/
def valC (aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm : ℕ) : Cm :=
  .seq (.asg vaH (.bin .div (.r vaX) (.r vaRB)))
  (.seq (.asg vaL (.bin .rem (.r vaX) (.r rBz)))
  (.seq (.asg vaK (.bin .add (.bin .mul (.r vaH) (.r rBz)) (.r vaL)))
  (.seq (.asg vaZ1 (.k 0))
  (.seq (.asg vaZ2 (.k 0))
    (.ite (.r vaK) (.r 514)
      (.seq (.asg rKk (.r vaK)) (.seq (patOfC aPhi aB aD aA aE aPD aPA aPE)
        (.ite (.r rOk) (.k 1) .skip (valWork aPhi aB aOm aF aG aPA aPE aRZ aCP aCB aRe aIm))))
      .skip)))))

section
variable {P : ℕ} [NeZero P]

/-- The data `valC` reads. -/
structure ValH (E : Env) {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b φ : Co q d s → ZMod P)
    (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)
    (aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm : ℕ) (σ : St) : Prop where
  pass : PassH E s pt P aOm ω σ
  fix : FixH E σ F L
  tab : TabP E aRe aIm F L σ
  rBz' : σ.reg rBz = Bz s pt
  rRB : σ.reg vaRB = Rmax d ^ q * Bz s pt
  hRBw : Rmax d ^ q * Bz s pt < 2 ^ E.w
  rN : σ.reg vaN = n
  rRo : σ.reg vaRo = ρ.val
  phi : ∀ (j : Fin q) (i : Fin d), σ.arr aPhi (j.val * d + i.val) = (φ (.inl (j, i))).val
  ba : ∀ (j : Fin q) (i : Fin d), σ.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val
  tF : ArrL aF kFn σ
  tG : ArrL aG kGn σ
  tD : ArrL aD Dtnn σ
  tA : ArrL aA Atnn σ
  tE : ArrL aE Etnn σ
  pD : ∀ j : Fin q, σ.arr aPD j.val = (pt j).1.val
  pA : ∀ j : Fin q, σ.arr aPA j.val = (pt j).2.1.val
  pE : ∀ j : Fin q, σ.arr aPE j.val = (pt j).2.2.val
  rz : ∀ j : Fin q, σ.arr aRZ j.val = Rz s pt j
  cP : ArrL aCP ((clist e b φ).map Prod.fst) σ
  cB : ArrL aCB ((clist e b φ).map Prod.snd) σ
  hA0 : 0 < E.A
  hAL : E.A * (L + 2) ≤ 2 ^ (E.w - 1)
  hAN : E.A * n ≤ 2 ^ (E.w - 1)
  hPw : P * 2 ^ L < 2 ^ E.w
  hMw : ∏ j, Rz s pt j < 2 ^ (E.w - 2)
  hD : ((n : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1

end

section
variable {E : Env}

/-- A wrapping product of a signed and a small unsigned register. -/
theorem runs_mulZ {x a b : ℕ} {σ : St} {Q : St → ℕ → Prop} (z : ℤ) (c : ℕ) (ha : σ.reg a = zenc E.w z)
    (hb : σ.reg b = c) (hc : c < 2 ^ E.w) (h : Q (σ.set x (zenc E.w (z * c))) 4) :
    Runs E (.asg x (.bin .mul (.r a) (.r b))) σ Q := by
  refine ⟨_, _, ?_, h⟩
  have h1 : σ.reg a % 2 ^ E.w = zenc E.w z := by rw [ha]; exact Nat.mod_eq_of_lt (zenc_lt _ _)
  have h2 : σ.reg b % 2 ^ E.w = zenc E.w c := by rw [hb, Nat.mod_eq_of_lt hc, zenc_natCast _ _ hc]
  have h3 := zenc_mul E.w z c
  simp only [den, sf, Bool.and_self, if_true, ev, h1, h2, h3, Nat.mod_eq_of_lt (zenc_lt _ _)]
  rfl

theorem runs_sdiv {t x y h : ℕ} {σ : St} {Q : St → ℕ → Prop} (hw : 2 ≤ E.w) (z : ℤ) (Y : ℕ)
    (hx : σ.reg x = zenc E.w z) (hy : σ.reg y = Y) (hY : 0 < Y) (hYw : Y < 2 ^ (E.w - 2))
    (hh : σ.reg h = 2 ^ (E.w - 1)) (hz1 : -2 ^ (E.w - 2) ≤ z) (hz2 : z < 2 ^ (E.w - 2))
    (hQ : ∀ c ≤ 20, Q (σ.set t (zenc E.w (z / Y))) c) : Runs E (sdivC t x y h) σ Q := by
  obtain ⟨c, hd, hc⟩ := sdivC_den E hw t x y h σ z Y hx hy hY hYw hh hz1 hz2
  exact ⟨_, c, hd, hQ c hc⟩

end

section
variable {E : Env} {P : ℕ} [NeZero P]

omit [NeZero P] in
theorem clist_length {q d s n : ℕ} (e : Fin n ≃ Co q d s) (b φ : Co q d s → ZMod P) :
    (clist e b φ).length = n := by simp [clist]

theorem mu_lt {q d s : ℕ} (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (h l : ℕ) :
    mu b φ ω pt h l ≤ ∏ j, Rz s pt j :=
  Finset.prod_le_prod' fun j _ => cntM_le b φ ω pt j h l

theorem valWork_run {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b φ : Co q d s → ZMod P)
    (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)
    (aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm : ℕ) (σ : St)
    (H : ValH E e F L b φ ω ρ pt aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm σ)
    (c h l k : ℕ) (hC : σ.reg vaC = c) (hHr : σ.reg vaH = h) (hLr : σ.reg vaL = l) (hKr : σ.reg vaK = k)
    (hk : k < P) (hHw : h * Bz s pt < 2 ^ E.w) (hlw : l < 2 ^ E.w) (hmu : 0 < mu b φ ω pt h l)
    (hcF : c * 2 ^ (F + 1) < 2 ^ (E.w - 2)) :
    Runs E (valWork aPhi aB aOm aF aG aPA aPE aRZ aCP aCB aRe aIm) σ fun τ c' =>
      c' ≤ q * (Rmax d * (d * 506 + 723) + 70) + (n + 1) * (103 * L + 163) + 70 ∧
      τ.reg vaZ1 = zenc E.w (dvZ (smulZ c (pJ e F L b φ ρ k)) (mu b φ ω pt h l)).1 ∧
      τ.reg vaZ2 = zenc E.w (dvZ (smulZ c (pJ e F L b φ ρ k)) (mu b φ ω pt h l)).2 ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have PH := H.pass
  have FH := H.fix
  have hw := FH.hw
  have hF8 := FH.hF
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hpP := PH.hpP
  have hPP : (P + 1) * P < 2 ^ E.w := by
    have : (P + 1) * P = P * P + P := by ring
    rw [this]; have := Nat.le_mul_of_pos_left (P * P + P) (show 0 < 2 ^ 10 by norm_num); omega
  have hPl : P < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) hPP
  have e2 : 2 ^ E.w = 4 * 2 ^ (E.w - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have e1 : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hBz1 : 1 ≤ Bz s pt := Nat.one_le_two_pow
  have hBzw : Bz s pt < 2 ^ E.w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by unfold Rmax; positivity)) H.hRBw
  have hhw : h < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hBz1) hHw
  have hA0 := H.hA0
  have hnw : n < 2 ^ E.w := by have := Nat.le_mul_of_pos_left n hA0; have := H.hAN; omega
  have hcw : c < 2 ^ E.w := by
    have := Nat.le_mul_of_pos_right c (show 0 < 2 ^ (F + 1) by positivity); omega
  have hMw : ∏ j, Rz s pt j < 2 ^ E.w := by have := H.hMw; omega
  have hmuw : mu b φ ω pt h l < 2 ^ (E.w - 2) := lt_of_le_of_lt (mu_lt b φ ω pt h l) H.hMw
  have hρ : ρ.val < P := ZMod.val_lt ρ
  unfold valWork
  refine runs_asg_seq (by okt [hHr]; exact hhw) ?_
  refine runs_asg_seq (by okt [hLr]; exact hlw) ?_
  have P2 := PH.congr (τ := ((σ.set rH (evn σ (.r vaH))).set rLl (evn (σ.set rH (evn σ (.r vaH))) (.r vaL))))
    (by simp) (by intro y hy; rcases hy with h | h | h | h | h | h | h <;> subst h <;> simp)
  refine runs_seq (Runs.mono (muC_run s pt aPhi aB aOm aF aG aPA aPE aRZ b φ ω _ h l P2 (by simp [hHr])
    (by simp [H.rBz']) hHw hBzw (by simp [hLr]) hlw (fun j i => by simp [H.phi]) (fun j i => by simp [H.ba])
    (ArrL.of_arr H.tF (by simp)) (ArrL.of_arr H.tG (by simp)) (fun j => by simp [H.pA])
    (fun j => by simp [H.pE]) (fun j => by simp [H.rz]) hMw) ?_)
  intro τ1 c1 ⟨hc1, hmu1, hfr1, ha1, hp1⟩
  have f1 : ∀ y, y ∉ muW → y ≠ rH → y ≠ rLl → τ1.reg y = σ.reg y := by
    intro y a1 a2 a3; rw [hfr1 y a1]; simp [a2, a3]
  have t1N : τ1.reg vaN = n := by rw [f1 _ (by decide) (by decide) (by decide), H.rN]
  have t1K : τ1.reg vaK = k := by rw [f1 _ (by decide) (by decide) (by decide), hKr]
  have t1R : τ1.reg vaRo = ρ.val := by rw [f1 _ (by decide) (by decide) (by decide), H.rRo]
  refine runs_asg_seq (by okt [t1N]; exact hnw) ?_
  refine runs_asg_seq (by okt [t1K]; omega) ?_
  refine runs_asg_seq (by okt [t1R]; omega) ?_
  set l0 := clist e b φ with hl0
  have hl0n : l0.length = n := clist_length e b φ
  set σ3 := ((τ1.set jN (evn τ1 (.r vaN))).set jK (evn (τ1.set jN (evn τ1 (.r vaN))) (.r vaK))).set jR
    (evn ((τ1.set jN (evn τ1 (.r vaN))).set jK (evn (τ1.set jN (evn τ1 (.r vaN))) (.r vaK))) (.r vaRo))
    with hσ3
  have g3 : ∀ y, y ∉ muW → y ≠ rH → y ≠ rLl → y ≠ jN → y ≠ jK → y ≠ jR → σ3.reg y = σ.reg y := by
    intro y a1 a2 a3 a4 a5 a6; rw [hσ3]; simp only [St.set_reg]; rw [if_neg a6, if_neg a5, if_neg a4]
    exact f1 y a1 a2 a3
  have a3 : σ3.arr = σ.arr := by rw [hσ3]; simp [ha1]
  have FH3 : FixH E σ3 F L := FH.of (g3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (g3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (g3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (g3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hTab3 : TabP E aRe aIm F L σ3 := fun m hm => by rw [a3]; exact H.tab m hm
  obtain ⟨τ2, c2, hd2, hc2, hj1, hj2, hfr2, ha2, hpos2⟩ := jcC_den E σ3 aCP aCB aRe aIm F L P ρ.val k l0 FH3 hTab3
    hA0 H.hAL (by rw [hl0n]; exact H.hAN)
    (by rw [g3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact PH.hp) hP H.hPw hPP
    (by rw [hσ3]; simp [t1N, hl0n]) (by rw [hσ3]; simp [t1K]) (by rw [hσ3]; simp [t1R]) hk hρ
    (ArrL.of_arr H.cP a3) (ArrL.of_arr H.cB a3)
    (fun ab hab => by
      rw [hl0, clist, List.mem_map] at hab
      obtain ⟨i, -, rfl⟩ := hab
      exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩)
    (by rw [hl0n]; exact H.hD)
  refine runs_seq ⟨τ2, c2, hd2, ?_⟩
  have hwr : ∀ y, (y < 540 ∨ 558 < y) → y ∉ wr (jcC aCP aCB aRe aIm) := by
    intro y hy hm
    have : wr (jcC aCP aCB aRe aIm) = wr (jcC 0 0 0 0) := rfl
    rw [this] at hm
    have key : ∀ z ∈ wr (jcC 0 0 0 0), 540 ≤ z ∧ z ≤ 558 := by decide
    have := key y hm; omega
  have f2 : ∀ y, (y < 540 ∨ 558 < y) → y ∉ muW → y ≠ rH → y ≠ rLl → y ≠ jN → y ≠ jK → y ≠ jR →
      τ2.reg y = σ.reg y := by
    intro y a0 a1 a2 a3 a4 a5 a6; rw [hfr2 y (hwr y a0)]; exact g3 y a1 a2 a3 a4 a5 a6
  have t2C : τ2.reg vaC = c := by
    rw [f2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hC]
  have t2M : τ2.reg rMu = mu b φ ω pt h l := by
    rw [hfr2 _ (hwr _ (by decide))]; rw [hσ3]; simp [hmu1]
  have t2H : τ2.reg fH = 2 ^ (E.w - 1) := by
    rw [f2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact FH.rH
  set z := jcA F L P ρ.val k l0 with hz
  have hzb := jcA_take_bd F L P ρ.val k hP hF8 FH.hL l0 (by rw [hl0n]; exact H.hD) l0.length
  rw [List.take_length] at hzb
  have hcF' : (c : ℤ) * 2 ^ (F + 1) < 2 ^ (E.w - 2) := by exact_mod_cast hcF
  have hb1 : -2 ^ (E.w - 2) ≤ z.1 * (c : ℤ) ∧ z.1 * (c : ℤ) < 2 ^ (E.w - 2) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hzb.1
    have hc0 : (0 : ℤ) ≤ c := by positivity
    have u1 := mul_le_mul_of_nonneg_right h2 hc0
    have u2 := mul_le_mul_of_nonneg_right h1 hc0
    have u3 : (2 : ℤ) ^ (F + 1) * c = c * 2 ^ (F + 1) := mul_comm _ _
    rw [neg_mul] at u2
    constructor <;> linarith
  have hb2 : -2 ^ (E.w - 2) ≤ z.2 * (c : ℤ) ∧ z.2 * (c : ℤ) < 2 ^ (E.w - 2) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hzb.2
    have hc0 : (0 : ℤ) ≤ c := by positivity
    have u1 := mul_le_mul_of_nonneg_right h2 hc0
    have u2 := mul_le_mul_of_nonneg_right h1 hc0
    have u3 : (2 : ℤ) ^ (F + 1) * c = c * 2 ^ (F + 1) := mul_comm _ _
    rw [neg_mul] at u2
    constructor <;> linarith
  refine runs_seq (runs_mulZ z.1 c hj1 t2C hcw ?_)
  refine runs_seq (runs_mulZ z.2 c (by simp [hj2]) (by simp [t2C]) hcw ?_)
  refine runs_seq (runs_sdiv (by omega) (z.1 * c) _ (by simp) (by simp [t2M]) hmu hmuw (by simp [t2H])
    hb1.1 hb1.2 ?_)
  intro c5 hc5
  refine runs_sdiv (by omega) (z.2 * c) _ (by simp) (by simp [t2M]) hmu hmuw (by simp [t2H])
    hb2.1 hb2.2 ?_
  intro c6 hc6
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hl0n] at hc2; simp only [ecost]; omega
  · simp [pJ, smulZ, dvZ, hz, hl0, mul_comm]
  · simp [pJ, smulZ, dvZ, hz, hl0, mul_comm]
  · simp [ha2, a3]
  · rw [St.set_pos, St.set_pos, St.set_pos, St.set_pos, hpos2, hσ3]; simp [hp1]


theorem ValH.congr {q d s n : ℕ} {e : Fin n ≃ Co q d s} {F L : ℕ} {b φ : Co q d s → ZMod P}
    {ω : LI q d → Option (ZMod P)} {ρ : ZMod P} {pt : Pat q d}
    {aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm : ℕ} {σ τ : St}
    (H : ValH E e F L b φ ω ρ pt aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm σ)
    (ha : τ.arr = σ.arr)
    (hr : ∀ y, y ∈ [rQ, rD, rOff, rAQ, rBQ, rPat, 514, fF, fQ, fH, fL, rBz, vaRB, vaN, vaRo] →
      τ.reg y = σ.reg y) :
    ValH E e F L b φ ω ρ pt aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm τ where
  pass := H.pass.congr ha (by intro y hy; exact hr y (by rcases hy with h | h | h | h | h | h | h <;> simp [h]))
  fix := H.fix.of (hr _ (by simp)) (hr _ (by simp)) (hr _ (by simp)) (hr _ (by simp))
  tab := fun m hm => by rw [ha]; exact H.tab m hm
  rBz' := by rw [hr _ (by simp)]; exact H.rBz'
  rRB := by rw [hr _ (by simp)]; exact H.rRB
  hRBw := H.hRBw
  rN := by rw [hr _ (by simp)]; exact H.rN
  rRo := by rw [hr _ (by simp)]; exact H.rRo
  phi := fun j i => by rw [ha]; exact H.phi j i
  ba := fun j i => by rw [ha]; exact H.ba j i
  tF := ArrL.of_arr H.tF ha
  tG := ArrL.of_arr H.tG ha
  tD := ArrL.of_arr H.tD ha
  tA := ArrL.of_arr H.tA ha
  tE := ArrL.of_arr H.tE ha
  pD := fun j => by rw [ha]; exact H.pD j
  pA := fun j => by rw [ha]; exact H.pA j
  pE := fun j => by rw [ha]; exact H.pE j
  rz := fun j => by rw [ha]; exact H.rz j
  cP := ArrL.of_arr H.cP ha
  cB := ArrL.of_arr H.cB ha
  hA0 := H.hA0
  hAL := H.hAL
  hAN := H.hAN
  hPw := H.hPw
  hMw := H.hMw
  hD := H.hD

omit [NeZero P] in
theorem keyOf_le (B Rq x : ℕ) (hR : 1 ≤ Rq) : OM.keyOf B Rq x ≤ x := by
  unfold OM.keyOf
  have h1 : x / (Rq * B) * B ≤ x / (Rq * B) * (Rq * B) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hR)
  have h2 : x % B ≤ x % (Rq * B) := by
    have : x % (Rq * B) % B = x % B := Nat.mod_mod_of_dvd x (Dvd.intro_left Rq rfl)
    rw [← this]; exact Nat.mod_le _ _
  have h3 := Nat.div_add_mod x (Rq * B)
  rw [mul_comm] at h3; omega

/-- The value of one match key, as a run. -/
theorem valC_run {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b φ : Co q d s → ZMod P)
    (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)
    (aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm : ℕ) (σ : St)
    (H : ValH E e F L b φ ω ρ pt aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm σ)
    (c x : ℕ) (hC : σ.reg vaC = c) (hX : σ.reg vaX = x) (hxw : x < 2 ^ E.w)
    (hcF : c * 2 ^ (F + 1) < 2 ^ (E.w - 2))
    (hmu : OM.keyOf (Bz s pt) (Rmax d ^ q) x < P →
      patOf (xk b φ ((OM.keyOf (Bz s pt) (Rmax d ^ q) x : ℕ) : ZMod P)) = pt →
      0 < mu b φ ω pt (x / (Rmax d ^ q * Bz s pt)) (x % Bz s pt)) :
    Runs E (valC aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm) σ fun τ c' =>
      c' ≤ q * (d * 103 + 260) + q * (Rmax d * (d * 506 + 723) + 70) + (n + 1) * (103 * L + 163) + 150 ∧
      τ.reg vaZ1 = zenc E.w (OM.vX e F L b φ ω ρ pt c x).1 ∧
      τ.reg vaZ2 = zenc E.w (OM.vX e F L b φ ω ρ pt c x).2 ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have PH := H.pass
  have hR1 : 1 ≤ Rmax d ^ q := Nat.one_le_pow _ _ (by unfold Rmax; positivity)
  have hBz1 : 1 ≤ Bz s pt := Nat.one_le_two_pow
  have hkx : x / (Rmax d ^ q * Bz s pt) * Bz s pt + x % Bz s pt ≤ x := keyOf_le _ _ x hR1
  have hlB : x % Bz s pt < Bz s pt := Nat.mod_lt _ (by omega)
  have hd1 : x / (Rmax d ^ q * Bz s pt) ≤ x := Nat.div_le_self _ _
  have hRBw := H.hRBw
  have hBw : Bz s pt < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hRBw
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hpP := PH.hpP
  have hPl : P < 2 ^ E.w := by
    have : P ≤ P * P + P := by omega
    have := Nat.le_mul_of_pos_left (P * P + P) (show 0 < 2 ^ 10 by norm_num); omega
  unfold valC
  refine runs_asg_seq (by okt [hX, H.rRB]; omega) ?_
  refine runs_asg_seq (by okt [hX, H.rBz']; omega) ?_
  refine runs_asg_seq (by okt [hX, H.rRB, H.rBz']; omega) ?_
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_asg_seq (by okt []; omega) ?_
  have hkdef : OM.keyOf (Bz s pt) (Rmax d ^ q) x =
      x / (Rmax d ^ q * Bz s pt) * Bz s pt + x % Bz s pt := rfl
  refine runs_gen fun σ0 hσ0 => ?_
  have g0 : ∀ y, y ≠ vaH → y ≠ vaL → y ≠ vaK → y ≠ vaZ1 → y ≠ vaZ2 → σ0.reg y = σ.reg y := by
    intro y a1 a2 a3 a4 a5; rw [← hσ0]; simp [a1, a2, a3, a4, a5]
  have s0K : σ0.reg vaK = OM.keyOf (Bz s pt) (Rmax d ^ q) x := by rw [← hσ0, hkdef]; simp [hX, H.rRB, H.rBz']
  have s0H : σ0.reg vaH = x / (Rmax d ^ q * Bz s pt) := by rw [← hσ0]; simp [hX, H.rRB]
  have s0L : σ0.reg vaL = x % Bz s pt := by rw [← hσ0]; simp [hX, H.rBz']
  have s0Z1 : σ0.reg vaZ1 = 0 := by rw [← hσ0]; simp
  have s0Z2 : σ0.reg vaZ2 = 0 := by rw [← hσ0]; simp
  have s0P : σ0.reg 514 = P := by
    rw [g0 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact PH.hp
  have a0 : σ0.arr = σ.arr := by rw [← hσ0]; simp
  have p0 : σ0.pos = σ.pos := by rw [← hσ0]; simp
  clear hσ0
  have hz0 : zenc E.w 0 = 0 := by simp [zenc]
  refine runs_ite (by okt [s0K]; omega) (by okt [s0P]; omega) ?_ ?_
  · intro hlt
    simp only [evn_r, s0K, s0P] at hlt
    set K0 := OM.keyOf (Bz s pt) (Rmax d ^ q) x with hK0
    have hKv : ((K0 : ℕ) : ZMod P).val = K0 := ZMod.val_cast_of_lt hlt
    refine runs_asg_seq (by okt [s0K]; omega) ?_
    have hG : 2 ^ 30 * (q * Cc d + 1) < 2 ^ E.w := by
      have h1 := Nat.le_mul_of_pos_left (q * Cc d + 1) (show 0 < nn (q := q) (d := d) s + 1 by omega)
      have h2 : 2 ^ 30 * (q * Cc d + 1) ≤ 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) h1
      have := PH.hbB; omega
    have g1 : ∀ y, y ≠ vaH → y ≠ vaL → y ≠ vaK → y ≠ vaZ1 → y ≠ vaZ2 → y ≠ rKk →
        (σ0.set rKk (evn σ0 (.r vaK))).reg y = σ.reg y := by
      intro y a1 a2 a3 a4 a5 a6; simp only [St.set_reg]; rw [if_neg a6]; exact g0 y a1 a2 a3 a4 a5
    have r1 : ∀ y, y ∈ [rQ, rD, rOff, rAQ, rBQ, rPat, 514, fF, fQ, fH, fL, rBz, vaRB, vaN, vaRo] →
        y ≠ vaH ∧ y ≠ vaL ∧ y ≠ vaK ∧ y ≠ vaZ1 ∧ y ≠ vaZ2 ∧ y ≠ rKk ∧ y ∉ poOW := by
      intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
    refine runs_seq (Runs.mono (patOfC_run aPhi aB aD aA aE aPD aPA aPE b φ ((K0 : ℕ) : ZMod P) pt _
      (by rw [g1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact PH.hq)
      (by rw [g1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact PH.hd)
      (by simp [s0K, hKv])
      (by rw [g1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact PH.hp)
      (fun j i => by simp [a0, H.phi]) (fun j i => by simp [a0, H.ba])
      (ArrL.of_arr H.tD (by simp [a0])) (ArrL.of_arr H.tA (by simp [a0])) (ArrL.of_arr H.tE (by simp [a0]))
      (fun j => by simp [a0, H.pD]) (fun j => by simp [a0, H.pA]) (fun j => by simp [a0, H.pE])
      PH.ha512 PH.haqd PH.haq' PH.hpP hG) ?_)
    intro τ1 c1 ⟨hc1, hok, hfr1, ha1, hp1⟩
    have t1 : ∀ y, y ≠ vaH → y ≠ vaL → y ≠ vaK → y ≠ vaZ1 → y ≠ vaZ2 → y ≠ rKk → y ∉ poOW →
        τ1.reg y = σ.reg y := by
      intro y a1 a2 a3 a4 a5 a6 a7; rw [hfr1 y a7]; exact g1 y a1 a2 a3 a4 a5 a6
    have t1o : ∀ y, y ∉ poOW → y ≠ rKk → τ1.reg y = σ0.reg y := by
      intro y a1 a2; rw [hfr1 y a1]; simp [a2]
    have t1a : τ1.arr = σ.arr := by rw [ha1]; simp [a0]
    refine runs_ite (by okt [hok]; split_ifs <;> omega) (by okt []; omega) ?_ ?_
    · intro hlt2
      simp only [evn_r, evn_k, hok] at hlt2
      have hpt : ¬ patOf (xk b φ ((K0 : ℕ) : ZMod P)) = pt := by
        intro hh; rw [if_pos hh] at hlt2; omega
      refine runs_skip ⟨by simp only [ecost, cc_zero, cc_one]; omega, ?_, ?_, t1a, by rw [hp1]; simp [p0]⟩
      · rw [t1o _ (by decide) (by decide), s0Z1, OM.vX, if_neg (fun h => hpt h.2)]; simp [hz0]
      · rw [t1o _ (by decide) (by decide), s0Z2, OM.vX, if_neg (fun h => hpt h.2)]; simp [hz0]
    · intro hge2
      simp only [evn_r, evn_k, hok] at hge2
      have hpt : patOf (xk b φ ((K0 : ℕ) : ZMod P)) = pt := by
        by_contra hh; rw [if_neg hh] at hge2; omega
      have H1 := H.congr (τ := τ1) t1a (fun y hy => by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := r1 y hy; exact t1 y a1 a2 a3 a4 a5 a6 a7)
      have hHw : x / (Rmax d ^ q * Bz s pt) * Bz s pt < 2 ^ E.w := by omega
      refine (valWork_run e F L b φ ω ρ pt aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm τ1 H1
        c (x / (Rmax d ^ q * Bz s pt)) (x % Bz s pt) K0
        (by rw [t1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hC])
        (by rw [t1o _ (by decide) (by decide), s0H]) (by rw [t1o _ (by decide) (by decide), s0L])
        (by rw [t1o _ (by decide) (by decide), s0K]) hlt hHw (by omega) (hmu hlt hpt) hcF).mono ?_
      intro τ2 c2 ⟨hc2, hz1, hz2, ha2, hp2⟩
      refine ⟨by simp only [ecost, cc_zero, cc_one]; omega, ?_, ?_, by rw [ha2, t1a],
        by rw [hp2, hp1]; simp [p0]⟩
      · rw [hz1, OM.vX, if_pos ⟨hlt, hpt⟩]
      · rw [hz2, OM.vX, if_pos ⟨hlt, hpt⟩]
  · intro hge
    simp only [evn_r, s0K, s0P] at hge
    refine runs_skip ⟨by simp only [ecost, cc_zero]; omega, ?_, ?_, a0, p0⟩
    · rw [s0Z1, OM.vX, if_neg (fun h => hge h.1)]; simp [hz0]
    · rw [s0Z2, OM.vX, if_neg (fun h => hge h.1)]; simp [hz0]


omit [NeZero P] in
theorem valC_wr (aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm : ℕ) :
    ∀ y ∈ wr (valC aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm),
      (540 ≤ y ∧ y ≤ 558) ∨ (740 ≤ y ∧ y ≤ 775) ∨ (1125 ≤ y ∧ y ≤ 1131) := by
  have : wr (valC aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm) =
      wr (valC 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) := rfl
  rw [this]; decide +kernel

/-- **The value of one match key.** `vaZ1, vaZ2 = zenc (OM.vX e F L b φ ω ρ pt c x)`; registers outside
540–558, 740–775 and 1125–1131 are unchanged. -/
theorem valC_den {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b φ : Co q d s → ZMod P)
    (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)
    (aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm : ℕ) (σ : St)
    (H : ValH E e F L b φ ω ρ pt aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm σ)
    (c x : ℕ) (hC : σ.reg vaC = c) (hX : σ.reg vaX = x) (hxw : x < 2 ^ E.w)
    (hcF : c * 2 ^ (F + 1) < 2 ^ (E.w - 2))
    (hmu : OM.keyOf (Bz s pt) (Rmax d ^ q) x < P →
      patOf (xk b φ ((OM.keyOf (Bz s pt) (Rmax d ^ q) x : ℕ) : ZMod P)) = pt →
      0 < mu b φ ω pt (x / (Rmax d ^ q * Bz s pt)) (x % Bz s pt)) :
    ∃ τ c', den E (valC aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm) σ = (.ok τ, c') ∧
      c' ≤ q * (d * 103 + 260) + q * (Rmax d * (d * 506 + 723) + 70) + (n + 1) * (103 * L + 163) + 150 ∧
      τ.reg vaZ1 = zenc E.w (OM.vX e F L b φ ω ρ pt c x).1 ∧
      τ.reg vaZ2 = zenc E.w (OM.vX e F L b φ ω ρ pt c x).2 ∧
      (∀ y, (y < 540 ∨ (558 < y ∧ y < 740) ∨ (775 < y ∧ y < 1125) ∨ 1131 < y) → τ.reg y = σ.reg y) ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  obtain ⟨τ, c', hd, ⟨h1, h2, h3, h4, h5⟩, hfr⟩ :=
    (valC_run e F L b φ ω ρ pt aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm σ H c x hC hX hxw hcF
      hmu).frame
  refine ⟨τ, c', hd, h1, h2, h3, fun y hy => hfr y fun hm => ?_, h4, h5⟩
  have := valC_wr aPhi aB aOm aF aG aD aA aE aPD aPA aPE aRZ aCP aCB aRe aIm y hm
  omega

/-- The positivity hypothesis of `valC_den` from correct key lists and `x ∈ allK`. -/
theorem valC_mu_pos {q d s : ℕ} (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (HK LK : List ℕ) (hK : KeysOK b φ ω pt HK LK) (x : ℕ) (hx : x ∈ allK (Bz s pt) (Rmax d ^ q) HK LK) :
    OM.keyOf (Bz s pt) (Rmax d ^ q) x < P →
      patOf (xk b φ ((OM.keyOf (Bz s pt) (Rmax d ^ q) x : ℕ) : ZMod P)) = pt →
      0 < mu b φ ω pt (x / (Rmax d ^ q * Bz s pt)) (x % Bz s pt) :=
  fun hP hpt => OM.mu_pos_of_mem b φ ω pt HK LK hK x hx hP hpt

end

end SS.Fast.Impl.HL
