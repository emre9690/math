import Submission.Fast.HL.KeysLst
import Submission.Fast.HL.Prod
import Submission.Fast.HL.KeysList

/-!
# The digit loop: lists, then product enumeration, for each digit

`digC lst eK aCnt aLst aOut cD nD`: for each digit `h < nD` (counter `cD`) run `lst` (which fills `aCnt`, `aLst`
with the lists `Lh h j`, `j < q`), set `gK := eK` (= `K0 h`) and append the keys with `prodC`.
-/

namespace SS.Fast.Impl.HL

open ProdM KeysM

section
variable {E : Env}

theorem repD_invK (f : St → R × ℕ) (c N : ℕ) (C : ℕ → ℕ) (I : ℕ → St → Prop)
    (hstep : ∀ k < N, ∀ τ, I k τ → ∃ τ' c1, f (τ.set c k) = (.ok τ', c1) ∧ c1 ≤ C k ∧ I (k + 1) τ') :
    ∀ r k τ, k + r = N → I k τ → ∃ τ' c', repD f c r k τ = (.ok (τ'.set c N), c') ∧
      c' ≤ (∑ i ∈ Finset.range r, (C (k + i) + 3)) + 2 ∧ I N τ'
  | 0, k, τ, hk, hI => ⟨τ, 2, by simp only [repD]; rw [show k = N by omega],
      by simp, by rw [← show k = N by omega]; exact hI⟩
  | r + 1, k, τ, hk, hI => by
    obtain ⟨τ1, c1, hf, hc1, hI1⟩ := hstep k (by omega) τ hI
    obtain ⟨τ', c', hr, hc', hI'⟩ := repD_invK f c N C I hstep r (k + 1) τ1 (by omega) hI1
    refine ⟨τ', c1 + 3 + c', ?_, ?_, hI'⟩
    · simp only [repD, hf, hr]
    · rw [Finset.sum_range_succ', add_zero]
      have : ∑ i ∈ Finset.range r, (C (k + (i + 1)) + 3) = ∑ i ∈ Finset.range r, (C (k + 1 + i) + 3) := by
        apply Finset.sum_congr rfl; intro i _; rw [show k + (i + 1) = k + 1 + i by omega]
      omega

/-- A counted loop by invariant with a cost `C k` for pass `k`. -/
theorem runs_repK {s : Cm} {c n : ℕ} {σ : St} {Q : St → ℕ → Prop} (hN : σ.reg n < 2 ^ E.w) (C : ℕ → ℕ)
    (I : ℕ → St → Prop) (hI0 : I 0 σ)
    (hstep : ∀ k < σ.reg n, ∀ τ, I k τ → Runs E s (τ.set c k) fun τ' c1 => c1 ≤ C k ∧ I (k + 1) τ')
    (hQ : ∀ τ c', c' ≤ (∑ i ∈ Finset.range (σ.reg n), (C i + 3)) + 3 → I (σ.reg n) τ →
      Q (τ.set c (σ.reg n)) c') :
    Runs E (.rep c n s) σ Q := by
  obtain ⟨τ, c', hr, hc, hI⟩ := repD_invK (den E s) c (σ.reg n) C I
    (fun k hk τ hI => by obtain ⟨τ', c1, h1, h2, h3⟩ := hstep k hk τ hI; exact ⟨τ', c1, h1, h2, h3⟩)
    (σ.reg n) 0 σ (by omega) hI0
  refine ⟨_, 1 + c', ?_, hQ τ _ (by simp only [zero_add] at hc; omega) hI⟩
  simp only [den, if_pos hN, hr]

end

def digC (lst : Cm) (eK : Ex) (aCnt aLst aOut cD nD : ℕ) : Cm :=
  .rep cD nD (.seq lst (.seq (.asg gK eK) (prodC aCnt aLst aOut)))

/-- The keys of the first `k` digits. -/
def Tpre (q R W0 : ℕ) (K0 : ℕ → ℕ) (Lh : ℕ → ℕ → List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).flatMap fun h => KeysM.blk q R (K0 h) W0 (Lh h)

/-- The saturated count after `k` digits. -/
def mK (q R W0 CAP : ℕ) (K0 : ℕ → ℕ) (Lh : ℕ → ℕ → List ℕ) (k : ℕ) : ℕ := min (Tpre q R W0 K0 Lh k).length (CAP + 1)

/-- The number of keys appended at digit `k`. -/
def MK (q R W0 CAP : ℕ) (K0 : ℕ → ℕ) (Lh : ℕ → ℕ → List ℕ) (k : ℕ) : ℕ :=
  min (pre (Lh k) q) (CAP + 1 - mK q R W0 CAP K0 Lh k)

theorem Tpre_succ (q R W0 : ℕ) (K0 : ℕ → ℕ) (Lh : ℕ → ℕ → List ℕ) (k : ℕ) :
    Tpre q R W0 K0 Lh (k + 1) = Tpre q R W0 K0 Lh k ++ KeysM.blk q R (K0 k) W0 (Lh k) := by
  simp [Tpre, List.range_succ, List.flatMap_append]

theorem mK_succ (q R W0 CAP : ℕ) (K0 : ℕ → ℕ) (Lh : ℕ → ℕ → List ℕ) (k : ℕ) :
    mK q R W0 CAP K0 Lh (k + 1) = mK q R W0 CAP K0 Lh k + MK q R W0 CAP K0 Lh k := by
  unfold MK mK; rw [Tpre_succ, List.length_append, length_blk]; omega

theorem sum_MK (q R W0 CAP : ℕ) (K0 : ℕ → ℕ) (Lh : ℕ → ℕ → List ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, MK q R W0 CAP K0 Lh i = mK q R W0 CAP K0 Lh n := by
  induction n with
  | zero => simp [mK, Tpre]
  | succ n ih => rw [Finset.sum_range_succ, ih, mK_succ]

/-- The registers the digit loop keeps. -/
def dF (Wl : List ℕ) (cD y : ℕ) : Prop := y ∉ Wl ∧ y ≠ cD ∧ (y < 804 ∨ y = 805 ∨ 817 < y)

/-- Invariant of the digit loop. -/
def DI (q R W0 CAP : ℕ) (K0 : ℕ → ℕ) (Lh : ℕ → ℕ → List ℕ) (aCnt aLst aOut : ℕ) (Wl : List ℕ) (cD : ℕ)
    (σ : St) (k : ℕ) (τ : St) : Prop :=
  τ.reg gM0 = mK q R W0 CAP K0 Lh k ∧
  (∀ i < mK q R W0 CAP K0 Lh k, τ.arr aOut i = (Tpre q R W0 K0 Lh k).getD i 0) ∧
  (∀ y, dF Wl cD y → τ.reg y = σ.reg y) ∧
  (∀ a, a ≠ aLst → a ≠ aCnt → a ≠ aOut → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos

section
variable {E : Env}

set_option maxHeartbeats 4000000 in
/-- **The digit loop.** -/
theorem digC_run (lst : Cm) (eK : Ex) (aCnt aLst aOut cD nD : ℕ) (Wl : List ℕ) (Lh : ℕ → ℕ → List ℕ)
    (K0 : ℕ → ℕ) (σ : St) (N q S R W0 CAP CL0 Ce : ℕ)
    (hN : σ.reg nD = N) (hNw : N < 2 ^ E.w)
    (hq : σ.reg gQ = q) (hS : σ.reg gS = S) (hR : σ.reg gR = R) (hW : σ.reg gW = W0) (hC : σ.reg gCap = CAP)
    (hM : σ.reg gM0 = 0)
    (hWl : ∀ y, 800 ≤ y → y ≤ 817 → y ∉ Wl) (hcD : cD ∉ Wl) (hcD' : cD < 800 ∨ 817 < cD)
    (hL : ∀ τ h, h < N → τ.reg cD = h → (∀ y, dF Wl cD y → τ.reg y = σ.reg y) →
      (∀ a, a ≠ aLst → a ≠ aCnt → a ≠ aOut → τ.arr a = σ.arr a) → τ.pos = σ.pos →
      Runs E lst τ fun τ' c => c ≤ CL0 ∧ (∀ j < q, τ'.arr aCnt j = (Lh h j).length) ∧
        (∀ j < q, ∀ i (hi : i < (Lh h j).length), τ'.arr aLst (j * S + i) = (Lh h j)[i]) ∧
        (∀ y, y ∉ Wl → τ'.reg y = τ.reg y) ∧ (∀ a, a ≠ aLst → a ≠ aCnt → τ'.arr a = τ.arr a) ∧ τ'.pos = τ.pos)
    (hK : ∀ τ h, h < N → τ.reg cD = h → (∀ y, dF Wl cD y → τ.reg y = σ.reg y) →
      okE E τ eK ∧ evn τ eK = K0 h)
    (hCe : ecost eK + 1 ≤ Ce)
    (hLS : ∀ h < N, ∀ j < q, (Lh h j).length ≤ S)
    (hKey : ∀ h < N, ∀ i < pre (Lh h) q, K0 h + W0 * keyAt R (Lh h) q i < 2 ^ E.w)
    (hK0 : ∀ h < N, K0 h < 2 ^ E.w)
    (hw : 1 ≤ E.w) (hRw : R < 2 ^ E.w) (hWw : W0 < 2 ^ E.w)
    (d1 : aOut ≠ aCnt) (d2 : aOut ≠ aLst)
    (hCS : (CAP + 1) * (S + 1) < 2 ^ E.w) (hA1 : 1 ≤ E.A) (hA2 : E.A * (q * (S + 1) + 1) ≤ 2 ^ (E.w - 1))
    (hA3 : E.A * (CAP + 1) ≤ 2 ^ (E.w - 1)) :
    Runs E (digC lst eK aCnt aLst aOut cD nD) σ fun τ c =>
      c ≤ N * (CL0 + Ce + 40 * (q + 1) + 3) + 40 * (q + 1) * (CAP + 1) + 3 ∧
      τ.reg gM0 = min (Tpre q R W0 K0 Lh N).length (CAP + 1) ∧
      (∀ i < min (Tpre q R W0 K0 Lh N).length (CAP + 1), τ.arr aOut i = (Tpre q R W0 K0 Lh N).getD i 0) ∧
      (∀ y, dF Wl cD y → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aLst → a ≠ aCnt → a ≠ aOut → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  unfold digC
  refine runs_repK (by rw [hN]; exact hNw)
    (fun k => CL0 + Ce + 40 * (MK q R W0 CAP K0 Lh k + 1) * (q + 1))
    (DI q R W0 CAP K0 Lh aCnt aLst aOut Wl cD σ) ?_ ?_ ?_
  · refine ⟨by simp [hM, mK, Tpre], fun i hi => by simp [mK, Tpre] at hi, fun y _ => rfl, fun a _ _ _ => rfl,
      rfl⟩
  · intro k hk τ hI
    rw [hN] at hk
    obtain ⟨iM, iE, iF, iA, iP⟩ := hI
    have f0 : ∀ y, dF Wl cD y → (τ.set cD k).reg y = σ.reg y := fun y hy => by
      rw [St.set_reg, if_neg hy.2.1, iF y hy]
    refine runs_seq ((hL (τ.set cD k) k hk (by simp) f0 (fun a h1 h2 h3 => by rw [St.set_arr, iA a h1 h2 h3])
      (by simp [iP])).mono ?_)
    intro τ1 c1 ⟨hc1, hCnt, hLst, hfr1, ha1, hp1⟩
    have f1 : ∀ y, dF Wl cD y → τ1.reg y = σ.reg y := fun y hy => by rw [hfr1 y hy.1, f0 y hy]
    have r1 : ∀ y, 800 ≤ y → y ≤ 817 → τ1.reg y = τ.reg y := fun y h1 h2 => by
      rw [hfr1 y (hWl y h1 h2), St.set_reg, if_neg (by omega)]
    have r1' : ∀ y, 800 ≤ y → y ≤ 805 → y ≠ 804 → τ1.reg y = σ.reg y := fun y h1 h2 h3 =>
      f1 y ⟨hWl y h1 (by omega), by omega, by omega⟩
    obtain ⟨hok, hev⟩ := hK τ1 k hk (by rw [hfr1 _ hcD]; simp) f1
    refine runs_asg_seq hok ?_
    rw [hev]
    set τ2 := τ1.set gK (K0 k) with hτ2
    have hMk : mK q R W0 CAP K0 Lh k ≤ CAP + 1 := min_le_right _ _
    obtain ⟨τ3, c3, hd, hc3, hm3, -, he3, hfa3, hoa3, hr3, hp3⟩ := prodC_den aCnt aLst aOut (Lh k) τ2 q S R W0 (K0 k)
      CAP (mK q R W0 CAP K0 Lh k) hw
      (by rw [hτ2, St.set_reg, if_neg (by decide), r1' _ (by omega) (by omega) (by omega), hq])
      (by rw [hτ2, St.set_reg, if_neg (by decide), r1' _ (by omega) (by omega) (by omega), hS])
      (by rw [hτ2, St.set_reg, if_neg (by decide), r1' _ (by omega) (by omega) (by omega), hR])
      (by rw [hτ2, St.set_reg, if_neg (by decide), r1' _ (by omega) (by omega) (by omega), hW])
      (by rw [hτ2, St.set_reg, if_pos rfl])
      (by rw [hτ2, St.set_reg, if_neg (by decide), r1' _ (by omega) (by omega) (by omega), hC])
      (by rw [hτ2, St.set_reg, if_neg (by decide), r1 _ (by omega) (by omega), iM])
      hRw hWw (hK0 k hk) (fun j hj => by rw [hτ2, St.set_arr, hCnt j hj])
      (fun j hj i hi => by rw [hτ2, St.set_arr, hLst j hj i hi]) (fun j hj => hLS k hk j hj) d1 d2 hMk hCS hA1
      hA2 hA3 (fun i hi => hKey k hk i (lt_of_lt_of_le hi (min_le_left _ _)))
    refine ⟨τ3, c3, hd, ?_⟩
    have eMK : min (pre (Lh k) q) (CAP + 1 - mK q R W0 CAP K0 Lh k) = MK q R W0 CAP K0 Lh k := rfl
    rw [eMK] at hc3 hm3 he3 hfa3
    have ea : ∀ a i, a ≠ aLst → a ≠ aCnt → τ2.arr a i = τ.arr a i := fun a i h1 h2 => by
      rw [hτ2, St.set_arr, ha1 a h1 h2]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : ecost eK + 1 + c3 ≤ Ce + 40 * (MK q R W0 CAP K0 Lh k + 1) * (q + 1) := by omega
      omega
    · rw [hm3, mK_succ]
    · intro i hi
      rw [mK_succ] at hi
      rw [Tpre_succ]
      by_cases him : i < mK q R W0 CAP K0 Lh k
      · rw [hfa3 i (Or.inl him), ea aOut i d2 d1, iE i him]
        have : i < (Tpre q R W0 K0 Lh k).length := lt_of_lt_of_le him (min_le_left _ _)
        simp [List.getElem?_append_left this]
      · obtain ⟨i', rfl⟩ : ∃ i', i = mK q R W0 CAP K0 Lh k + i' := ⟨i - mK q R W0 CAP K0 Lh k, by omega⟩
        have hi' : i' < MK q R W0 CAP K0 Lh k := by omega
        have hlt : mK q R W0 CAP K0 Lh k < CAP + 1 := by
          unfold MK at hi'; omega
        have hmk : mK q R W0 CAP K0 Lh k = (Tpre q R W0 K0 Lh k).length := by
          unfold mK at hlt ⊢; omega
        have hip : i' < pre (Lh k) q := lt_of_lt_of_le hi' (min_le_left _ _)
        rw [he3 i' hi']
        rw [hmk, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        simp [KeysM.blk, List.getElem?_map, pk_get R q (Lh k) i' hip]
    · intro y hy
      have h1 : y < 806 ∨ 817 < y := by have := hy.2.2; omega
      rw [hr3 y h1, hτ2, St.set_reg, if_neg (by have := hy.2.2; omega), f1 y hy]
    · intro a h1 h2 h3
      funext i
      rw [hoa3 a h3, ea a i h1 h2, iA a h1 h2 h3]
    · rw [hp3, hτ2, St.set_pos, hp1]; simp [iP]
  · intro τ c hc hI
    rw [hN] at hc hI ⊢
    obtain ⟨iM, iE, iF, iA, iP⟩ := hI
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hs : ∑ i ∈ Finset.range N, (CL0 + Ce + 40 * (MK q R W0 CAP K0 Lh i + 1) * (q + 1) + 3) =
          N * (CL0 + Ce + 40 * (q + 1) + 3) + 40 * (q + 1) * mK q R W0 CAP K0 Lh N := by
        have e1 : N * (CL0 + Ce + 40 * (q + 1) + 3) = ∑ _i ∈ Finset.range N, (CL0 + Ce + 40 * (q + 1) + 3) := by
          simp
        rw [← sum_MK, Finset.mul_sum, e1, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have : mK q R W0 CAP K0 Lh N ≤ CAP + 1 := min_le_right _ _
      have := Nat.mul_le_mul_left (40 * (q + 1)) this
      omega
    · rw [St.set_reg, if_neg (by omega), iM]; rfl
    · intro i hi; rw [St.set_arr]; exact iE i hi
    · intro y hy; rw [St.set_reg, if_neg hy.2.1, iF y hy]
    · intro a h1 h2 h3; rw [St.set_arr, iA a h1 h2 h3]
    · simp [iP]

end
end SS.Fast.Impl.HL
