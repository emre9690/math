import Submission.Fast.Impl.Enum

/-!
# The preliminary search on the machine

After the picker leaves the complement of the picked set `S` in `ag`, enumerate the distinct subset sums of
`S` (indices with `ag = 0`) into `a0S`, give up if there are more than `cap`; then those of the rest into `a1S`,
give up likewise; else look for a pair summing to `t` and halt with the answer. `det_code`: this halts with
`b` exactly when `prelimOut … (toFin n S) = some b`, and otherwise continues.
-/

namespace SS.Fast.Impl

open Finset SS.Prob SS.Prob.Prog

theorem enumL_pos (a : ℕ → ℕ) (sel : ℕ → Bool) (i : ℕ) : 0 < (enumL a sel i).length :=
  List.length_pos_of_mem ((mem_enumL a sel i 0).2 ⟨∅, Finset.empty_subset _, by simp⟩)

theorem enumL_le_sum (a : ℕ → ℕ) (sel : ℕ → Bool) (n x : ℕ) (hx : x ∈ enumL a sel n) :
    x ≤ ∑ j ∈ Finset.range n, a j := by
  obtain ⟨I, hI, rfl⟩ := (mem_enumL a sel n x).1 hx
  exact Finset.sum_le_sum_of_subset (hI.trans (Finset.filter_subset _ _))

theorem selV_toFin (n : ℕ) (S : Finset ℕ) (j : ℕ) (hj : j < n) : selV (toFin n S) j = decide (j ∈ S) := by
  simp [selV, toFin, hj]

theorem selV_toFin_compl (n : ℕ) (S : Finset ℕ) (j : ℕ) (hj : j < n) :
    selV (toFin n S)ᶜ j = decide (j ∉ S) := by
  simp [selV, toFin, hj]

def detCode (aIn ag a0S a0T a1S a1T : ℕ) : Stmt :=
  .seq (enumCode false aIn ag a0S a0T) (.ite eCap eL .skip (.seq (mov xL0 eL)
    (.seq (enumCode true aIn ag a1S a1T) (.ite eCap eL .skip (.seq (mov xL1 eL)
      (.seq (matchCode a0S a1S) (.ite 0 xF (.halt true) (.halt false))))))))

def detR : List ℕ := enumR ++ [xL0, xL1] ++ matchR

/-- A stage either halts with the verdict given, or ends in a state meeting `post`. -/
def StageRes (E : Env) (s : Stmt) (σ : St) (o : Option Bool) (C : ℕ) (post : St → Prop) : Prop :=
  match o with
  | some b => Hl E s σ b C
  | none => ∃ σ', Ok E s σ σ' C ∧ post σ'

section
variable (E : Env)

theorem det_code (aIn ag a0S a0T a1S a1T n cap M t : ℕ) (a : ℕ → ℕ) (S : Finset ℕ)
    (d01 : a0S ≠ a0T) (d02 : a0S ≠ a1S) (d03 : a0S ≠ a1T) (d12 : a0T ≠ a1S) (d13 : a0T ≠ a1T) (d23 : a1S ≠ a1T)
    (dg0 : ag ≠ a0S) (dg1 : ag ≠ a0T) (dg2 : ag ≠ a1S) (dg3 : ag ≠ a1T)
    (di0 : aIn ≠ a0S) (di1 : aIn ≠ a0T) (di2 : aIn ≠ a1S) (di3 : aIn ≠ a1T)
    (hTM : ∑ j ∈ Finset.range n, a j < M) (hMw : 2 * M < 2 ^ E.w) (hcw : 2 * cap + 2 < 2 ^ E.w)
    (hcA : E.A * (2 * cap + 2) ≤ 2 ^ (E.w - 1)) (hnA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (hnw : n + 1 < 2 ^ E.w)
    (σ : St) (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hN : σ.reg eN = n) (hCap : σ.reg eCap = cap)
    (hM : σ.reg eM = M) (hT : σ.reg xT = t) (hin : ∀ j < n, σ.arr aIn j = a j)
    (hag : RepSet ag n (Finset.range n \ S) σ) :
    StageRes E (detCode aIn ag a0S a0T a1S a1T) σ (prelimOut n a t cap (toFin n S))
      ((58 * cap + 27) * n * 2 + 36 * cap + 40)
      (fun σ' => σ'.pos = σ.pos ∧ FrameA detR [a0S, a0T, a1S, a1T] σ σ') := by
  set sel0 := selV (toFin n S) with hsel0
  set sel1 := selV (toFin n S)ᶜ with hsel1
  have hagv : ∀ j < n, σ.arr ag j = if j ∈ S then 0 else 1 := fun j hj => by
    rw [hag j hj]; by_cases h : j ∈ S <;> simp [h, hj]
  have hs0 : ∀ j < n, sel0 j = (decide (σ.arr ag j < 1) != false) := fun j hj => by
    rw [hsel0, selV_toFin n S j hj, hagv j hj]; by_cases h : j ∈ S <;> simp [h]
  have hs1' : ∀ j < n, sel1 j = (decide (σ.arr ag j < 1) != true) := fun j hj => by
    rw [hsel1, selV_toFin_compl n S j hj, hagv j hj]; by_cases h : j ∈ S <;> simp [h]
  obtain ⟨σ1, he0, hp1, hI1, ha1, hf1⟩ := enum_code E aIn ag a0S a0T n cap M false a sel0 d01 dg0 dg1 di0 di1
    hTM hMw hcw hcA hnA hnw σ h0 h1 hN hCap hM hin hs0
  set L0 := enumL a sel0 n with hL0
  have r1 : ∀ y, y ∉ enumR → σ1.reg y = σ.reg y := hf1
  have hsub : ∀ y, y ∈ enumR → y ∈ detR := fun y hy => by simp only [detR, List.mem_append]; tauto
  have fr1 : FrameA detR [a0S, a0T, a1S, a1T] σ σ1 := ⟨fun b hb => ha1 b (fun e => hb (by simp [e]))
    (fun e => hb (by simp [e])), fun y hy => hf1 y (fun h' => hy (hsub y h'))⟩
  have hcap1 : σ1.reg eCap = cap := hI1.rCap
  by_cases hc0 : cap < L0.length
  · have hout : prelimOut n a t cap (toFin n S) = none := by unfold prelimOut; rw [if_pos (Or.inl hc0)]
    rw [hout]
    have hl : cap < σ1.reg eL := by
      rcases hI1.st with ⟨-, -, hl⟩ | ⟨hc, -⟩
      · rw [hl]; exact hc0
      · exact hc
    refine ⟨σ1, ?_, hp1, fr1⟩
    unfold detCode
    exact Ok.mono (Ok.seq he0 (Ok.iteT (by rw [hcap1]; exact hl) (Ok.skip (E := E) _))) (by generalize (58 * cap + 27) * n = P; omega)
  have hH0 : Holds a0S M L0 σ1 := by
    rcases hI1.st with hH | ⟨-, hc⟩
    · exact hH
    · exact absurd hc hc0
  have hl0 : σ1.reg eL = L0.length := hH0.2.2
  set σ2 := σ1.set xL0 L0.length with hσ2
  have m2 : Ok E (mov xL0 eL) σ1 σ2 1 :=
    Ok.op' E (by simp [hσ2, hl0, hI1.r0, opv_add (show L0.length + 0 < 2 ^ E.w by omega)])
  have e2a : σ2.arr = σ1.arr := by simp [hσ2]
  have hin2 : ∀ j < n, σ2.arr aIn j = a j := fun j hj => by rw [e2a, ha1 aIn di0 di1]; exact hin j hj
  have hs1 : ∀ j < n, sel1 j = (decide (σ2.arr ag j < 1) != true) := fun j hj => by
    rw [e2a, ha1 ag dg0 dg1]; exact hs1' j hj
  obtain ⟨σ3, he1, hp3, hI3, ha3, hf3⟩ := enum_code E aIn ag a1S a1T n cap M true a sel1 d23 dg2 dg3 di2 di3
    hTM hMw hcw hcA hnA hnw σ2 (by simp [hσ2, hI1.r0]) (by simp [hσ2, hI1.r1]) (by simp [hσ2, hI1.rN])
    (by simp [hσ2, hcap1]) (by simp [hσ2, hI1.rM]) hin2 hs1
  set L1 := enumL a sel1 n with hL1
  have fr3 : FrameA detR [a0S, a0T, a1S, a1T] σ σ3 := ⟨fun b hb => by
      rw [ha3 b (fun e => hb (by simp [e])) (fun e => hb (by simp [e])), e2a]; exact fr1.1 b hb,
    fun y hy => by
      rw [hf3 y (fun h' => hy (hsub y h'))]
      have : y ≠ xL0 := fun e => hy (by simp [e, detR])
      simp [hσ2, this]; exact fr1.2 y hy⟩
  have hp3' : σ3.pos = σ.pos := by rw [hp3]; simp [hσ2, hp1]
  have hcap3 : σ3.reg eCap = cap := hI3.rCap
  by_cases hc1 : cap < L1.length
  · have hout : prelimOut n a t cap (toFin n S) = none := by unfold prelimOut; rw [if_pos (Or.inr hc1)]
    rw [hout]
    have hl : cap < σ3.reg eL := by
      rcases hI3.st with ⟨-, -, hl⟩ | ⟨hc, -⟩
      · rw [hl]; exact hc1
      · exact hc
    refine ⟨σ3, ?_, hp3', fr3⟩
    unfold detCode
    exact Ok.mono (Ok.seq he0 (Ok.iteF (by rw [hcap1, hl0]; omega) (Ok.seq m2 (Ok.seq he1
      (Ok.iteT (by rw [hcap3]; exact hl) (Ok.skip (E := E) _)))))) (by generalize (58 * cap + 27) * n = P; omega)
  have hH1 : Holds a1S M L1 σ3 := by
    rcases hI3.st with hH | ⟨-, hc⟩
    · exact hH
    · exact absurd hc hc1
  have hl1 : σ3.reg eL = L1.length := hH1.2.2
  set σ4 := σ3.set xL1 L1.length with hσ4
  have m4 : Ok E (mov xL1 eL) σ3 σ4 1 :=
    Ok.op' E (by simp [hσ4, hl1, hI3.r0, opv_add (show L1.length + 0 < 2 ^ E.w by omega)])
  have hbP : ∀ x ∈ L0, x < M := fun x hx => lt_of_le_of_lt (enumL_le_sum a sel0 n x hx) hTM
  have hbQ : ∀ x ∈ L1, x < M := fun x hx => lt_of_le_of_lt (enumL_le_sum a sel1 n x hx) hTM
  have r4 : ∀ y, y ∉ detR → σ4.reg y = σ.reg y := fun y hy => by
    have : y ≠ xL1 := fun e => hy (by simp [e, detR])
    simp [hσ4, this]; exact fr3.2 y hy
  obtain ⟨σ5, hm, hp5, hF5, hf5⟩ := match_code E a0S a1S L0 L1 t (enumL_sorted _ _ _) (enumL_sorted _ _ _)
    (enumL_pos _ _ _) (enumL_pos _ _ _) (fun x hx y hy => by have := hbP x hx; have := hbQ y hy; omega)
    (by omega) (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega)) hcA)
    (le_trans (Nat.mul_le_mul_left _ (by omega)) hcA) σ4 (by rw [r4 0 (by decide), h0])
    (by rw [r4 1 (by decide), h1])
    (fun p hp => by
      simp only [hσ4, St.set_arr]; rw [ha3 a0S d02 d03, e2a]; exact hH0.1 p hp)
    (fun q hq => by simp only [hσ4, St.set_arr]; exact hH1.1 q hq)
    (by
      simp only [hσ4, St.set_reg]; rw [if_neg (by decide), hf3 xL0 (by decide)]; simp [hσ2])
    (by simp [hσ4]) (by rw [r4 xT (by decide), hT])
  have hout : prelimOut n a t cap (toFin n S) = some (decide (Pair L0 L1 t)) := by
    unfold prelimOut; rw [if_neg (not_or.mpr ⟨hc0, hc1⟩)]; rfl
  rw [hout]
  show Hl E _ σ _ _
  have h50 : σ5.reg 0 = 0 := by rw [hf5.2 0 (by decide), r4 0 (by decide), h0]
  have pre : ∀ b C, Hl E (.ite 0 xF (.halt true) (.halt false)) σ5 b C →
      Hl E (detCode aIn ag a0S a0T a1S a1T) σ b (2 * ((58 * cap + 27) * n + 10) + 6 +
        (18 * (L0.length + L1.length) + 6) + C) := fun b C hc => by
    unfold detCode
    exact Hl.mono (Hl.seq_ok he0 (Hl.iteF (by rw [hcap1, hl0]; omega) (Hl.seq_ok m2 (Hl.seq_ok he1
      (Hl.iteF (by rw [hcap3, hl1]; omega) (Hl.seq_ok m4 (Hl.seq_ok hm hc))))))) (by omega)
  have hlc : 18 * (L0.length + L1.length) ≤ 36 * cap := by omega
  by_cases hpr : Pair L0 L1 t
  · rw [decide_eq_true hpr]
    refine Hl.mono (pre true 3 (Hl.mono (Hl.iteT (by rw [h50, hF5, if_pos hpr]; omega) (Hl.halt _ _)) (by omega)))
      (by generalize (58 * cap + 27) * n = P; omega)
  · rw [decide_eq_false hpr]
    refine Hl.mono (pre false 3 (Hl.mono (Hl.iteF (by rw [h50, hF5, if_neg hpr]; omega) (Hl.halt _ _)) (by omega)))
      (by generalize (58 * cap + 27) * n = P; omega)

end

def prelimCode (aIn ag a0S a0T a1S a1T : ℕ) : Stmt :=
  .seq (pickCode ag) (.ite uOK 1 .skip (detCode aIn ag a0S a0T a1S a1T))

def prelimR : List ℕ := pickR ++ detR

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
theorem prelim_code (aIn ag a0S a0T a1S a1T n cap M t K : ℕ) (a : ℕ → ℕ)
    (d01 : a0S ≠ a0T) (d02 : a0S ≠ a1S) (d03 : a0S ≠ a1T) (d12 : a0T ≠ a1S) (d13 : a0T ≠ a1T) (d23 : a1S ≠ a1T)
    (dg0 : ag ≠ a0S) (dg1 : ag ≠ a0T) (dg2 : ag ≠ a1S) (dg3 : ag ≠ a1T)
    (di0 : aIn ≠ a0S) (di1 : aIn ≠ a0T) (di2 : aIn ≠ a1S) (di3 : aIn ≠ a1T) (dig : aIn ≠ ag)
    (hTM : ∑ j ∈ Finset.range n, a j < M) (hMw : 2 * M < 2 ^ E.w) (hcw : 2 * cap + 2 < 2 ^ E.w)
    (hcA : E.A * (2 * cap + 2) ≤ 2 ^ (E.w - 1)) (hnA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hK : K < 2 ^ E.w) (hn4 : 4 * n + 4 < 2 ^ E.w)
    (σ : St) (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hN : σ.reg eN = n) (hkN : σ.reg kN = n) (hK' : σ.reg uK = K)
    (hCap : σ.reg eCap = cap) (hM : σ.reg eM = M) (hT : σ.reg xT = t) (hin : ∀ j < n, σ.arr aIn j = a j) :
    StageRes E (prelimCode aIn ag a0S a0T a1S a1T) σ
      (runP (prelimRun (w := E.w) n K (prelimOut n a t cap)) ρw σ.pos).1
      ((17 * n + 10 * K + 40) * (n / 2) + 6 * n + 10 + ((58 * cap + 27) * n * 2 + 36 * cap + 42))
      (fun σ' => σ'.pos = (runP (prelimRun (w := E.w) n K (prelimOut n a t cap)) ρw σ.pos).2 ∧
        FrameA prelimR [ag, a0S, a0T, a1S, a1T] σ σ') := by
  obtain ⟨σ1, hpk, hp1, hout1, hf1⟩ := pick_code E ρw hρ ag n K hK hn4 hnA σ h0 h1 hK' hkN
  have hrun : runP (prelimRun (w := E.w) n K (prelimOut n a t cap)) ρw σ.pos =
      ((match (runP (Fast.pickSub (w := E.w) (Finset.range n) (n / 2) K) ρw σ.pos).1 with
        | none => none
        | some V => prelimOut n a t cap (toFin n V)),
        (runP (Fast.pickSub (w := E.w) (Finset.range n) (n / 2) K) ρw σ.pos).2) := by
    unfold prelimRun; rw [runP_bind]; rfl
  rw [hrun]
  have r1 : ∀ y, y ∉ pickR → σ1.reg y = σ.reg y := hf1.2
  have fr1 : FrameA prelimR [ag, a0S, a0T, a1S, a1T] σ σ1 := ⟨fun b hb => hf1.1 b (fun h' => hb (by
    simp at h'; simp [h'])), fun y hy => r1 y (fun h' => hy (by simp [prelimR, h']))⟩
  revert hout1 hp1
  generalize (runP (Fast.pickSub (w := E.w) (Finset.range n) (n / 2) K) ρw σ.pos) = o
  intro hp1 hout1
  obtain ⟨oS, r⟩ := o
  cases oS with
  | none =>
    have hu : σ1.reg uOK = 0 := hout1
    refine ⟨σ1, Ok.mono (Ok.seq hpk (Ok.iteT (by rw [hu, r1 1 (by decide), h1]; omega) (Ok.skip (E := E) _)))
      (by omega), hp1, fr1⟩
  | some S =>
    obtain ⟨hu, hS, hrep⟩ := hout1
    have hd := det_code E aIn ag a0S a0T a1S a1T n cap M t a S d01 d02 d03 d12 d13 d23 dg0 dg1 dg2 dg3 di0 di1 di2
      di3 hTM hMw hcw hcA hnA (by omega) σ1 (by rw [r1 0 (by decide), h0]) (by rw [r1 1 (by decide), h1])
      (by rw [r1 eN (by decide), hN]) (by rw [r1 eCap (by decide), hCap]) (by rw [r1 eM (by decide), hM])
      (by rw [r1 xT (by decide), hT]) (fun j hj => by rw [hf1.1 aIn (by simp [dig])]; exact hin j hj) hrep
    have hc1 : ¬ σ1.reg uOK < σ1.reg 1 := by rw [hu, r1 1 (by decide), h1]; omega
    simp only at hd ⊢
    revert hd
    cases prelimOut n a t cap (toFin n S) with
    | none =>
      rintro ⟨σ2, hdet, hp2, hf2⟩
      refine ⟨σ2, Ok.mono (Ok.seq hpk (Ok.iteF hc1 hdet)) (by omega), by rw [hp2, hp1], ?_⟩
      refine ⟨fun b hb => by rw [hf2.1 b (fun h' => hb (by simp at h'; simp [h'])), fr1.1 b hb], fun y hy => ?_⟩
      rw [hf2.2 y (fun h' => hy (by simp [prelimR, h'])), fr1.2 y hy]
    | some b =>
      intro hdet
      exact Hl.mono (Hl.seq_ok hpk (Hl.iteF hc1 hdet)) (by omega)

end

end SS.Fast.Impl
