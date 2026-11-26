import Submission.Fast.HL.Draw

/-!
# The sample-index draws of one pattern

`idxC aU`: with the success flag `cFl = 1`, draw `N` (register `cN`) indices `idxSamp m MM K` (`m` in `cM`,
`K` in `cKK`) as `unifCapped m (bitsFor m) K`, stopping at the first failure, and store them at `aU[t]`.
`idxC_run`: it reads exactly the words of the fold `dfold` of these draws.
Also: splitting and shifting `dfold`.
-/

open SS.Prob SS.Prob.Prog SS.Fast

namespace SS.Fast.Impl.HL

scoped notation "cFl" => (1200 : ℕ)
scoped notation "cT" => (1201 : ℕ)
scoped notation "cN" => (1202 : ℕ)
scoped notation "cM" => (1203 : ℕ)
scoped notation "cKK" => (1204 : ℕ)

section Fold
variable {W : ℕ} {Ω : Type}

theorem dfold_zero (ρ : ℕ → BitVec W) (g : ℕ → Prog (BitVec W) (Option Ω)) (acc : Option (List Ω) × ℕ) :
    dfold ρ g 0 acc = acc := rfl

theorem dfold_add (ρ : ℕ → BitVec W) (g : ℕ → Prog (BitVec W) (Option Ω)) (m : ℕ) :
    ∀ (k : ℕ) (acc : Option (List Ω) × ℕ),
      dfold ρ g (m + k) acc = dfold ρ (fun j => g (m + j)) k (dfold ρ g m acc)
  | 0, acc => rfl
  | k + 1, acc => by
    rw [← Nat.add_assoc, dfold_succ, dfold_succ, dfold_add ρ g m k acc]
    rfl

theorem dfold_congr (ρ : ℕ → BitVec W) (g g' : ℕ → Prog (BitVec W) (Option Ω)) :
    ∀ (m : ℕ), (∀ j < m, g j = g' j) → ∀ acc : Option (List Ω) × ℕ, dfold ρ g m acc = dfold ρ g' m acc
  | 0, _, acc => rfl
  | m + 1, h, acc => by
    rw [dfold_succ, dfold_succ, dfold_congr ρ g g' m (fun j hj => h j (by omega)) acc]
    unfold dstep; rw [h m (by omega)]

theorem dfold_pre (ρ : ℕ → BitVec W) (g : ℕ → Prog (BitVec W) (Option Ω)) (m : ℕ) (l0 : List Ω) (r : ℕ) :
    dfold ρ g m (some l0, r) = ((dfold ρ g m (some [], r)).1.map (fun l => l0 ++ l), (dfold ρ g m (some [], r)).2) := by
  rw [runP_drawPi_fold ρ m g l0 r, runP_drawPi_fold ρ m g [] r]
  simp [Option.map_map, Function.comp_def]

/-- A block of draws that all fail at once. -/
theorem dfold_fail (ρ : ℕ → BitVec W) (g : ℕ → Prog (BitVec W) (Option Ω)) (m : ℕ) (hm : 0 < m)
    (h : ∀ j < m, g j = ret none) (r : ℕ) : dfold ρ g m (some [], r) = (none, r) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [dfold_shift]
  have h0 : dstep ρ g (some [], r) 0 = (none, r) := by unfold dstep; simp [h 0 (by omega)]
  rw [h0, dfold_none]

end Fold

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

theorem runP_idxSamp (m MM K r : ℕ) (hm : m ≤ MM) :
    (runP (idxSamp (w := E.w) m MM K) ρw r).2 = (runP (unifCapped (w := E.w) m (bitsFor m) K) ρw r).2 ∧
      (runP (idxSamp (w := E.w) m MM K) ρw r).1.map Fin.val = (runP (unifCapped (w := E.w) m (bitsFor m) K) ρw r).1 := by
  unfold idxSamp; rw [runP_obind]
  rcases hu : runP (unifCapped (w := E.w) m (bitsFor m) K) ρw r with ⟨_ | v, r'⟩
  · simp
  · have hv : v < m := runP_unifCapped_lt E ρw m (bitsFor m) K r v (by rw [hu])
    simp only
    rw [dif_pos (by omega)]
    simp

/-- One index draw: skip after a failure, else draw and store or clear the flag. -/
def idxB (aU : ℕ) : Cm :=
  .ite (.k 0) (.r cFl) (.seq unifC (.ite (.r sF) (.k 1) (.asg cFl (.k 0)) (.sto aU (.r cT) (.r sV)))) .skip

/-- The `N` index draws of one pattern. -/
def idxC (aU : ℕ) : Cm :=
  .seq (.asg dM (.r cM)) (.seq p2C (.seq (.asg sP (.r dT)) (.seq (.asg sM (.r cM)) (.seq (.asg sK (.r cKK))
    (.rep cT cN (idxB aU))))))

/-- The loop invariant of the index draws. -/
def IInv (m MM K aU p0 k : ℕ) (τ : St) : Prop :=
  τ.pos = (dfold ρw (fun _ => idxSamp (w := E.w) m MM K) k (some [], p0)).2 ∧
    τ.reg cFl = (if (dfold ρw (fun _ => idxSamp (w := E.w) m MM K) k (some [], p0)).1.isSome then 1 else 0) ∧
    ∀ l, (dfold ρw (fun _ => idxSamp (w := E.w) m MM K) k (some [], p0)).1 = some l →
      ∀ i (h : i < l.length), τ.arr aU i = l[i].val

theorem IInv_set (m MM K aU p0 k : ℕ) (τ : St) (x v : ℕ) (hx : x ≠ cFl) (h : IInv E ρw m MM K aU p0 k τ) :
    IInv E ρw m MM K aU p0 k (τ.set x v) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by simpa using h1, by simp [Ne.symm hx, h2], by simpa using h3⟩

include hρ in
theorem idxB_step (m MM K aU p0 k : ℕ) (τ : St) (hmM : m ≤ MM)
    (hI : IInv E ρw m MM K aU p0 k τ)
    (hP : τ.reg sP = 2 ^ bitsFor m) (hL : bitsFor m < E.w) (hM : τ.reg sM = m) (hMw : m < 2 ^ E.w)
    (hK : τ.reg sK = K) (hKw : K < 2 ^ E.w) (hdI : τ.reg cT = k) (hkw : k < 2 ^ E.w)
    (hkA : E.A * (k + 1) ≤ 2 ^ (E.w - 1)) :
    Runs E (idxB aU) τ fun τ' c => c ≤ 23 * K + 40 ∧ IInv E ρw m MM K aU p0 (k + 1) τ' ∧
      (∀ b, b ≠ aU → τ'.arr b = τ.arr b) := by
  obtain ⟨hpos, hF, harr⟩ := hI
  have hρw := hρw_of E ρw hρ
  have h1w : (1 : ℕ) < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  set g : ℕ → Prog (BitVec E.w) (Option (Fin MM)) := fun _ => idxSamp (w := E.w) m MM K with hg
  set D := dfold ρw g k (some [], p0) with hD
  have hD1 : dfold ρw g (k + 1) (some [], p0) = dstep ρw g D k := dfold_succ _ _ _ _
  rcases hDo : D.1 with _ | l
  · rw [hDo] at hF
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at hF
    refine runs_ite (by okt []; omega) (by okt [hF]; omega) (fun h => by simp [hF] at h) (fun _ => ?_)
    refine runs_skip ⟨by simp, ?_, fun _ _ => rfl⟩
    have hs : dstep ρw g D k = D := by unfold dstep; rw [hDo]
    unfold IInv; rw [← hg, hD1, hs]
    exact ⟨hpos, by rw [hDo]; simpa using hF, fun l' hl' => by rw [hDo] at hl'; cases hl'⟩
  · rw [hDo] at hF
    simp only [Option.isSome_some, if_true] at hF
    have hlen : l.length = k := dfold_length ρw _ k p0 l (by rw [← hD, hDo])
    refine runs_ite (by okt []; omega) (by okt [hF]; omega) (fun _ => ?_) (fun h => by simp [hF] at h)
    obtain ⟨τ1, c1, hd1, hc1, hp1, hF1, hV1⟩ :=
      unifC_den E ρw hρ τ m (bitsFor m) K hP hL hM hMw hK hKw hρw
    have hfr1 := den_frame unifC τ τ1 (by rw [hd1])
    have har1 := den_arr unifC τ τ1 noSto_unifC (by rw [hd1])
    have hdF1 : τ1.reg cFl = 1 := by rw [hfr1 cFl (by decide), hF]
    have hdI1 : τ1.reg cT = k := by rw [hfr1 cT (by decide), hdI]
    refine runs_seq ⟨τ1, c1, hd1, ?_⟩
    obtain ⟨hr2, hr1⟩ := runP_idxSamp E ρw m MM K D.2 hmM
    have hstep : dstep ρw g D k =
        ((runP (idxSamp (w := E.w) m MM K) ρw D.2).1.map (fun v => l ++ [v]),
          (runP (idxSamp (w := E.w) m MM K) ρw D.2).2) := by
      unfold dstep; rw [hDo]
    rw [← hpos] at hstep hr1 hr2
    rcases hu : (runP (unifCapped (w := E.w) m (bitsFor m) K) ρw τ.pos) with ⟨_ | v, r'⟩
    · rw [hu] at hF1 hp1 hr1 hr2
      simp only [Option.isSome_none, Bool.false_eq_true, if_false] at hF1
      have hn : (runP (idxSamp (w := E.w) m MM K) ρw τ.pos).1 = none := by
        simpa using hr1
      refine runs_ite (by okt [hF1]; omega) (by okt []; omega) (fun _ => ?_) (fun h => by simp [hF1] at h)
      refine runs_asg (by okt []; omega) ⟨by simp; omega, ?_, fun b _ => by simp [har1]⟩
      unfold IInv; rw [← hg, hD1, hstep, hn]
      refine ⟨by simpa [hr2] using hp1, by simp, fun l' hl' => by simp at hl'⟩
    · rw [hu] at hF1 hp1 hr1 hr2
      simp only [Option.isSome_some, if_true] at hF1
      have hV : τ1.reg sV = v := hV1 v (by rw [hu])
      have hvm : v < m := runP_unifCapped_lt E ρw m (bitsFor m) K τ.pos v (by rw [hu])
      obtain ⟨x, hx, hxv⟩ : ∃ x, (runP (idxSamp (w := E.w) m MM K) ρw τ.pos).1 = some x ∧ x.val = v := by
        rcases h' : (runP (idxSamp (w := E.w) m MM K) ρw τ.pos).1 with _ | x
        · rw [h'] at hr1; simp at hr1
        · rw [h'] at hr1; simp at hr1; exact ⟨x, rfl, hr1⟩
      refine runs_ite (by okt [hF1]; omega) (by okt []; omega) (fun h => by simp [hF1] at h) (fun _ => ?_)
      refine runs_sto (by okt [hdI1]; omega) (by okt [hV]; omega) (by simp only [evn_r, hdI1]; exact hkA) ?_
      simp only [evn_r, hdI1, hV]
      refine ⟨by simp; omega, ?_, fun b hb => by funext j; simp [St.setA_arr, hb, har1]⟩
      unfold IInv; rw [← hg, hD1, hstep, hx]
      refine ⟨by simpa [hr2] using hp1, by simpa using hdF1, ?_⟩
      intro l' hl' i hi
      simp at hl'
      subst hl'
      simp only [St.setA_arr, true_and]
      rw [List.length_append, List.length_singleton] at hi
      by_cases hik : i < l.length
      · rw [if_neg (by omega), List.getElem_append_left hik, har1]
        exact harr l hDo i hik
      · have hik' : i = k := by omega
        subst hik'
        rw [if_pos rfl]
        simp only [← hlen, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton, hxv]

/-- The registers `idxC` writes. -/
theorem idxC_wr (aU y : ℕ) (hy : y ∈ wr (idxC aU)) :
    y = dM ∨ y = dT ∨ y = dW ∨ y = sP ∨ y = sM ∨ y = sK ∨ y = cT ∨ y = cFl ∨ y = sF ∨ y = sI ∨ y = sX ∨
      y = sV := by
  simp only [idxC, idxB, p2C, unifC, unifB, wr, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at hy
  omega

include hρ in
/-- **The index draws of one pattern.** -/
theorem idxC_run (m MM K N Lc aU : ℕ) (σ : St) (hm1 : 1 ≤ m) (hmM : m ≤ MM)
    (hF : σ.reg cFl = 1) (hN : σ.reg cN = N) (hMr : σ.reg cM = m) (hKr : σ.reg cKK = K) (hLr : σ.reg dLc = Lc)
    (hbL : bitsFor m ≤ Lc + 1) (hbw : bitsFor m < E.w) (hmw : m < 2 ^ E.w) (hKw : K < 2 ^ E.w)
    (hLcw : Lc < 2 ^ E.w) (hNw : N < 2 ^ E.w) (hNA : E.A * (N + 1) ≤ 2 ^ (E.w - 1)) :
    Runs E (idxC aU) σ fun τ c => c ≤ N * (23 * K + 43) + 15 * Lc + 40 ∧
      τ.pos = (dfold ρw (fun _ => idxSamp (w := E.w) m MM K) N (some [], σ.pos)).2 ∧
      τ.reg cFl = (if (dfold ρw (fun _ => idxSamp (w := E.w) m MM K) N (some [], σ.pos)).1.isSome then 1 else 0) ∧
      (∀ l, (dfold ρw (fun _ => idxSamp (w := E.w) m MM K) N (some [], σ.pos)).1 = some l →
        ∀ i (h : i < l.length), τ.arr aU i = l[i].val) ∧
      (∀ b, b ≠ aU → τ.arr b = σ.arr b) ∧
      (∀ y, y ≠ dM → y ≠ dT → y ≠ dW → y ≠ sP → y ≠ sM → y ≠ sK → y ≠ cT → y ≠ cFl → y ≠ sF → y ≠ sI →
        y ≠ sX → y ≠ sV → τ.reg y = σ.reg y) := by
  have hb1 := one_le_bitsFor m
  have hTw : 2 ^ bitsFor m < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hbw
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  suffices hR : Runs E (idxC aU) σ fun τ c => c ≤ N * (23 * K + 43) + 15 * Lc + 40 ∧
      τ.pos = (dfold ρw (fun _ => idxSamp (w := E.w) m MM K) N (some [], σ.pos)).2 ∧
      τ.reg cFl = (if (dfold ρw (fun _ => idxSamp (w := E.w) m MM K) N (some [], σ.pos)).1.isSome then 1 else 0) ∧
      (∀ l, (dfold ρw (fun _ => idxSamp (w := E.w) m MM K) N (some [], σ.pos)).1 = some l →
        ∀ i (h : i < l.length), τ.arr aU i = l[i].val) ∧
      (∀ b, b ≠ aU → τ.arr b = σ.arr b) by
    refine hR.frame.mono fun τ c ⟨⟨h1, h2, h3, h4, h5⟩, hfr⟩ => ⟨h1, h2, h3, h4, h5,
      fun y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => hfr y fun hy => ?_⟩
    rcases idxC_wr aU y hy with h | h | h | h | h | h | h | h | h | h | h | h <;> contradiction
  unfold idxC
  refine runs_asg_seq' E m (by okt [hMr]; omega) (by simp [hMr]) fun σ1 h1M h1f h1a h1p => ?_
  refine runs_seq ?_
  obtain ⟨τ2, c2, hd2, hc2, hT2, hfr2, har2, hp2⟩ :=
    p2C_run σ1 m Lc h1M (by rw [h1f _ (by decide), hLr]) hmw hLcw hbL hbw
  refine ⟨τ2, c2, hd2, ?_⟩
  have h2 : ∀ y, y ≠ dT → y ≠ dW → y ≠ dM → τ2.reg y = σ.reg y := fun y a b c => by
    rw [hfr2 y a b, h1f y c]
  refine runs_asg_seq' E (2 ^ bitsFor m) (by okt [hT2]; omega) (by simp [hT2]) fun σ3 h3P h3f h3a h3p => ?_
  have h2M : τ2.reg cM = m := by rw [h2 _ (by decide) (by decide) (by decide), hMr]
  have h2K : τ2.reg cKK = K := by rw [h2 _ (by decide) (by decide) (by decide), hKr]
  have h3dM : σ3.reg cM = m := by rw [h3f _ (by decide), h2M]
  refine runs_asg_seq' E m (by okt [h3dM]; omega) (by simp [h3dM]) fun σ4 h4M h4f h4a h4p => ?_
  have h4dK : σ4.reg cKK = K := by rw [h4f _ (by decide), h3f _ (by decide), h2K]
  refine runs_asg_seq' E K (by okt [h4dK]; omega) (by simp [h4dK]) fun σ5 h5K h5f h5a h5p => ?_
  have h5N : σ5.reg cN = N := by
    rw [h5f _ (by decide), h4f _ (by decide), h3f _ (by decide), h2 _ (by decide) (by decide) (by decide), hN]
  have h5F : σ5.reg cFl = 1 := by
    rw [h5f _ (by decide), h4f _ (by decide), h3f _ (by decide), h2 _ (by decide) (by decide) (by decide), hF]
  have h5P : σ5.reg sP = 2 ^ bitsFor m := by rw [h5f _ (by decide), h4f _ (by decide), h3P]
  have h5M : σ5.reg sM = m := by rw [h5f _ (by decide), h4M]
  have h5arr : σ5.arr = σ.arr := by rw [h5a, h4a, h3a, har2, h1a]
  have h5pos : σ5.pos = σ.pos := by rw [h5p, h4p, h3p, hp2, h1p]
  refine runs_rep (by rw [h5N]; exact hNw) (23 * K + 40)
    (fun k τ => IInv E ρw m MM K aU σ.pos k τ ∧
      (∀ y, y ∉ wr (idxB aU) → y ≠ cT → τ.reg y = σ5.reg y) ∧ (∀ b, b ≠ aU → τ.arr b = σ5.arr b))
    ⟨⟨by simp [dfold, h5pos], by simp [dfold, h5F], fun l hl i hi => by
        simp [dfold] at hl; subst hl; simp at hi⟩,
      fun _ _ _ => rfl, fun _ _ => rfl⟩ ?_ ?_
  · intro k hk τ ⟨hD, hfr, har⟩
    rw [h5N] at hk
    have hr : ∀ y, y ∉ wr (idxB aU) → y ≠ cT → (τ.set cT k).reg y = σ5.reg y := fun y hy hyI => by
      simp only [St.set_reg, if_neg hyI]; exact hfr y hy hyI
    have hnot : ∀ y, y ∈ [sP, sM, sK] → y ∉ wr (idxB aU) := by
      intro y hy; simp at hy; rcases hy with rfl | rfl | rfl <;> simp [wr, idxB, unifC, unifB]
    refine ((idxB_step E ρw hρ m MM K aU σ.pos k (τ.set cT k) hmM (IInv_set E ρw _ _ _ _ _ _ τ _ _ (by decide) hD)
      (by rw [hr _ (hnot _ (by simp)) (by decide), h5P]) hbw
      (by rw [hr _ (hnot _ (by simp)) (by decide), h5M]) hmw
      (by rw [hr _ (hnot _ (by simp)) (by decide), h5K]) hKw (by simp) (by omega)
      (le_trans (Nat.mul_le_mul_left _ (by omega)) hNA)).frame).mono ?_
    rintro τ' c ⟨⟨hc, hD', har'⟩, hfr'⟩
    refine ⟨hc, hD', fun y hy hyI => by rw [hfr' y hy]; exact hr y hy hyI, fun b hb => by
      rw [har' b hb]; simp only [St.set_arr]; exact har b hb⟩
  · intro τ c' hc' ⟨⟨hpos, hF', harr⟩, _, har⟩
    simp only [h5N] at hc' hpos hF' harr ⊢
    have e1 : N * (23 * K + 40 + 3) = N * (23 * K + 43) := by ring
    refine ⟨by simp only [ecost, cc_one]; omega, by simp only [St.set_pos]; rw [hpos], ?_, ?_, ?_⟩
    · simp only [St.set_reg, show cFl ≠ cT from by decide, if_false, hF']
    · intro l hl i hi; simp only [St.set_arr]; exact harr l hl i hi
    · intro b hb; simp only [St.set_arr]; rw [har b hb, h5arr]

end

end SS.Fast.Impl.HL
