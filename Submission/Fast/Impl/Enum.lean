import Submission.Fast.Impl.Match
import Submission.Fast.Impl.PrelimMath

/-!
# Enumerating the distinct subset sums of one side

The list `enumL a sel i` lives in array `aS` (with the sentinel `M` after it) and its length in `eL`. For each
index `i < n` whose indicator `ag[i]` marks it as on this side, merge the list with itself shifted by `a i`
(into `aT`) and copy back. Once the length passes `cap` the loop stops growing the list (`frozen`): the final
list is then longer than `cap` too.
-/

namespace SS.Fast.Impl

scoped notation "eI" => (131 : ℕ)
scoped notation "eN" => (132 : ℕ)
scoped notation "eL" => (133 : ℕ)
scoped notation "eCap" => (134 : ℕ)
scoped notation "eM" => (135 : ℕ)
scoped notation "eG" => (136 : ℕ)
scoped notation "cI" => (137 : ℕ)
scoped notation "cX" => (138 : ℕ)

def copyBody (aS aT : ℕ) : Stmt := .seq (.ld cX aT cI) (.seq (.st aS cI cX) (inc cI))

theorem getElem_outL (aT K : ℕ) (σ : St) (L : List ℕ) (h : outL aT K σ = L) (k : ℕ) (hk : k < K) :
    σ.arr aT k = L[k]'(by rw [← h]; simp [outL]; exact hk) := by
  subst h; simp [outL]

theorem length_outL (aT K : ℕ) (σ : St) : (outL aT K σ).length = K := by simp [outL]

theorem enumL_add_le (a : ℕ → ℕ) (sel : ℕ → Bool) (n i x : ℕ) (hi : i < n) (hx : x ∈ enumL a sel i) :
    x + a i ≤ ∑ j ∈ Finset.range n, a j := by
  obtain ⟨I, hI, rfl⟩ := (mem_enumL a sel i x).1 hx
  have hIi : I ⊆ Finset.range i := hI.trans (Finset.filter_subset _ _)
  have hni : i ∉ I := fun h => by simpa using hIi h
  rw [add_comm, ← Finset.sum_insert hni]
  exact Finset.sum_le_sum_of_subset (Finset.insert_subset (by simpa using hi)
    (hIi.trans (Finset.range_mono hi.le)))

section
variable (E : Env)

theorem copy_loop (aS aT K : ℕ) (hST : aS ≠ aT) (hKw : K + 1 < 2 ^ E.w) (hA : E.A * (K + 1) ≤ 2 ^ (E.w - 1)) :
    ∀ (r : ℕ) (σ : St), σ.reg 1 = 1 → σ.reg mK = K → σ.reg cI ≤ K → K - σ.reg cI ≤ r →
      ∃ σ', Ok E (.loop cI mK (copyBody aS aT)) σ σ' (9 * r + 2) ∧ σ'.pos = σ.pos ∧
        (∀ k, σ.reg cI ≤ k → k < K → σ'.arr aS k = σ.arr aT k) ∧
        (∀ k, k < σ.reg cI → σ'.arr aS k = σ.arr aS k) ∧
        (∀ b, b ≠ aS → σ'.arr b = σ.arr b) ∧ Frame' [cI, cX] σ σ'
  | r, σ, h1, hK, hc, hr => by
    by_cases hd : σ.reg cI < K
    · set c := σ.reg cI with hcc
      clear_value c
      set σ1 := ((σ.set cX (σ.arr aT c)).setA aS c (σ.arr aT c)).set cI (c + 1) with hσ1
      set σa := σ.set cX (σ.arr aT c) with hσa
      set σb := σa.setA aS c (σ.arr aT c) with hσb
      have la : Ok E (.ld cX aT cI) σ σa 3 :=
        Ok.congr (Ok.ld cX aT cI σ (le_trans (Nat.mul_le_mul_left _ (by omega)) hA)) (by rw [← hcc])
      have lb : Ok E (.st aS cI cX) σa σb 3 := by
        have hreg : σa.reg cI = c := by simp [hσa, ← hcc]
        refine Ok.congr (Ok.st aS cI cX σa (by rw [hreg]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hA)) ?_
        simp [hσb, hσa, ← hcc]
      have hb : Ok E (copyBody aS aT) σ σ1 7 := by
        unfold copyBody
        refine Ok.mono (Ok.seq la (Ok.seq lb (Ok.op' E ?_))) (by omega)
        simp [hσ1, hσb, hσa, ← hcc, h1, opv_add (show c + 1 < 2 ^ E.w by omega)]
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨σ', h', hp', hA1, hA2, hA3, hf'⟩ := copy_loop aS aT K hST hKw hA r' σ1 (by simp [hσ1, hσb, hσa, h1])
        (by simp [hσ1, hσb, hσa, hK]) (by simp [hσ1, hσb, hσa]; omega) (by simp [hσ1, hσb, hσa]; omega)
      refine ⟨σ', Ok.mono (Ok.loop_step (by rw [hK, ← hcc]; exact hd) hb h') (by omega), by rw [hp']; simp [hσ1, hσb, hσa],
        fun k hk1 hk2 => ?_, fun k hk => ?_, fun b hb => ?_, fun x hx => ?_⟩
      · rcases eq_or_lt_of_le hk1 with rfl | hk1
        · rw [hA2 _ (by simp [hσ1, hσb, hσa])]; simp [hσ1, hσb, hσa]
        · rw [hA1 k (by simp [hσ1, hσb, hσa]; omega) hk2]; simp [hσ1, hσb, hσa, hST.symm]
      · rw [hA2 k (by simp [hσ1, hσb, hσa]; omega)]; simp [hσ1, hσb, hσa]; omega
      · rw [hA3 b hb]; funext k; simp [hσ1, hσb, hσa, hb]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [hf' x (by simp [hx.1, hx.2])]; simp [hσ1, hσb, hσa, hx.1, hx.2]
    · exact ⟨σ, Ok.mono (Ok.loop_exit (by rw [hK]; exact hd)) (by omega), rfl, fun k h1 h2 => by omega,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  termination_by r => r

def growCode (aIn aS aT : ℕ) : Stmt :=
  .seq (.ld mC aIn eI) (.seq (clr mI) (.seq (clr mJ) (.seq (clr mK) (.seq (clr mS) (.seq (.op .add mL2 eL eL)
    (.seq (.loop mS mL2 (mergeBody aS aT)) (.seq (clr cI) (.seq (.loop cI mK (copyBody aS aT))
      (.seq (.st aS mK eM) (mov eL mK))))))))))

def growR : List ℕ := [mC, mI, mJ, mK, mS, mL2, mX, mY, cI, cX, eL]

/-- The list `L` sits in `aS`, followed by `M`, with its length in `eL`. -/
def Holds (aS M : ℕ) (L : List ℕ) (σ : St) : Prop :=
  (∀ k (h : k < L.length), σ.arr aS k = L[k]) ∧ σ.arr aS L.length = M ∧ σ.reg eL = L.length

theorem grow_code (aIn aS aT M c : ℕ) (L : List ℕ) (hST : aS ≠ aT)
    (hAM : ∀ x ∈ L, x + c < M) (hMw : M + c < 2 ^ E.w) (hLw : 2 * L.length + 2 < 2 ^ E.w)
    (hAw : E.A * (2 * L.length + 2) ≤ 2 ^ (E.w - 1))
    (σ : St) (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hM : σ.reg eM = M) (hIw : E.A * (σ.reg eI + 1) ≤ 2 ^ (E.w - 1))
    (hc : σ.arr aIn (σ.reg eI) = c) (hH : Holds aS M L σ) :
    ∃ σ', Ok E (growCode aIn aS aT) σ σ' (58 * L.length + 17) ∧ σ'.pos = σ.pos ∧
      Holds aS M (mergeD L (L.map (· + c))) σ' ∧ (∀ b, b ≠ aS → b ≠ aT → σ'.arr b = σ.arr b) ∧
      Frame' growR σ σ' := by
  obtain ⟨hHa, hHs, hHl⟩ := hH
  set n := L.length with hn
  set σ1 := σ.set mC c with hσ1
  set σ2 := σ1.set mI 0 with hσ2
  set σ3 := σ2.set mJ 0 with hσ3
  set σ4 := σ3.set mK 0 with hσ4
  set σ5 := σ4.set mS 0 with hσ5
  set σ6 := σ5.set mL2 (n + n) with hσ6
  have g6 : ∀ y, y ≠ mC → y ≠ mI → y ≠ mJ → y ≠ mK → y ≠ mS → y ≠ mL2 → σ6.reg y = σ.reg y :=
    fun y a b c d e f => by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1, a, b, c, d, e, f]
  have r5 : σ5.reg eL = n ∧ σ4.reg 0 = 0 ∧ σ3.reg 0 = 0 ∧ σ2.reg 0 = 0 ∧ σ1.reg 0 = 0 := by
    simp [hσ5, hσ4, hσ3, hσ2, hσ1, h0, hHl]
  have hinv : MInv aS aT n M c L σ6 := ⟨by rw [g6 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), h0], by rw [g6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1],
    rfl, fun t ht => by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1]; exact hHa t ht, by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1]; exact hHs, by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1],
    by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1]; omega, by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1], by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1], by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1], by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1], by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1, outL]⟩
  obtain ⟨σ7, hm, hp7, ho7, hk7, ha7, hf7⟩ := merge_loop E aS aT n M c L hST hAM hMw hLw hAw (2 * n) σ6 hinv
    (by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1])
  set K := σ7.reg mK with hK
  have hlen : (mergeD L (L.map (· + c))).length = K := by rw [← ho7, length_outL]
  set σ8 := σ7.set cI 0 with hσ8
  have r7 : ∀ y, y ∉ [mI, mJ, mK, mX, mY, mS] → σ7.reg y = σ6.reg y := hf7
  have r71 : σ7.reg 1 = 1 := by
    rw [r7 1 (by decide), g6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1]
  have r70 : σ7.reg 0 = 0 := by
    rw [r7 0 (by decide), g6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0]
  obtain ⟨σ9, hcp, hp9, hA1, -, hA3, hf9⟩ := copy_loop E aS aT K hST (by omega)
    (le_trans (Nat.mul_le_mul_left _ (by omega)) hAw) K σ8 (by simp [hσ8, r71]) (by simp [hσ8, hK])
    (by simp [hσ8]) (by simp [hσ8])
  have r9 : ∀ y, y ≠ cI → y ≠ cX → σ9.reg y = σ7.reg y := fun y a b => by
    rw [hf9 y (by simp [a, b])]; simp [hσ8, a]
  have r9K : σ9.reg mK = K := by rw [r9 mK (by decide) (by decide)]
  have r9M : σ9.reg eM = M := by
    rw [r9 eM (by decide) (by decide), r7 eM (by decide),
      g6 eM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hM]
  set σ10 := σ9.setA aS K M with hσ10
  set σ11 := σ10.set eL K with hσ11
  have t8 : Ok E (clr cI) σ7 σ8 1 :=
    Ok.op' E (o := .add) (i := cI) (j := 0) (k := 0) (by simp [hσ8, r70, opv_add (show 0 + 0 < 2 ^ E.w by omega)])
  have t10 : Ok E (.st aS mK eM) σ9 σ10 3 :=
    Ok.congr (Ok.st aS mK eM σ9 (by rw [r9K]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAw))
      (by rw [r9K, r9M])
  have t11 : Ok E (mov eL mK) σ10 σ11 1 :=
    Ok.op' E (o := .add) (i := eL) (j := mK) (k := 0) (by
      simp [hσ11, hσ10, r9K, r9 0 (by decide) (by decide), r70, opv_add (show K + 0 < 2 ^ E.w by omega)])
  have tail := Ok.seq hm (Ok.seq t8 (Ok.seq hcp (Ok.seq t10 t11)))
  have hall : Ok E (growCode aIn aS aT) σ σ11 (58 * n + 17) := by
    unfold growCode
    refine Ok.mono (Ok.seq (Ok.congr (Ok.ld mC aIn eI σ hIw) (by rw [hc]))
      (Ok.seq (Ok.op' E (σ' := σ2) (by rw [r5.2.2.2.2, opv_add (show 0 + 0 < 2 ^ E.w by omega)]))
      (Ok.seq (Ok.op' E (σ' := σ3) (by rw [r5.2.2.2.1, opv_add (show 0 + 0 < 2 ^ E.w by omega)]))
      (Ok.seq (Ok.op' E (σ' := σ4) (by rw [r5.2.2.1, opv_add (show 0 + 0 < 2 ^ E.w by omega)]))
      (Ok.seq (Ok.op' E (σ' := σ5) (by rw [r5.2.1, opv_add (show 0 + 0 < 2 ^ E.w by omega)]))
      (Ok.seq (Ok.op' E (σ' := σ6) (by rw [r5.1, opv_add (show n + n < 2 ^ E.w by omega)])) tail)))))) (by omega)
  refine ⟨σ11, hall, by simp [hσ11, hσ10, hp9, hσ8, hp7, hσ6, hσ5, hσ4, hσ3, hσ2, hσ1], ⟨fun k hk' => ?_, ?_, ?_⟩,
    fun b hb1 hb2 => ?_, fun y hy => ?_⟩
  · have hk : k < K := hlen ▸ hk'
    simp only [hσ11, St.set_arr, hσ10, St.setA_arr, Nat.ne_of_lt hk, and_false, if_false]
    rw [hA1 k (by simp [hσ8]) hk]
    simp only [hσ8, St.set_arr]
    exact getElem_outL aT K σ7 _ ho7 k hk
  · rw [hlen]; simp [hσ11, hσ10]
  · simp [hσ11, hlen]
  · funext k
    have e1 : σ11.arr b k = σ9.arr b k := by simp [hσ11, hσ10, hb1]
    rw [e1, hA3 b hb1]
    simp only [hσ8, St.set_arr]
    rw [ha7 b hb2]; simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1]
  · simp only [growR, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hy
    simp only [hσ11, St.set_reg, a11, if_false, hσ10, St.setA_reg]
    rw [r9 y a9 a10, r7 y (by simp [a2, a3, a4, a7, a8, a5]), g6 y a1 a2 a3 a4 a5 a6]

def selIf : Bool → Stmt → Stmt
  | false, g => .ite eG 1 g .skip
  | true, g => .ite eG 1 .skip g

theorem selIf_true (sd : Bool) {G : Stmt} {σ σ' : St} {C : ℕ} (h1 : σ.reg 1 = 1)
    (hs : (decide (σ.reg eG < 1) != sd) = true) (h : Ok E G σ σ' C) : Ok E (selIf sd G) σ σ' (C + 2) := by
  cases sd <;> simp at hs <;> unfold selIf
  · exact Ok.iteT (by rw [h1]; omega) h
  · exact Ok.iteF (by rw [h1]; omega) h

theorem selIf_false (sd : Bool) {G : Stmt} {σ : St} (h1 : σ.reg 1 = 1)
    (hs : (decide (σ.reg eG < 1) != sd) = false) : Ok E (selIf sd G) σ σ 2 := by
  cases sd <;> simp at hs <;> unfold selIf
  · exact Ok.iteF (by rw [h1]; omega) (Ok.skip (E := E) _)
  · exact Ok.iteT (by rw [h1]; omega) (Ok.skip (E := E) _)

def enumBody (sd : Bool) (aIn ag aS aT : ℕ) : Stmt :=
  .seq (.ld eG ag eI) (.seq (.ite eCap eL .skip (selIf sd (growCode aIn aS aT))) (inc eI))

def enumR : List ℕ := [eG, eI, mC, mI, mJ, mK, mS, mL2, mX, mY, cI, cX, eL]

structure EInv (aIn ag aS n cap M : ℕ) (sd : Bool) (a : ℕ → ℕ) (sel : ℕ → Bool) (i : ℕ) (σ : St) : Prop where
  r0 : σ.reg 0 = 0
  r1 : σ.reg 1 = 1
  rN : σ.reg eN = n
  rCap : σ.reg eCap = cap
  rM : σ.reg eM = M
  rI : σ.reg eI = i
  iN : i ≤ n
  inA : ∀ j < n, σ.arr aIn j = a j
  selOK : ∀ j < n, sel j = (decide (σ.arr ag j < 1) != sd)
  st : Holds aS M (enumL a sel i) σ ∨ (cap < σ.reg eL ∧ cap < (enumL a sel n).length)

theorem enum_step (aIn ag aS aT n cap M : ℕ) (sd : Bool) (a : ℕ → ℕ) (sel : ℕ → Bool)
    (hST : aS ≠ aT) (hgS : ag ≠ aS) (hgT : ag ≠ aT) (hIS : aIn ≠ aS) (hIT : aIn ≠ aT)
    (hTM : ∑ j ∈ Finset.range n, a j < M) (hMw : 2 * M < 2 ^ E.w) (hcw : 2 * cap + 2 < 2 ^ E.w)
    (hcA : E.A * (2 * cap + 2) ≤ 2 ^ (E.w - 1)) (hnA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (hnw : n + 1 < 2 ^ E.w)
    (i : ℕ) (hi : i < n) (σ : St) (h : EInv aIn ag aS n cap M sd a sel i σ) :
    ∃ σ', Ok E (enumBody sd aIn ag aS aT) σ σ' (58 * cap + 25) ∧ σ'.pos = σ.pos ∧
      EInv aIn ag aS n cap M sd a sel (i + 1) σ' ∧ (∀ b, b ≠ aS → b ≠ aT → σ'.arr b = σ.arr b) ∧
      Frame' enumR σ σ' := by
  set g := σ.arr ag i with hg
  set σ1 := σ.set eG g with hσ1
  have l1 : Ok E (.ld eG ag eI) σ σ1 3 :=
    Ok.congr (Ok.ld eG ag eI σ (by rw [h.rI]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hnA))
      (by rw [h.rI])
  have e1 : σ1.reg eL = σ.reg eL := by simp [hσ1]
  have e1c : σ1.reg eCap = cap := by simp [hσ1, h.rCap]
  have e11 : σ1.reg 1 = 1 := by simp [hσ1, h.r1]
  have e1g : σ1.reg eG = g := by simp [hσ1]
  -- the rest: some `σ2` with the list for `i + 1`, then `inc eI`
  have key : ∃ σ2 C, C ≤ 58 * cap + 21 ∧ Ok E (.ite eCap eL .skip (selIf sd (growCode aIn aS aT))) σ1 σ2 C ∧
      σ2.pos = σ.pos ∧ (Holds aS M (enumL a sel (i + 1)) σ2 ∨ (cap < σ2.reg eL ∧ cap < (enumL a sel n).length)) ∧
      (∀ b, b ≠ aS → b ≠ aT → σ2.arr b = σ.arr b) ∧ (∀ y, y ∉ enumR → σ2.reg y = σ.reg y) ∧
      σ2.reg eI = i := by
    by_cases hfz : cap < σ.reg eL
    · refine ⟨σ1, 2, by omega, Ok.mono (Ok.iteT (by rw [e1c, e1]; exact hfz) (Ok.skip (E := E) _)) le_rfl,
        by simp [hσ1], Or.inr ⟨by rw [e1]; exact hfz, ?_⟩, fun b _ _ => by simp [hσ1],
        fun y hy => by simp [hσ1]; intro e; simp [e, enumR] at hy, by simp [hσ1, h.rI]⟩
      rcases h.st with ⟨-, -, hl⟩ | ⟨-, hc⟩
      · rw [hl] at hfz; exact lt_of_lt_of_le hfz (enumL_length_mono a sel hi.le)
      · exact hc
    · have hH : Holds aS M (enumL a sel i) σ := by
        rcases h.st with hH | ⟨hc, -⟩
        · exact hH
        · exact absurd hc hfz
      have hlen : (enumL a sel i).length ≤ cap := by rw [← hH.2.2]; omega
      have hH1 : Holds aS M (enumL a sel i) σ1 := ⟨fun k hk => by simp [hσ1]; exact hH.1 k hk,
        by simp [hσ1]; exact hH.2.1, by rw [e1]; exact hH.2.2⟩
      by_cases hs : sel i = true
      · have hs' : (decide (σ1.reg eG < 1) != sd) = true := by rw [e1g, hg, ← h.selOK i hi]; exact hs
        have hc : σ1.arr aIn (σ1.reg eI) = a i := by simp [hσ1, h.rI]; exact h.inA i hi
        have hai : a i ≤ ∑ j ∈ Finset.range n, a j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
        obtain ⟨σ2, hgr, hp2, hH2, ha2, hf2⟩ := grow_code E aIn aS aT M (a i) (enumL a sel i) hST
          (fun x hx => by have := enumL_add_le a sel n i x hi hx; omega) (by omega) (by omega)
          (le_trans (Nat.mul_le_mul_left _ (by omega)) hcA) σ1 (by simp [hσ1, h.r0]) e11
          (by simp [hσ1, h.rM]) (by simp [hσ1, h.rI]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hnA)
          hc hH1
        have hE : enumL a sel (i + 1) = mergeD (enumL a sel i) ((enumL a sel i).map (· + a i)) := by
          rw [enumL, if_pos hs]
        refine ⟨σ2, 58 * (enumL a sel i).length + 17 + 2 + 2, by omega,
          Ok.iteF (by rw [e1c, e1]; exact hfz) (selIf_true E sd e11 hs' hgr), by rw [hp2]; simp [hσ1],
          Or.inl (hE ▸ hH2), fun b hb1 hb2 => by rw [ha2 b hb1 hb2]; simp [hσ1], fun y hy => ?_, ?_⟩
        · have hy' : y ∉ growR := fun h' => hy (by simp [growR, enumR] at h' ⊢; omega)
          rw [hf2 y hy']; simp [hσ1]; intro e; simp [e, enumR] at hy
        · rw [hf2 eI (by decide)]; simp [hσ1, h.rI]
      · have hs' : (decide (σ1.reg eG < 1) != sd) = false := by
          rw [e1g, hg, ← h.selOK i hi]; simpa using hs
        have hE : enumL a sel (i + 1) = enumL a sel i := by rw [enumL, if_neg hs]
        refine ⟨σ1, 2 + 2, by omega, Ok.iteF (by rw [e1c, e1]; exact hfz) (selIf_false E sd e11 hs'),
          by simp [hσ1], Or.inl (hE ▸ hH1), fun b _ _ => by simp [hσ1],
          fun y hy => by simp [hσ1]; intro e; simp [e, enumR] at hy, by simp [hσ1, h.rI]⟩
  obtain ⟨σ2, C, hC, h2, hp2, hst2, ha2, hf2, hI2⟩ := key
  have e21 : σ2.reg 1 = 1 := by rw [hf2 1 (by decide), h.r1]
  set σ3 := σ2.set eI (i + 1) with hσ3
  refine ⟨σ3, ?_, by simp [hσ3, hp2], ?_, fun b hb1 hb2 => by simp [hσ3, ha2 b hb1 hb2], fun y hy => ?_⟩
  · unfold enumBody
    exact Ok.mono (Ok.seq l1 (Ok.seq h2 (Ok.op' E (by simp [hσ3, hI2, e21, opv_add (show i + 1 < 2 ^ E.w by omega)]))))
      (by omega)
  · have g3 : ∀ y, y ∉ enumR → σ3.reg y = σ.reg y := fun y hy => by
      simp [hσ3]; rw [if_neg (fun e => by simp [e, enumR] at hy)]; exact hf2 y hy
    refine ⟨by rw [g3 0 (by decide), h.r0], by rw [g3 1 (by decide), h.r1], by rw [g3 eN (by decide), h.rN],
      by rw [g3 eCap (by decide), h.rCap], by rw [g3 eM (by decide), h.rM], by simp [hσ3], by omega,
      fun j hj => by simp [hσ3, ha2 aIn hIS hIT]; exact h.inA j hj,
      fun j hj => by simp only [hσ3, St.set_arr, ha2 ag hgS hgT]; exact h.selOK j hj, ?_⟩
    rcases hst2 with hH | ⟨hc, hn'⟩
    · exact Or.inl ⟨fun k hk => by simp [hσ3]; exact hH.1 k hk, by simp [hσ3]; exact hH.2.1,
        by simp [hσ3]; exact hH.2.2⟩
    · exact Or.inr ⟨by simp [hσ3]; exact hc, hn'⟩
  · simp [hσ3]; rw [if_neg (fun e => by simp [e, enumR] at hy)]; exact hf2 y hy

theorem enum_loop (aIn ag aS aT n cap M : ℕ) (sd : Bool) (a : ℕ → ℕ) (sel : ℕ → Bool)
    (hST : aS ≠ aT) (hgS : ag ≠ aS) (hgT : ag ≠ aT) (hIS : aIn ≠ aS) (hIT : aIn ≠ aT)
    (hTM : ∑ j ∈ Finset.range n, a j < M) (hMw : 2 * M < 2 ^ E.w) (hcw : 2 * cap + 2 < 2 ^ E.w)
    (hcA : E.A * (2 * cap + 2) ≤ 2 ^ (E.w - 1)) (hnA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (hnw : n + 1 < 2 ^ E.w) :
    ∀ (r i : ℕ) (σ : St), EInv aIn ag aS n cap M sd a sel i σ → n - i ≤ r →
      ∃ σ', Ok E (.loop eI eN (enumBody sd aIn ag aS aT)) σ σ' ((58 * cap + 27) * r + 2) ∧ σ'.pos = σ.pos ∧
        EInv aIn ag aS n cap M sd a sel n σ' ∧ (∀ b, b ≠ aS → b ≠ aT → σ'.arr b = σ.arr b) ∧
        Frame' enumR σ σ'
  | r, i, σ, h, hr => by
    by_cases hi : i < n
    · obtain ⟨σ1, hb, hp, h1, ha, hf⟩ := enum_step E aIn ag aS aT n cap M sd a sel hST hgS hgT hIS hIT hTM hMw
        hcw hcA hnA hnw i hi σ h
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨σ', h', hp', h1', ha', hf'⟩ := enum_loop aIn ag aS aT n cap M sd a sel hST hgS hgT hIS hIT hTM hMw
        hcw hcA hnA hnw r' (i + 1) σ1 h1 (by omega)
      refine ⟨σ', Ok.mono (Ok.loop_step (by rw [h.rI, h.rN]; exact hi) hb h') ?_, by rw [hp', hp], h1',
        fun b hb1 hb2 => by rw [ha' b hb1 hb2, ha b hb1 hb2], fun y hy => by rw [hf' y hy, hf y hy]⟩
      rw [Nat.mul_succ]; omega
    · have hin : i = n := by have := h.iN; omega
      subst hin
      exact ⟨σ, Ok.mono (Ok.loop_exit (by rw [h.rI, h.rN]; omega)) (by omega), rfl, h, fun _ _ _ => rfl,
        fun _ _ => rfl⟩
  termination_by r => r

def enumCode (sd : Bool) (aIn ag aS aT : ℕ) : Stmt :=
  .seq (clr eI) (.seq (.st aS 0 0) (.seq (.st aS 1 eM) (.seq (mov eL 1) (.loop eI eN (enumBody sd aIn ag aS aT)))))

theorem enum_code (aIn ag aS aT n cap M : ℕ) (sd : Bool) (a : ℕ → ℕ) (sel : ℕ → Bool)
    (hST : aS ≠ aT) (hgS : ag ≠ aS) (hgT : ag ≠ aT) (hIS : aIn ≠ aS) (hIT : aIn ≠ aT)
    (hTM : ∑ j ∈ Finset.range n, a j < M) (hMw : 2 * M < 2 ^ E.w) (hcw : 2 * cap + 2 < 2 ^ E.w)
    (hcA : E.A * (2 * cap + 2) ≤ 2 ^ (E.w - 1)) (hnA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (hnw : n + 1 < 2 ^ E.w)
    (σ : St) (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hN : σ.reg eN = n) (hCap : σ.reg eCap = cap)
    (hM : σ.reg eM = M) (hin : ∀ j < n, σ.arr aIn j = a j)
    (hsel : ∀ j < n, sel j = (decide (σ.arr ag j < 1) != sd)) :
    ∃ σ', Ok E (enumCode sd aIn ag aS aT) σ σ' ((58 * cap + 27) * n + 10) ∧ σ'.pos = σ.pos ∧
      EInv aIn ag aS n cap M sd a sel n σ' ∧ (∀ b, b ≠ aS → b ≠ aT → σ'.arr b = σ.arr b) ∧
      Frame' enumR σ σ' := by
  set σ1 := σ.set eI 0 with hσ1
  set σ2 := σ1.setA aS 0 0 with hσ2
  set σ3 := σ2.setA aS 1 M with hσ3
  set σ4 := σ3.set eL 1 with hσ4
  have hA1 : E.A * (0 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hcA
  have hA2 : E.A * (1 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hcA
  have hinv : EInv aIn ag aS n cap M sd a sel 0 σ4 := by
    refine ⟨by simp [hσ4, hσ3, hσ2, hσ1, h0], by simp [hσ4, hσ3, hσ2, hσ1, h1], by simp [hσ4, hσ3, hσ2, hσ1, hN],
      by simp [hσ4, hσ3, hσ2, hσ1, hCap], by simp [hσ4, hσ3, hσ2, hσ1, hM], by simp [hσ4, hσ3, hσ2, hσ1],
      Nat.zero_le _, fun j hj => by simp [hσ4, hσ3, hσ2, hσ1, hIS]; exact hin j hj,
      fun j hj => by
        have e : σ4.arr ag = σ.arr ag := by funext k; simp [hσ4, hσ3, hσ2, hσ1, hgS]
        rw [e]; exact hsel j hj, Or.inl ⟨fun k hk => ?_, ?_, ?_⟩⟩
    · simp [enumL] at hk; subst hk; simp [hσ4, hσ3, hσ2, hσ1, enumL]
    · simp [hσ4, hσ3, hσ2, hσ1, enumL]
    · simp [hσ4, enumL]
  obtain ⟨σ', hl, hp, hI, ha, hf⟩ := enum_loop E aIn ag aS aT n cap M sd a sel hST hgS hgT hIS hIT hTM hMw hcw hcA
    hnA hnw n 0 σ4 hinv (by omega)
  refine ⟨σ', ?_, by rw [hp]; simp [hσ4, hσ3, hσ2, hσ1], hI, fun b hb1 hb2 => by
    rw [ha b hb1 hb2]; funext k; simp [hσ4, hσ3, hσ2, hσ1, hb1], fun y hy => ?_⟩
  · unfold enumCode
    refine Ok.mono (Ok.seq (Ok.op' E (o := .add) (i := eI) (j := 0) (k := 0) (σ' := σ1)
      (by simp [hσ1, h0, opv_add (show 0 + 0 < 2 ^ E.w by omega)]))
      (Ok.seq (Ok.congr (σ₂ := σ2) (Ok.st aS 0 0 σ1 (by simp [hσ1, h0]; simpa using hA1)) (by simp [hσ2, hσ1, h0]))
      (Ok.seq (Ok.congr (σ₂ := σ3) (Ok.st aS 1 eM σ2 (by simp [hσ2, hσ1, h1]; exact hA2)) (by simp [hσ3, hσ2, hσ1, h1, hM]))
      (Ok.seq (Ok.op' E (o := .add) (i := eL) (j := 1) (k := 0) (σ' := σ4)
        (by simp [hσ4, hσ3, hσ2, hσ1, h0, h1, opv_add (show 1 + 0 < 2 ^ E.w by omega)])) hl)))) ?_
    rw [Nat.mul_comm]; omega
  · rw [hf y hy]
    have a : y ≠ eI := by rintro rfl; simp [enumR] at hy
    have b : y ≠ eL := by rintro rfl; simp [enumR] at hy
    simp [hσ4, hσ3, hσ2, hσ1, a, b]

end

end SS.Fast.Impl
