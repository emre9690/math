import Submission.Fast.HL.AlFastSide

/-!
# Fast alias output: one whole side

`keyC` writes the keys `rz(UB[j]) * Q + j` of the first half into `yaKey`; `sideC` splits the side's
index list, enumerates both halves, sorts the keys and runs the join loop `sLoop`.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

def rzF (w p off ub : ℕ) : ℕ := (ub + off) % 2 ^ w % p

def kBody : Cm :=
  .sto yaKey (.r yI) (.bin .add (.bin .mul (.bin .rem (.bin .add (.ld yaUB (.r yI)) (.r eOff)) (.r yP)) (.r yQ))
    (.r yI))

def keyC : Cm := .rep yI yQ kBody

section
variable {E : Env}

theorem keyC_den (τ : St) (UB : List ℕ) (p off Q : ℕ) (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hUB : ArrL yaUB UB τ) (hQ : τ.reg yQ = Q) (hQl : UB.length = Q) (hP : τ.reg yP = p) (hp : 0 < p)
    (hOf : τ.reg eOff = off) (hoffw : off < 2 ^ E.w) (hpw : p < 2 ^ E.w) (hpQ : (p + 1) * Q < 2 ^ E.w)
    (hAQ : E.A * (Q + 1) ≤ 2 ^ (E.w - 1)) (hUw : ∀ x ∈ UB, x < 2 ^ E.w) :
    ∃ τ' c, den E keyC τ = (.ok τ', c) ∧ c ≤ Q * 32 + 3 ∧
      ArrL yaKey (keyL Q (fun j => rzF E.w p off (gD UB j)) Q) τ' ∧
      (∀ y, y ≠ yI → τ'.reg y = τ.reg y) ∧ (∀ a, a ≠ yaKey → τ'.arr a = τ.arr a) ∧ τ'.pos = τ.pos := by
  have hQw : Q < 2 ^ E.w := lt_of_A hA1 hw hAQ
  obtain ⟨τ', c', hr, hc, hI⟩ := rep_inv (E := E) (s := kBody) (c := yI) (n := yQ) (σ := τ)
    (by rw [hQ]; exact hQw) 29
    (fun j τ1 => (∀ i < j, τ1.arr yaKey i = rzF E.w p off (gD UB i) * Q + i) ∧ (∀ y, y ≠ yI → τ1.reg y = τ.reg y) ∧
      (∀ a, a ≠ yaKey → τ1.arr a = τ.arr a) ∧ τ1.pos = τ.pos)
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    (fun j hj τ1 hI => by
      rw [hQ] at hj
      obtain ⟨i1, i2, i3, i4⟩ := hI
      set τ2 := τ1.set yI j
      have r2 : ∀ y, y ≠ yI → τ2.reg y = τ.reg y := fun y hy => by simp [τ2, hy, i2 y hy]
      have hvI : ev E τ2 (.r yI) = j := ev_r' (by simp [τ2]) (by omega)
      have hjl : j < UB.length := by omega
      have hub : UB[j] < 2 ^ E.w := hUw _ (List.getElem_mem _)
      have hvL : ev E τ2 (.ld yaUB (.r yI)) = UB[j] := by
        rw [ev_ld hvI]; simp only [τ2, St.set_arr]; rw [i3 _ (by decide), hUB j hjl]
      have hv1 : ev E τ2 (.bin .add (.ld yaUB (.r yI)) (.r eOff)) = (UB[j] + off) % 2 ^ E.w := by
        rw [show ev E τ2 (.bin .add (.ld yaUB (.r yI)) (.r eOff)) =
          opv E.w .add (ev E τ2 (.ld yaUB (.r yI))) (ev E τ2 (.r eOff)) from rfl, hvL,
          ev_r' (by rw [r2 _ (by decide), hOf]) hoffw]; rfl
      have hv2 : ev E τ2 (.bin .rem (.bin .add (.ld yaUB (.r yI)) (.r eOff)) (.r yP)) = rzF E.w p off UB[j] :=
        ev_rem hv1 (ev_r' (by rw [r2 _ (by decide), hP]) hpw)
      have hrz : rzF E.w p off UB[j] < p := Nat.mod_lt _ hp
      have hkey : rzF E.w p off UB[j] * Q + j < 2 ^ E.w := by
        have : rzF E.w p off UB[j] * Q + j ≤ (p + 1) * Q := by nlinarith
        omega
      have hv3 : ev E τ2 (.bin .mul (.bin .rem (.bin .add (.ld yaUB (.r yI)) (.r eOff)) (.r yP)) (.r yQ)) =
          rzF E.w p off UB[j] * Q :=
        ev_mul hv2 (ev_r' (by rw [r2 _ (by decide), hQ]) hQw) (by omega)
      have hv4 : ev E τ2 (.bin .add (.bin .mul (.bin .rem (.bin .add (.ld yaUB (.r yI)) (.r eOff)) (.r yP)) (.r yQ))
          (.r yI)) = rzF E.w p off UB[j] * Q + j := ev_add hv3 hvI hkey
      have hAj : E.A * (j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAQ
      have hs4 : sf E τ2 (.bin .add (.bin .mul (.bin .rem (.bin .add (.ld yaUB (.r yI)) (.r eOff)) (.r yP)) (.r yQ))
          (.r yI)) = true := by
        simp only [sf, hvI, Bool.and_true, Bool.true_and, decide_eq_true_eq]; exact hAj
      have d := den_sto_eq (a := yaKey) (E := E) (σ := τ2) rfl hs4 hvI hv4 hAj
      refine ⟨_, _, d, by simp [ecost], ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp only [St.setA_arr]
        by_cases hij : i = j
        · subst hij; simp [gD_eq UB i hjl]
        · simp only [τ2, St.set_arr]; rw [if_neg (by omega)]; simp [hij, i1 i (by omega)]
      · intro y hy; simp only [St.setA_reg]; exact r2 y hy
      · intro a ha; funext k; simp only [St.setA_arr]; rw [if_neg (fun h => ha h.1)]; exact congrFun (i3 a ha) k
      · simp [τ2, i4])
  rw [hQ] at hr hc hI
  obtain ⟨i1, i2, i3, i4⟩ := hI
  refine ⟨τ'.set yI Q, c', hr, by omega, ?_, ?_, ?_, by simp [i4]⟩
  · intro i hi
    simp only [keyL, List.length_map, List.length_range] at hi
    simp only [keyL, List.getElem_map, List.getElem_range, St.set_arr]; exact i1 i hi
  · intro y hy; simp [hy, i2 y hy]
  · intro a ha; simp [i3 a ha]


end

/-- One enumeration into three arrays: masks of `G` with level `lv` (the residue test is trivial here). -/
def enQ (aG aX aB aC rL rOut : ℕ) (lv : Ex) : Cm :=
  .seq (asR amL rL) (.seq (.asg eLev lv) (.seq (.asg eCap1 (.bin .shl (.k 1) (.r amL)))
    (.seq (enC aG aX aB aC zaWb zaWc) (asR rOut eCnt))))

/-- The enumerated list of `enQ`. -/
def enL1 (gb : ℕ → ℤ) (Fm Mm n lev : ℕ) (G : List ℕ) : List ℕ := (subsL G).filter (enP gb Fm Mm n lev 1 ((0 : ℕ) : ℤ))

section
variable {E : Env}

theorem enL1_len (gb : ℕ → ℤ) (Fm Mm n lev : ℕ) (G : List ℕ) : (enL1 gb Fm Mm n lev G).length ≤ 2 ^ G.length :=
  len_subsL_filter G _

theorem enQ_den (aG aX aB aC rL rOut : ℕ) (lv : Ex) (G : List ℕ) (gb gc : ℕ → ℤ) (Fm Mm n lev W : ℕ) (σ : St)
    (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w) (hnw : n < E.w)
    (hGX : aG ≠ aX ∧ aG ≠ aB ∧ aG ≠ aC) (hBX : zaWb ≠ aX ∧ zaWb ≠ aB ∧ zaWb ≠ aC)
    (hCX : zaWc ≠ aX ∧ zaWc ≠ aB ∧ zaWc ≠ aC) (hXB : aX ≠ aB) (hXC : aX ≠ aC) (hBC : aB ≠ aC)
    (hrL : rL ≠ amL ∧ rL ≠ eLev ∧ rL ≠ eCap1) (hrO : rOut ∉ enW)
    (hL : σ.reg rL = G.length) (hGl : G.length ≤ n) (hG : ArrL aG G σ) (hGn : ∀ g ∈ G, g < n)
    (hlv : sf E (σ.set amL G.length) lv = true) (hlv2 : ev E (σ.set amL G.length) lv = lev) (hLw : lev < 2 ^ E.w)
    (hF : σ.reg awF = Fm) (hFw : Fm < 2 ^ E.w) (hM : σ.reg awM = Mm) (hMw : Mm < 2 ^ E.w)
    (hN : σ.reg awN = n) (hAN : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hBa : ∀ j < n, σ.arr zaWb j = zenc E.w (gb j)) (hCa : ∀ j < n, σ.arr zaWc j = zenc E.w (gc j))
    (hR : σ.reg eRho = 0) (hOf : σ.reg eOff = W) (hP : σ.reg atp = 1)
    (hWa : ∀ x, |wR gb Fm x n| ≤ W) (hWw : 2 * W < 2 ^ E.w)
    (hZ : E.A * (2 ^ G.length + 2) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E (enQ aG aX aB aC rL rOut lv) σ = (.ok τ, c) ∧
      c ≤ 2 ^ G.length * (30 * n + 63 * n + 73) + 40 + ecost lv ∧
      τ.reg rOut = (enL1 gb Fm Mm n lev G).length ∧ ArrL aX (enL1 gb Fm Mm n lev G) τ ∧
      ArrL aB ((enL1 gb Fm Mm n lev G).map fun x => zenc E.w (wR gb Fm x n)) τ ∧
      ArrL aC ((enL1 gb Fm Mm n lev G).map fun x => zenc E.w (wR gc Fm x n)) τ := by
  have hGw : G.length < E.w := by omega
  have hlw' : G.length < 2 ^ E.w := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hGw.le)
  have hZw : 2 ^ G.length + 1 < 2 ^ E.w := lt_of_A hA1 hw hZ
  have hNw : n < 2 ^ E.w := lt_of_A hA1 hw hAN
  have m1 : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have d1 := al_movr (E := E) σ amL rL (by rw [hL]; exact hlw')
  rw [hL] at d1
  set σ1 := σ.set amL G.length
  have d2 := den_asg_eq (E := E) (x := eLev) hlv hlv2 hLw
  set σ2 := σ1.set eLev lev
  have hv3 : ev E σ2 (.bin .shl (.k 1) (.r amL)) = 2 ^ G.length := by
    rw [ev_shl (ev_k m1) (ev_r' (by simp [σ2, σ1]) hlw') (by omega), one_mul]
  have d3 := den_asg_eq (E := E) (x := eCap1) (e := .bin .shl (.k 1) (.r amL)) (σ := σ2) rfl hv3 (by omega)
  set σ3 := σ2.set eCap1 (2 ^ G.length)
  have r3 : ∀ y, y ≠ amL → y ≠ eLev → y ≠ eCap1 → σ3.reg y = σ.reg y := fun y h1 h2 h3 => by
    simp [σ3, σ2, σ1, h1, h2, h3]
  obtain ⟨τe, ce, de, hce, eC, eA, -, -, -⟩ := enC_den (E := E) aG aX aB aC zaWb zaWc G gb gc Fm Mm n lev 1 0 W
    (2 ^ G.length) σ3 hw hnw.le hGX hBX hCX hXB hXC hBC (by simp [σ3, σ2, σ1]) hGw
    (le_trans (Nat.mul_le_mul_left _ (by omega)) hAN) (fun b hb => hG b hb) hGn
    (by rw [r3 _ (by decide) (by decide) (by decide), hF]) hFw (by rw [r3 _ (by decide) (by decide) (by decide), hM])
    hMw (by rw [r3 _ (by decide) (by decide) (by decide), hN]) hNw hAN hBa hCa (by simp [σ3, σ2]) hLw
    (by rw [r3 _ (by decide) (by decide) (by decide), hR]) (by omega)
    (by rw [r3 _ (by decide) (by decide) (by decide), hOf, one_mul])
    (by rw [r3 _ (by decide) (by decide) (by decide), hP]) (by norm_num) m1 hWa (by omega) (by simp [σ3]) (by omega)
    (le_trans (Nat.mul_le_mul_left _ (by omega)) hZ) hZw
  have hLl := enL1_len gb Fm Mm n lev G
  have d5 := al_movr (E := E) τe rOut eCnt (by rw [eC]; unfold enL1 at hLl; omega)
  refine ⟨τe.set rOut (τe.reg eCnt), _, by rw [enQ, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok de, d5],
    ?_, by simp [eC, enL1], ?_, ?_, ?_⟩
  · simp only [ecost, cc_one]
    have : 2 ^ G.length * (30 * G.length + 63 * n + 73) ≤ 2 ^ G.length * (30 * n + 63 * n + 73) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · intro i hi; simp only [St.set_arr]; exact (eA i hi (by unfold enL1 at hLl hi; omega)).1
  · intro i hi; simp only [List.length_map] at hi; simp only [St.set_arr, List.getElem_map]
    exact (eA i hi (by unfold enL1 at hLl hi; omega)).2.1
  · intro i hi; simp only [List.length_map] at hi; simp only [St.set_arr, List.getElem_map]
    exact (eA i hi (by unfold enL1 at hLl hi; omega)).2.2


end

/-- The result of the join loop. -/
def SlOut (aOX aOB aOC : ℕ) (w : ℕ) (S U UB UC V VB VC : List ℕ) (Q ρ p off cap : ℕ) (t : ℕ) (τ : St) : Prop :=
  if (EXL S U V VB Q w ρ p off t).length ≤ cap then
      τ.reg yCnt = (EXL S U V VB Q w ρ p off t).length ∧ ArrL aOX (EXL S U V VB Q w ρ p off t) τ ∧
      ArrL aOB (EVL S UB VB VB Q w ρ p off t) τ ∧ ArrL aOC (EVL S UC VB VC Q w ρ p off t) τ
    else τ.reg yCnt = cap + 1

theorem SlInv_out {aOX aOB aOC w : ℕ} {S U UB UC V VB VC : List ℕ} {Q ρ p off cap : ℕ} {σ0 : St} {t : ℕ} {τ : St}
    (h : SlInv aOX aOB aOC w S U UB UC V VB VC Q ρ p off cap σ0 t τ) :
    SlOut aOX aOB aOC w S U UB UC V VB VC Q ρ p off cap t τ := h.1

/-- One side: split, enumerate both halves, key and sort the first, join. -/
def sideC (aOX aOB aOC : ℕ) : Cm :=
  .seq (g3C yaGA yaGB) (.seq (.asg eRho (.k 0)) (.seq (.asg atp (.k 1)) (.seq (asR eOff zqW)
  (.seq (enQ yaGA yaUX yaUB yaUC fNA yQ (.k 0)) (.seq (enQ yaGB yaVX yaVB yaVC fNB yNV (.r yLev))
  (.seq (.asg eOff (.bin .mul (.r yP) (.r zqW))) (.seq keyC (.seq (asR oN yQ)
  (.seq (sortDD yaKey yaSrt) (.seq (.asg bS (.bin .add (.r fNA) (.k 1))) (.seq (asR bN oL)
  (sLoop aOX aOB aOC))))))))))))

section
variable {E : Env}

theorem sideC_den (aOX aOB aOC : ℕ) (gb gc : ℕ → ℤ) (Fm Mm n a1 b1 b2 lev ρ p W cap Z : ℕ) (σ : St)
    (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w) (hnw : n < E.w)
    (hN : σ.reg afN = n) (hM : σ.reg apM = Mm) (hMw : Mm < 2 ^ E.w)
    (h1 : σ.reg fA1 = a1) (h2 : σ.reg fB1 = b1) (h3 : σ.reg fB2 = b2) (hab : a1 ≤ b1) (hbb : b1 ≤ b2)
    (hbw : b2 < 2 ^ E.w)
    (hF : σ.reg awF = Fm) (hFw : Fm < 2 ^ E.w) (hMa : σ.reg awM = Mm) (hNa : σ.reg awN = n)
    (hAN : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hBa : ∀ j < n, σ.arr zaWb j = zenc E.w (gb j)) (hCa : ∀ j < n, σ.arr zaWc j = zenc E.w (gc j))
    (hW : σ.reg zqW = W) (hWa : ∀ x, |wR gb Fm x n| ≤ W) (hWw : (p + 1) * W < 2 ^ E.w)
    (hP : σ.reg yP = p) (hp : 0 < p) (hLv : σ.reg yLev = lev) (hlw : lev < 2 ^ E.w)
    (hR : σ.reg yRho = ρ) (hρp : ρ < p)
    (hzc : σ.reg zqCap = cap) (hcw : cap + 1 + Z < 2 ^ E.w) (hAc : E.A * (cap + 1) ≤ 2 ^ (E.w - 1))
    (hZ1 : 2 ^ (lsA Mm a1 b1 n).length ≤ Z) (hZ2 : 2 ^ (lsB Mm b1 b2 n).length ≤ Z)
    (hAZ : E.A * (4 * Z + 4) ≤ 2 ^ (E.w - 1)) (hpZ : (p + 1) * (Z + 1) < 2 ^ E.w)
    (hO : aOX ≠ aOB ∧ aOX ≠ aOC ∧ aOB ≠ aOC)
    (hOU : ∀ a ∈ [yaSrt, yaUX, yaUB, yaUC, yaVX, yaVB, yaVC], a ≠ aOX ∧ a ≠ aOB ∧ a ≠ aOC) :
    let U := enL1 gb Fm Mm n 0 (lsA Mm a1 b1 n)
    let V := enL1 gb Fm Mm n lev (lsB Mm b1 b2 n)
    let fb := fun x => zenc E.w (wR gb Fm x n)
    let fc := fun x => zenc E.w (wR gc Fm x n)
    ∃ τ c S, den E (sideC aOX aOB aOC) σ = (.ok τ, c) ∧ c ≤ Z * (700 * n + 800) + 48 * cap + 50 * n + 600 ∧
      S.Pairwise (· < ·) ∧ (∀ x, x ∈ S ↔ x ∈ keyL U.length (fun j => rzF E.w p (p * W) (gD (U.map fb) j)) U.length) ∧
      SlOut aOX aOB aOC E.w S U (U.map fb) (U.map fc) V (V.map fb) (V.map fc) U.length ρ p (p * W) cap V.length τ := by
  intro U V fb fc
  have hNw : n < 2 ^ E.w := lt_of_A hA1 hw hAN
  have hn1 : n + 1 < 2 ^ E.w := lt_of_le_of_lt (by omega : n + 1 ≤ E.w) Nat.lt_two_pow_self
  have hZw : Z + 1 < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hpZ
  have hpw : p < 2 ^ E.w := lt_of_le_of_lt (le_trans (Nat.le_succ p) (Nat.le_mul_of_pos_right _ (by omega))) hpZ
  have hWw' : W < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hWw
  have hpW : p * W < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ p)) hWw
  have hAZ1 : E.A * (Z + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAZ
  have hlA := lsA_len_le Mm a1 b1 n
  have hlB := lsB_len_le Mm b1 b2 n
  have hUl : U.length ≤ Z := le_trans (enL1_len gb Fm Mm n 0 _) hZ1
  have hVl : V.length ≤ Z := le_trans (enL1_len gb Fm Mm n lev _) hZ2
  have hZ1' : 1 ≤ Z := le_trans Nat.one_le_two_pow hZ1
  -- split lists
  obtain ⟨τ1, c1, hd1, hc1, r1A, r1B, ar1A, ar1B, fr1⟩ := g3C_den (E := E) yaGA yaGB Mm a1 b1 b2 n σ hw (by decide)
    hab hbb hN hn1 (le_trans (Nat.mul_le_mul_left _ (by omega)) hAN) hM hMw h1 h2 h3 hbw
  have g1 : ∀ y, y ∉ [fCn, fNA, fNB, fJ] → τ1.reg y = σ.reg y := fr1
  have hd2 := al_set0 (E := E) τ1 eRho
  have hd3 := al_set1 (E := E) (τ1.set eRho 0) atp hw
  set τ3 := (τ1.set eRho 0).set atp 1
  have hd4 := al_movr (E := E) τ3 eOff zqW (by rw [show τ3.reg zqW = W by simp [τ3, g1 zqW (by decide), hW]]; exact hWw')
  rw [show τ3.reg zqW = W by simp [τ3, g1 zqW (by decide), hW]] at hd4
  set τ4 := τ3.set eOff W
  have g4 : ∀ y, y ∉ [fCn, fNA, fNB, fJ, eRho, atp, eOff] → τ4.reg y = σ.reg y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [τ4, τ3, hy.2.2.2.2.1, hy.2.2.2.2.2.1, hy.2.2.2.2.2.2]; exact g1 y (by simp [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1])
  have a4 : ∀ a, a ≠ yaGA → a ≠ yaGB → τ4.arr a = σ.arr a := fun a h1 h2 => by
    simp only [τ4, τ3, St.set_arr]
    exact den_arrF E (g3C yaGA yaGB) σ τ1 (by rw [hd1]) a (by simp [g3C, g3Body, g3In, fput, sa]; omega)
  -- enumerate U
  obtain ⟨τ5, c5, hd5, hc5, r5Q, ar5X, ar5B, ar5C⟩ := enQ_den (E := E) yaGA yaUX yaUB yaUC fNA yQ (.k 0)
    (lsA Mm a1 b1 n) gb gc Fm Mm n 0 W τ4 hA1 hw hnw (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by simp [τ4, τ3, r1A]) hlA (fun i hi => by simp only [τ4, τ3, St.set_arr]; exact ar1A i hi) (lsA_lt _ _ _ _)
    rfl (by simp [ev]) (by omega)
    (by rw [g4 _ (by decide), hF]) hFw (by rw [g4 _ (by decide), hMa]) hMw (by rw [g4 _ (by decide), hNa]) hAN
    (fun j hj => by rw [a4 _ (by decide) (by decide)]; exact hBa j hj)
    (fun j hj => by rw [a4 _ (by decide) (by decide)]; exact hCa j hj)
    (by simp [τ4, τ3]) (by simp [τ4]) (by simp [τ4, τ3]) hWa (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hWw)
    (le_trans (Nat.mul_le_mul_left _ (by omega)) hAZ)
  have g5 : ∀ y, y ∉ wr (enQ yaGA yaUX yaUB yaUC fNA yQ (.k 0)) → τ5.reg y = τ4.reg y :=
    den_frame _ _ _ (by rw [hd5])
  have a5 : ∀ a, a ∉ sa (enQ yaGA yaUX yaUB yaUC fNA yQ (.k 0)) → τ5.arr a = τ4.arr a :=
    den_arrF E _ _ _ (by rw [hd5])
  have t1 : fNB ∉ wr (enQ yaGA yaUX yaUB yaUC fNA yQ (.k 0)) := by decide
  have t2 : yaGB ∉ sa (enQ yaGA yaUX yaUB yaUC fNA yQ (.k 0)) := by decide
  have r5 : ∀ y, y ∉ wr (enQ yaGA yaUX yaUB yaUC fNA yQ (.k 0)) → y ∉ [fCn, fNA, fNB, fJ, eRho, atp, eOff] →
      τ5.reg y = σ.reg y := fun y h1 h2 => by rw [g5 y h1, g4 y h2]
  have a5' : ∀ a, a ∉ sa (enQ yaGA yaUX yaUB yaUC fNA yQ (.k 0)) → a ≠ yaGA → a ≠ yaGB → τ5.arr a = σ.arr a :=
    fun a h1 h2 h3 => by rw [a5 a h1, a4 a h2 h3]
  have e5 : ∀ y, y ∉ wr (enQ yaGA yaUX yaUB yaUC fNA yQ (.k 0)) → τ5.reg y = τ4.reg y := g5
  obtain ⟨τ6, c6, hd6, hc6, r6N, ar6X, ar6B, ar6C⟩ := enQ_den (E := E) yaGB yaVX yaVB yaVC fNB yNV (.r yLev)
    (lsB Mm b1 b2 n) gb gc Fm Mm n lev W τ5 hA1 hw hnw (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by rw [g5 _ t1]; simp [τ4, τ3, r1B]) hlB
    (fun i hi => by rw [a5 _ t2]; simp only [τ4, τ3, St.set_arr]; exact ar1B i hi) (lsB_lt _ _ _ _)
    rfl (ev_r' (by simp; rw [r5 _ (by decide) (by decide), hLv]) hlw) hlw
    (by rw [r5 _ (by decide) (by decide), hF]) hFw (by rw [r5 _ (by decide) (by decide), hMa]) hMw
    (by rw [r5 _ (by decide) (by decide), hNa]) hAN
    (fun j hj => by rw [a5' _ (by decide) (by decide) (by decide)]; exact hBa j hj)
    (fun j hj => by rw [a5' _ (by decide) (by decide) (by decide)]; exact hCa j hj)
    (by rw [e5 _ (by decide)]; simp [τ4, τ3]) (by rw [e5 _ (by decide)]; simp [τ4])
    (by rw [e5 _ (by decide)]; simp [τ4, τ3]) hWa (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hWw)
    (le_trans (Nat.mul_le_mul_left _ (by omega)) hAZ)
  have g6 : ∀ y, y ∉ wr (enQ yaGB yaVX yaVB yaVC fNB yNV (.r yLev)) → τ6.reg y = τ5.reg y :=
    den_frame _ _ _ (by rw [hd6])
  have a6 : ∀ a, a ∉ sa (enQ yaGB yaVX yaVB yaVC fNB yNV (.r yLev)) → τ6.arr a = τ5.arr a :=
    den_arrF E _ _ _ (by rw [hd6])
  have r6 : ∀ y, y ∉ wr (enQ yaGB yaVX yaVB yaVC fNB yNV (.r yLev)) →
      y ∉ wr (enQ yaGA yaUX yaUB yaUC fNA yQ (.k 0)) → y ∉ [fCn, fNA, fNB, fJ, eRho, atp, eOff] →
      τ6.reg y = σ.reg y := fun y h1 h2 h3 => by rw [g6 y h1, r5 y h2 h3]
  -- the offset
  have hv7 : ev E τ6 (.bin .mul (.r yP) (.r zqW)) = p * W :=
    ev_mul (ev_r' (by rw [r6 _ (by decide) (by decide) (by decide), hP]) hpw)
      (ev_r' (by rw [r6 _ (by decide) (by decide) (by decide), hW]) hWw') hpW
  have hd7 := den_asg_eq (E := E) (x := eOff) (e := .bin .mul (.r yP) (.r zqW)) (σ := τ6) rfl hv7 hpW
  set τ7 := τ6.set eOff (p * W)
  have hQ7 : τ7.reg yQ = U.length := by simp only [τ7, St.set_reg]; rw [if_neg (by decide), g6 _ (by decide), r5Q]
  have hUB7 : ArrL yaUB (U.map fb) τ7 := fun i hi => by
    simp only [τ7, St.set_arr]; rw [a6 _ (by decide)]; exact ar5B i hi
  obtain ⟨τ8, c8, hd8, hc8, ar8, r8, a8, -⟩ := keyC_den (E := E) τ7 (U.map fb) p (p * W) U.length hA1 hw hUB7 hQ7
    (by simp) (by simp only [τ7, St.set_reg]; rw [if_neg (by decide), r6 _ (by decide) (by decide) (by decide), hP]) hp
    (by simp [τ7]) hpW hpw
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hpZ) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAZ)
    (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact zenc_lt _ _)
  have hd9 := al_movr (E := E) τ8 oN yQ (by rw [r8 _ (by decide), hQ7]; exact lt_of_le_of_lt hUl (by omega))
  rw [r8 yQ (by decide), hQ7] at hd9
  set τ9 := τ8.set oN U.length
  obtain ⟨τ10, c10, hd10, hc10, ⟨S, arS, hoL, hSs, hSm⟩, r10, a10, -⟩ := sortDD_den (E := E) yaKey yaSrt
    (keyL U.length (fun j => rzF E.w p (p * W) (gD (U.map fb) j)) U.length) τ9 (by decide) hA1 hw
    (by simp only [keyL, List.length_map, List.length_range]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAZ)
    (fun i hi => by simp only [τ9, St.set_arr]; exact ar8 i hi) (by simp [τ9, keyL])
  have hSnd : S.Nodup := hSs.imp (fun h => Nat.ne_of_lt h)
  have hSlen : S.length = U.length := by
    have := (List.perm_ext_iff_of_nodup hSnd (keyL_nodup _ _ _ le_rfl)).mpr hSm
    rw [this.length_eq]; simp [keyL]
  have r9 : ∀ y, y ≠ oN → y ≠ yI → τ9.reg y = τ7.reg y := fun y h1 h2 => by simp [τ9, h1, r8 y h2]
  have r10' : ∀ y, 615 < y → y ≠ yI → τ10.reg y = τ7.reg y := fun y h1 h2 => by
    rw [r10 y (Or.inr h1), r9 y (by omega) h2]
  have hA11 : τ10.reg fNA = (lsA Mm a1 b1 n).length := by
    rw [r10' _ (by decide) (by decide)]; simp only [τ7, St.set_reg]; rw [if_neg (by decide), g6 _ (by decide),
      g5 _ (by decide)]; simp [τ4, τ3, r1A]
  have hv11 : ev E τ10 (.bin .add (.r fNA) (.k 1)) = (lsA Mm a1 b1 n).length + 1 :=
    ev_add (ev_r' hA11 (by omega)) (ev_k (by omega)) (by omega)
  have hd11 := den_asg_eq (E := E) (x := bS) (e := .bin .add (.r fNA) (.k 1)) (σ := τ10) rfl hv11 (by omega)
  set τ11 := τ10.set bS ((lsA Mm a1 b1 n).length + 1)
  have hd12 := al_movr (E := E) τ11 bN oL (by simp [τ11, hoL, hSlen]; omega)
  rw [show τ11.reg oL = S.length by simp [τ11, hoL]] at hd12
  set τ12 := τ11.set bN S.length
  have r12 : ∀ y, 615 < y → y ≠ yI → y ≠ bS → y ≠ bN → τ12.reg y = τ7.reg y := fun y h1 h2 h3 h4 => by
    simp only [τ12, τ11, St.set_reg]; rw [if_neg h4, if_neg h3, r10' y h1 h2]
  have a12 : ∀ a, a ≠ yaKey → a ≠ yaSrt → τ12.arr a = τ6.arr a := fun a h1 h2 => by
    simp only [τ12, τ11, St.set_arr]; rw [a10 a h1 h2]; simp only [τ9, St.set_arr]; rw [a8 a h1]; rfl
  have r12' : ∀ y, 615 < y → y ≠ yI → y ≠ bS → y ≠ bN → y ≠ eOff →
      y ∉ wr (enQ yaGB yaVX yaVB yaVC fNB yNV (.r yLev)) →
      y ∉ wr (enQ yaGA yaUX yaUB yaUC fNA yQ (.k 0)) → y ∉ [fCn, fNA, fNB, fJ, eRho, atp, eOff] →
      τ12.reg y = σ.reg y := fun y h1 h2 h3 h4 h5 h6 h7 h8 => by
    rw [r12 y h1 h2 h3 h4]; simp only [τ7, St.set_reg]; rw [if_neg h5, r6 y h6 h7 h8]
  have hUw : ∀ x ∈ U, x < 2 ^ E.w := fun x hx =>
    lt_trans (lt_of_mem_subsL_filter (n := n) _ (lsA_lt _ _ _ _) _ x hx) (Nat.pow_lt_pow_right (by norm_num) hnw)
  have hVw : ∀ x ∈ V, x < 2 ^ E.w := fun x hx =>
    lt_trans (lt_of_mem_subsL_filter (n := n) _ (lsB_lt _ _ _ _) _ x hx) (Nat.pow_lt_pow_right (by norm_num) hnw)
  have hzw : ∀ (f : ℕ → ℕ) (hf : ∀ x, f x < 2 ^ E.w) (L : List ℕ), ∀ x ∈ L.map f, x < 2 ^ E.w :=
    fun f hf L x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact hf y
  obtain ⟨τ13, c13, hd13, hc13, hI13⟩ := sLoop_den (E := E) aOX aOB aOC τ12 S U (U.map fb) (U.map fc) V (V.map fb)
    (V.map fc) ρ p (p * W) U.length ((lsA Mm a1 b1 n).length + 1) cap hA1 hw
    (fun i hi => by simp only [τ12, τ11, St.set_arr]; exact arS i hi) (hSs.imp le_of_lt)
    (fun i hi => by rw [a12 _ (by decide) (by decide), a6 _ (by decide)]; exact ar5X i hi)
    (fun i hi => by rw [a12 _ (by decide) (by decide), a6 _ (by decide)]; exact ar5B i hi)
    (fun i hi => by rw [a12 _ (by decide) (by decide), a6 _ (by decide)]; exact ar5C i hi)
    (by simp) (by simp) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAZ) hUw
    (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_keyL_lt _ _ _ x ((hSm x).mp hx)
      rw [key_mod _ _ _ hj]; exact hj)
    (fun i hi => by rw [a12 _ (by decide) (by decide)]; exact ar6X i hi)
    (fun i hi => by rw [a12 _ (by decide) (by decide)]; exact ar6B i hi)
    (fun i hi => by rw [a12 _ (by decide) (by decide)]; exact ar6C i hi)
    (by simp) (by simp) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAZ) hVw
    (hzw _ (fun x => zenc_lt _ _) V) (hzw _ (fun x => zenc_lt _ _) V)
    (by rw [r12 _ (by decide) (by decide) (by decide) (by decide)]; simp only [τ7, St.set_reg]
        rw [if_neg (by decide), r6N])
    (by rw [r12' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR])
    (by rw [r12' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hP])
    hp hρp
    (by rw [r12 _ (by decide) (by decide) (by decide) (by decide)]; simp [τ7]) hpW
    (by rw [r12 _ (by decide) (by decide) (by decide) (by decide), hQ7])
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hpZ)
    (lt_of_le_of_lt (by have := Nat.mul_le_mul (Nat.le_refl (p + 1)) (by omega : 2 ≤ Z + 1); omega) hpZ)
    (by simp [τ12]) (by simp [τ12, τ11]) (by omega)
    (by rw [hSlen]; exact lt_of_le_of_lt (le_trans (enL1_len gb Fm Mm n 0 _) le_rfl) (Nat.pow_lt_pow_right
      (by norm_num) (Nat.lt_succ_self _)))
    (by rw [hSlen]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAZ)
    (by rw [r12' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hzc])
    (by rw [hSlen]; omega) hAc hO hOU
  refine ⟨τ13, _, S, by rw [sideC, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5,
    den_seq_ok hd6, den_seq_ok hd7, den_seq_ok hd8, den_seq_ok hd9, den_seq_ok hd10, den_seq_ok hd11, den_seq_ok hd12,
    hd13], ?_, hSs, hSm, SlInv_out hI13⟩
  have hkl : (keyL U.length (fun j => rzF E.w p (p * W) (gD (U.map fb) j)) U.length).length = U.length := by
    simp [keyL]
  rw [hkl] at hc10
  have hlog : Nat.log 2 U.length ≤ n := by
    have := Nat.log_mono_right (b := 2) (le_trans (enL1_len gb Fm Mm n 0 _) (Nat.pow_le_pow_right (by norm_num) hlA))
    rwa [Nat.log_pow (by norm_num)] at this
  have P1 : 2 ^ (lsA Mm a1 b1 n).length * (30 * n + 63 * n + 73) ≤ Z * (30 * n + 63 * n + 73) :=
    Nat.mul_le_mul_right _ hZ1
  have P2 : 2 ^ (lsB Mm b1 b2 n).length * (30 * n + 63 * n + 73) ≤ Z * (30 * n + 63 * n + 73) :=
    Nat.mul_le_mul_right _ hZ2
  have P3 : U.length * (Nat.log 2 U.length + 1) ≤ Z * (n + 1) := Nat.mul_le_mul hUl (by omega)
  have P4 : V.length * (86 * ((lsA Mm a1 b1 n).length + 1) + 103) ≤ Z * (86 * (n + 1) + 103) :=
    Nat.mul_le_mul hVl (by omega)
  have P5 : U.length * 32 ≤ Z * 32 := Nat.mul_le_mul_right _ hUl
  have Q1 : Z * (30 * n + 63 * n + 73) = 93 * (Z * n) + 73 * Z := by ring
  have Q2 : Z * (n + 1) = Z * n + Z := by ring
  have Q3 : Z * (86 * (n + 1) + 103) = 86 * (Z * n) + 189 * Z := by ring
  have Q4 : Z * (700 * n + 800) = 700 * (Z * n) + 800 * Z := by ring
  simp only [ecost, cc_zero, cc_one] at hc5 hc6 ⊢
  rw [Q4]; omega

end
end SS.Fast.Impl.HL
