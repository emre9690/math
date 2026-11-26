import Submission.Fast.HL.AlGl

/-!
# Enumerating the filtered list of one half on the machine

`enC aG aX aB aC aWb aWc`: with the index list `G` in `aG[0, |G|)` and `|G|` in `amL`, runs over all `z < 2^|G|`,
forms `x = mz G z`, its weights (`wtC`), and keeps `x` when `enP` holds (level in `eLev`, residue in `eRho`, the
offset `eOff = p·W` making the weight nonnegative). Kept masks go to `aX`, with their weights in `aB`, `aC`, as long
as fewer than `eCap1` are kept; `eCnt` counts all of them.  Registers 1390–1396.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "eZ" => (1390 : ℕ)
scoped notation "eTop" => (1391 : ℕ)
scoped notation "eCnt" => (1392 : ℕ)
scoped notation "eCap1" => (1393 : ℕ)
scoped notation "eLev" => (1394 : ℕ)
scoped notation "eRho" => (1395 : ℕ)
scoped notation "eOff" => (1396 : ℕ)

theorem xor_eq_zero_iff' (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h; have := congrArg (· ^^^ b) h; simpa [Nat.xor_assoc] using this
  · rintro rfl; exact Nat.xor_self a

def enStore (aX aB aC : ℕ) : Cm :=
  .seq (.ite (.r eCnt) (.r eCap1) (.seq (.sto aX (.r eCnt) (.r awX)) (.seq (.sto aB (.r eCnt) (.r awB))
    (.sto aC (.r eCnt) (.r awC)))) .skip) (.asg eCnt (.bin .add (.r eCnt) (.k 1)))

def resE : Ex := .bin .rem (.bin .add (.r awB) (.r eOff)) (.r atp)

def enTest (aX aB aC : ℕ) : Cm :=
  .ite (.k 0) (.bin .xor (.r awK) (.r eLev)) .skip (.ite (.k 0) (.bin .xor resE (.r eRho)) .skip (enStore aX aB aC))

def enBody (aG aX aB aC aWb aWc : ℕ) : Cm :=
  .seq (.asg amZ (.r eZ)) (.seq (mzC aG) (.seq (.asg awX (.r amX)) (.seq (wtC aWb aWc) (enTest aX aB aC))))

def enC (aG aX aB aC aWb aWc : ℕ) : Cm :=
  .seq (.asg amO (.k 0)) (.seq (.asg eTop (.bin .shl (.k 1) (.r amL))) (.seq (.asg eCnt (.k 0))
    (.rep eZ eTop (enBody aG aX aB aC aWb aWc))))

def enW : List ℕ := [amO, eTop, eCnt, eZ, amZ, amX, amB, awX, awB, awC, awK, awI]

theorem enC_wr (aG aX aB aC aWb aWc y : ℕ) (h : y ∈ wr (enC aG aX aB aC aWb aWc)) : y ∈ enW := by
  simp [enC, enBody, enTest, enStore, mzC, mzBody, wtC, wtBody, wtFlip, wtCnt, wr, enW] at h ⊢; omega

section
variable {E : Env}

theorem ev_xor_rr (σ : St) (a b : ℕ) (ha : σ.reg a < 2 ^ E.w) (hb : σ.reg b < 2 ^ E.w) :
    ev E σ (.bin .xor (.r a) (.r b)) = σ.reg a ^^^ σ.reg b := by
  simp [ev, opv, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem al_ite_pos {e : Ex} {s t : Cm} {σ : St} (hs : sf E σ e = true) (h : 0 < ev E σ e) (hw : 1 ≤ E.w) :
    den E (.ite (.k 0) e s t) σ = ((den E s σ).1, 1 + ecost e + 1 + (den E s σ).2) := by
  rw [al_ite_t rfl hs (by rw [evK _ _ (by positivity)]; exact h)]; simp

/-- The residue test's value. -/
theorem res_val (w : ℕ) (a : ℤ) (W p : ℕ) (hp : 0 < p) (ha : |a| ≤ W) (hW : (p + 1) * W < 2 ^ w) :
    (zenc w (a + (p * W : ℕ)) : ℤ) = a + p * W ∧ zenc w (a + (p * W : ℕ)) < 2 ^ w := by
  have h1 : (0 : ℤ) ≤ a + (p * W : ℕ) := by
    have : (W : ℤ) ≤ (p * W : ℕ) := by push_cast; nlinarith
    have := neg_abs_le a; linarith
  have h2 : a + (p * W : ℕ) < (2 : ℤ) ^ w := by
    have : ((p + 1) * W : ℕ) < (2 ^ w : ℕ) := hW
    have := le_abs_self a; push_cast at *; nlinarith
  exact ⟨by rw [zenc_of_nonneg w _ h1 h2]; push_cast; ring, zenc_lt _ _⟩

theorem res_iff (w : ℕ) (a : ℤ) (W p ρ : ℕ) (hp : 0 < p) (ha : |a| ≤ W) (hW : (p + 1) * W < 2 ^ w) :
    zenc w (a + (p * W : ℕ)) % p = ρ ↔ a % (p : ℤ) = (ρ : ℤ) := by
  have := (res_val w a W p hp ha hW).1
  constructor
  · intro h
    have h' : ((zenc w (a + (p * W : ℕ)) % p : ℕ) : ℤ) = ρ := by rw [h]
    rw [Int.natCast_mod, this] at h'
    rw [← h', Int.add_mul_emod_self_left]
  · intro h
    have : ((zenc w (a + (p * W : ℕ)) % p : ℕ) : ℤ) = ρ := by
      rw [Int.natCast_mod, this, Int.add_mul_emod_self_left, h]
    exact_mod_cast this

/-- The stores of a kept mask. -/
def stA (aX aB aC cnt cap1 x vB vC : ℕ) (τ : St) : St :=
  if cnt < cap1 then ((τ.setA aX cnt x).setA aB cnt vB).setA aC cnt vC else τ

theorem enStore_den (aX aB aC : ℕ) (τ : St) (cnt cap1 : ℕ) (hc : τ.reg eCnt = cnt) (hcap : τ.reg eCap1 = cap1)
    (hcw : cnt + 1 < 2 ^ E.w) (hcapw : cap1 < 2 ^ E.w) (hAc : E.A * cap1 ≤ 2 ^ (E.w - 1))
    (hX : τ.reg awX < 2 ^ E.w) (hB : τ.reg awB < 2 ^ E.w) (hC : τ.reg awC < 2 ^ E.w) :
    den E (enStore aX aB aC) τ =
      (.ok ((stA aX aB aC cnt cap1 (τ.reg awX) (τ.reg awB) (τ.reg awC) τ).set eCnt (cnt + 1)),
        (if cnt < cap1 then 3 + 15 else 4) + 6) := by
  rw [enStore]
  by_cases h : cnt < cap1
  · have hA : E.A * (τ.reg eCnt + 1) ≤ 2 ^ (E.w - 1) := by rw [hc]; exact le_trans (Nat.mul_le_mul_left _ h) hAc
    have d1 := al_sto (E := E) τ aX eCnt awX (by rw [hc]; omega) hX hA
    have d2 := al_sto (E := E) (τ.setA aX (τ.reg eCnt) (τ.reg awX)) aB eCnt awB (by simp [hc]; omega) (by simpa using hB)
      (by simpa using hA)
    have d3 := al_sto (E := E) ((τ.setA aX (τ.reg eCnt) (τ.reg awX)).setA aB (τ.reg eCnt) (τ.reg awB)) aC eCnt awC
      (by simp [hc]; omega) (by simpa using hC) (by simpa using hA)
    simp only [St.setA_reg] at d2 d3
    have hdI : den E (.ite (.r eCnt) (.r eCap1) (.seq (.sto aX (.r eCnt) (.r awX)) (.seq (.sto aB (.r eCnt) (.r awB))
        (.sto aC (.r eCnt) (.r awC)))) .skip) τ = (.ok (stA aX aB aC cnt cap1 (τ.reg awX) (τ.reg awB) (τ.reg awC) τ),
          3 + 15) := by
      rw [al_ite_rr_t (by rw [hc]; omega) (by rw [hcap]; exact hcapw) (by rw [hc, hcap]; exact h), den_seq_ok d1,
        den_seq_ok d2, d3]
      simp [stA, h, hc]
    rw [den_seq_ok hdI, al_inc _ eCnt (by simp only [stA, h, if_true, St.setA_reg]; rw [hc]; exact hcw)]
    simp [stA, h, hc]
  · have hdI : den E (.ite (.r eCnt) (.r eCap1) (.seq (.sto aX (.r eCnt) (.r awX)) (.seq (.sto aB (.r eCnt) (.r awB))
        (.sto aC (.r eCnt) (.r awC)))) .skip) τ = (.ok (stA aX aB aC cnt cap1 (τ.reg awX) (τ.reg awB) (τ.reg awC) τ),
          4) := by
      rw [al_ite_rr_f (by rw [hc]; omega) (by rw [hcap]; exact hcapw) (by rw [hc, hcap]; exact h)]
      simp [stA, h, den]
    rw [den_seq_ok hdI, al_inc _ eCnt (by simp only [stA, h, if_false]; rw [hc]; exact hcw)]
    simp [stA, h, hc]

theorem enTest_den (aX aB aC : ℕ) (gb gc : ℕ → ℤ) (Fm Mm N lev p ρ W x cnt cap1 : ℕ) (τ : St) (hw : 1 ≤ E.w)
    (hX : τ.reg awX = x) (hx : x < 2 ^ E.w)
    (hB : τ.reg awB = zenc E.w (wR gb Fm x N)) (hC : τ.reg awC = zenc E.w (wR gc Fm x N))
    (hK : τ.reg awK = cR Mm x N) (hKw : cR Mm x N < 2 ^ E.w) (hL : τ.reg eLev = lev) (hLw : lev < 2 ^ E.w)
    (hR : τ.reg eRho = ρ) (hRw : ρ < 2 ^ E.w) (hO : τ.reg eOff = p * W) (hP : τ.reg atp = p) (hp : 0 < p)
    (hpw : p < 2 ^ E.w) (hWa : |wR gb Fm x N| ≤ W) (hWw : (p + 1) * W < 2 ^ E.w)
    (hc : τ.reg eCnt = cnt) (hcap : τ.reg eCap1 = cap1)
    (hcw : cnt + 1 < 2 ^ E.w) (hcapw : cap1 < 2 ^ E.w) (hAc : E.A * cap1 ≤ 2 ^ (E.w - 1)) :
    ∃ τ' c, den E (enTest aX aB aC) τ = (.ok τ', c) ∧ c ≤ 50 ∧
      (enP gb Fm Mm N lev p (ρ : ℤ) x = false → τ' = τ) ∧
      (enP gb Fm Mm N lev p (ρ : ℤ) x = true →
        τ' = (stA aX aB aC cnt cap1 x (zenc E.w (wR gb Fm x N)) (zenc E.w (wR gc Fm x N)) τ).set eCnt (cnt + 1)) := by
  have zB := zenc_lt E.w (wR gb Fm x N)
  have zC := zenc_lt E.w (wR gc Fm x N)
  have hpW : p * W < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) hWw
  have e1 := ev_xor_rr (E := E) τ awK eLev (by rw [hK]; exact hKw) (by rw [hL]; exact hLw)
  rw [hK, hL] at e1
  have rv := res_val E.w (wR gb Fm x N) W p hp hWa hWw
  have eR : ev E τ resE = zenc E.w (wR gb Fm x N + (p * W : ℕ)) % p := by
    have z1 := zenc_add E.w (wR gb Fm x N) ((p * W : ℕ) : ℤ)
    rw [zenc_natCast E.w _ hpW] at z1
    simp only [resE, ev, hB, hO, hP, Nat.mod_eq_of_lt zB, Nat.mod_eq_of_lt hpW, Nat.mod_eq_of_lt hpw]
    rw [z1]; rfl
  have e2 : ev E τ (.bin .xor resE (.r eRho)) = (zenc E.w (wR gb Fm x N + (p * W : ℕ)) % p) ^^^ ρ := by
    simp only [ev] at eR ⊢; rw [eR, hR, Nat.mod_eq_of_lt hRw]; rfl
  have sf1 : sf E τ (.bin .xor (.r awK) (.r eLev)) = true := rfl
  have sf2 : sf E τ (.bin .xor resE (.r eRho)) = true := rfl
  have dS := enStore_den (E := E) aX aB aC τ cnt cap1 hc hcap hcw hcapw hAc (by rw [hX]; exact hx) (by rw [hB]; exact zB)
    (by rw [hC]; exact zC)
  simp only [hX, hB, hC] at dS
  have ri := res_iff E.w (wR gb Fm x N) W p ρ hp hWa hWw
  by_cases hk : cR Mm x N = lev
  · have e1' : ev E τ (.bin .xor (.r awK) (.r eLev)) = 0 := by rw [e1, hk, Nat.xor_self]
    by_cases hr : zenc E.w (wR gb Fm x N + (p * W : ℕ)) % p = ρ
    · have e2' : ev E τ (.bin .xor resE (.r eRho)) = 0 := by rw [e2, hr, Nat.xor_self]
      refine ⟨_, _, by rw [enTest, al_ite_e0 sf1 e1' hw, al_ite_e0 sf2 e2' hw, dS], ?_, ?_, ?_⟩
      · simp [resE]; split_ifs <;> omega
      · intro h; simp [enP, hk, ri.mp hr] at h
      · intro _; rfl
    · have e2' : 0 < ev E τ (.bin .xor resE (.r eRho)) := by
        rw [e2]; exact Nat.pos_of_ne_zero (fun h => hr ((xor_eq_zero_iff' _ _).mp h))
      refine ⟨_, _, by rw [enTest, al_ite_e0 sf1 e1' hw, al_ite_pos sf2 e2' hw]; simp only [den]; rfl, ?_, ?_, ?_⟩
      · simp [resE, den]
      · intro _; rfl
      · intro h; simp [enP, hk] at h; exact absurd (ri.mpr h) hr
  · have e1' : 0 < ev E τ (.bin .xor (.r awK) (.r eLev)) := by
      rw [e1]; exact Nat.pos_of_ne_zero (fun h => hk ((xor_eq_zero_iff' _ _).mp h))
    refine ⟨_, _, by rw [enTest, al_ite_pos sf1 e1' hw]; simp only [den]; rfl, ?_, ?_, ?_⟩
    · simp [den]
    · intro _; rfl
    · intro h; simp [enP, hk] at h

/-- The masks kept after `z` passes. -/
def enL (G : List ℕ) (q : ℕ → Bool) (z : ℕ) : List ℕ := ((List.range z).map (mz G)).filter q

def enBW : List ℕ := [eCnt, eZ, amZ, amX, amB, awX, awB, awC, awK, awI]

def EInv (aX aB aC : ℕ) (G : List ℕ) (q : ℕ → Bool) (gb gc : ℕ → ℤ) (Fm N cap1 : ℕ) (σ : St) (z : ℕ)
    (τ : St) : Prop :=
  τ.reg eCnt = (enL G q z).length ∧
    (∀ i (hi : i < (enL G q z).length), i < cap1 → τ.arr aX i = (enL G q z)[i] ∧
      τ.arr aB i = zenc E.w (wR gb Fm (enL G q z)[i] N) ∧ τ.arr aC i = zenc E.w (wR gc Fm (enL G q z)[i] N)) ∧
    (∀ y, y ∉ enBW → τ.reg y = σ.reg y) ∧ (∀ a', a' ≠ aX → a' ≠ aB → a' ≠ aC → τ.arr a' = σ.arr a') ∧
    τ.pos = σ.pos

theorem enL_succ (G : List ℕ) (q : ℕ → Bool) (z : ℕ) :
    enL G q (z + 1) = enL G q z ++ (if q (mz G z) then [mz G z] else []) := filter_range_map_succ _ _ _

theorem enL_length_le (G : List ℕ) (q : ℕ → Bool) (z : ℕ) : (enL G q z).length ≤ z := by
  unfold enL; exact (List.length_filter_le _ _).trans (by simp)

theorem en_step (aG aX aB aC aWb aWc : ℕ) (G : List ℕ) (gb gc : ℕ → ℤ) (Fm Mm n lev p ρ W cap1 : ℕ) (σ : St)
    (hw : 1 ≤ E.w) (hnw : n ≤ E.w)
    (hGX : aG ≠ aX ∧ aG ≠ aB ∧ aG ≠ aC) (hBX : aWb ≠ aX ∧ aWb ≠ aB ∧ aWb ≠ aC) (hCX : aWc ≠ aX ∧ aWc ≠ aB ∧ aWc ≠ aC)
    (hXB : aX ≠ aB) (hXC : aX ≠ aC) (hBC : aB ≠ aC)
    (hO0 : σ.reg amO = 0) (hL : σ.reg amL = G.length) (hlw : G.length < 2 ^ E.w)
    (hAG : E.A * (G.length + 1) ≤ 2 ^ (E.w - 1)) (hG : ∀ b (h : b < G.length), σ.arr aG b = G[b])
    (hGn : ∀ g ∈ G, g < n)
    (hF : σ.reg awF = Fm) (hFw : Fm < 2 ^ E.w) (hM : σ.reg awM = Mm) (hMw : Mm < 2 ^ E.w)
    (hN : σ.reg awN = n) (hNw : n < 2 ^ E.w) (hAN : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hBa : ∀ j < n, σ.arr aWb j = zenc E.w (gb j)) (hCa : ∀ j < n, σ.arr aWc j = zenc E.w (gc j))
    (hLv : σ.reg eLev = lev) (hLw : lev < 2 ^ E.w) (hR : σ.reg eRho = ρ) (hRw : ρ < 2 ^ E.w)
    (hOf : σ.reg eOff = p * W) (hP : σ.reg atp = p) (hp : 0 < p) (hpw : p < 2 ^ E.w)
    (hWa : ∀ x, |wR gb Fm x n| ≤ W) (hWw : (p + 1) * W < 2 ^ E.w)
    (hcap : σ.reg eCap1 = cap1) (hcapw : cap1 < 2 ^ E.w) (hAc : E.A * cap1 ≤ 2 ^ (E.w - 1))
    (Z : ℕ) (hZw : Z + 1 < 2 ^ E.w)
    (z : ℕ) (hz : z < Z) (τ : St)
    (hI : EInv (E := E) aX aB aC G (enP gb Fm Mm n lev p (ρ : ℤ)) gb gc Fm n cap1 σ z τ) :
    ∃ τ' c1, den E (enBody aG aX aB aC aWb aWc) (τ.set eZ z) = (.ok τ', c1) ∧ c1 ≤ 30 * G.length + 63 * n + 70 ∧
      EInv (E := E) aX aB aC G (enP gb Fm Mm n lev p (ρ : ℤ)) gb gc Fm n cap1 σ (z + 1) τ' := by
  set q := enP gb Fm Mm n lev p (ρ : ℤ) with hq
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI
  have lz := enL_length_le G q z
  have hfr : ∀ y, y ∉ enBW → τ.reg y = σ.reg y := i3
  have fr : ∀ y, y ∉ enBW → (τ.set eZ z).reg y = σ.reg y := by
    intro y hy; rw [St.set_reg, if_neg (by intro h; subst h; simp [enBW] at hy)]; exact i3 y hy
  have nb : ∀ y : ℕ, y ∈ [amO, amL, awF, awM, awN, eLev, eRho, eOff, atp, eCap1] → y ∉ enBW := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    simp only [enBW, List.mem_cons, List.not_mem_nil, or_false]; omega
  set τ1 := τ.set eZ z with hτ1
  have hzw : z < 2 ^ E.w := by omega
  have d1 := al_mov (E := E) τ1 amZ eZ (by simp [τ1]; exact hzw)
  set τ2 := τ1.set amZ (τ1.reg eZ) with hτ2
  have q2 : ∀ y, y ∉ enBW → τ2.reg y = σ.reg y := by
    intro y hy; rw [hτ2, St.set_reg, if_neg (by intro h; subst h; simp [enBW] at hy)]; exact fr y hy
  have arr2 : τ2.arr = τ.arr := by simp [τ2, τ1]
  obtain ⟨τ3, c3, d3, hc3, hX3, hf3, ha3, hp3⟩ := mzC_den (E := E) aG G z 0 n τ2 hw hnw (by simp [τ2, τ1])
    hzw (by rw [q2 _ (nb _ (by simp))]; exact hO0) (by rw [q2 _ (nb _ (by simp))]; exact hL)
    (by omega) (by simpa using hAG) (fun b hb => by rw [arr2, i4 aG hGX.1 hGX.2.1 hGX.2.2, zero_add]; exact hG b hb)
    hGn
  set x := mz G z with hx
  have hxw : x < 2 ^ E.w := lt_of_lt_of_le (mz_lt G z hGn) (Nat.pow_le_pow_right (by norm_num) hnw)
  have q3 : ∀ y, y ∉ enBW → τ3.reg y = σ.reg y := by
    intro y hy; rw [hf3 y (by intro h; subst h; simp [enBW] at hy) (by intro h; subst h; simp [enBW] at hy)]
    exact q2 y hy
  have d4 := al_mov (E := E) τ3 awX amX (by rw [hX3]; exact hxw)
  set τ4 := τ3.set awX (τ3.reg amX) with hτ4
  have q4 : ∀ y, y ∉ enBW → τ4.reg y = σ.reg y := by
    intro y hy; rw [hτ4, St.set_reg, if_neg (by intro h; subst h; simp [enBW] at hy)]; exact q3 y hy
  have arr4 : τ4.arr = τ.arr := by simp [τ4, ha3, arr2]
  obtain ⟨τ5, c5, d5, hc5, hB5, hC5, hK5, hf5, ha5, hp5⟩ := wtC_den (E := E) aWb aWc gb gc Fm Mm x n τ4 hw
    (by simp [τ4, hX3]) hxw (by rw [q4 _ (nb _ (by simp))]; exact hF) hFw (by rw [q4 _ (nb _ (by simp))]; exact hM)
    hMw (by rw [q4 _ (nb _ (by simp))]; exact hN) hNw hAN
    (fun j hj => by rw [arr4, i4 aWb hBX.1 hBX.2.1 hBX.2.2]; exact hBa j hj)
    (fun j hj => by rw [arr4, i4 aWc hCX.1 hCX.2.1 hCX.2.2]; exact hCa j hj)
  have q5 : ∀ y, y ∉ enBW → τ5.reg y = σ.reg y := by
    intro y hy
    rw [hf5 y (by intro h; subst h; simp [enBW] at hy) (by intro h; subst h; simp [enBW] at hy)
      (by intro h; subst h; simp [enBW] at hy) (by intro h; subst h; simp [enBW] at hy)]
    exact q4 y hy
  have c5' : τ5.reg eCnt = (enL G q z).length := by
    rw [hf5 _ (by decide) (by decide) (by decide) (by decide), hτ4, St.set_reg, if_neg (by decide),
      hf3 _ (by decide) (by decide), hτ2, St.set_reg, if_neg (by decide), hτ1, St.set_reg, if_neg (by decide), i1]
  have hX5 : τ5.reg awX = x := by
    rw [hf5 _ (by decide) (by decide) (by decide) (by decide)]; simp [τ4, hX3]
  have hcw : (enL G q z).length + 1 < 2 ^ E.w := by omega
  obtain ⟨τ6, c6, d6, hc6, hF6, hT6⟩ := enTest_den (E := E) aX aB aC gb gc Fm Mm n lev p ρ W x
    (enL G q z).length cap1 τ5 hw hX5 hxw hB5 hC5 hK5 (lt_of_le_of_lt (cR_le _ _ _) hNw)
    (by rw [q5 _ (nb _ (by simp))]; exact hLv) hLw (by rw [q5 _ (nb _ (by simp))]; exact hR) hRw
    (by rw [q5 _ (nb _ (by simp))]; exact hOf) (by rw [q5 _ (nb _ (by simp))]; exact hP) hp hpw (hWa x) hWw c5'
    (by rw [q5 _ (nb _ (by simp))]; exact hcap) hcw hcapw hAc
  refine ⟨τ6, 2 + (c3 + (2 + (c5 + c6))), ?_, by omega, ?_⟩
  · rw [enBody, den_seq_ok d1, den_seq_ok d3, den_seq_ok d4, den_seq_ok d5, d6]
  have arr5 : τ5.arr = τ.arr := by rw [ha5, arr4]
  have hp5' : τ5.pos = σ.pos := by rw [hp5, hτ4, St.set_pos, hp3, hτ2, St.set_pos, hτ1, St.set_pos, i5]
  unfold EInv
  rw [enL_succ]
  cases hqx : q x
  · have e6 := hF6 hqx
    subst e6
    simp only [Bool.false_eq_true, if_false, List.append_nil]
    refine ⟨c5', ?_, q5, by intro a' h1 h2 h3; rw [arr5]; exact i4 a' h1 h2 h3, hp5'⟩
    intro i hi hic; rw [arr5]; exact i2 i hi hic
  · have e6 := hT6 hqx
    subst e6
    simp only [if_true]
    rw [← hx]
    refine ⟨by simp [c5'], ?_, ?_, ?_, by simp [stA]; split_ifs <;> simp [hp5']⟩
    · intro i hi hic
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < (enL G q z).length
      · have := i2 i hil hic
        rw [List.getElem_append_left hil]
        simp only [stA, St.set_arr]
        split_ifs
        · simp only [St.setA_arr, show ¬ i = (enL G q z).length by omega, and_false, if_false, arr5]
          exact this
        · rw [arr5]; exact this
      · have hie : i = (enL G q z).length := by omega
        subst hie
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        simp only [stA, St.set_arr, if_pos hic, St.setA_arr]
        simp [hXB, hXC, hBC, Ne.symm hXB, Ne.symm hXC, Ne.symm hBC]
    · intro y hy; rw [St.set_reg, if_neg (by intro h; subst h; simp [enBW] at hy)]
      simp only [stA]; split_ifs <;> simp [q5 y hy]
    · intro a' h1 h2 h3; simp only [stA, St.set_arr]; split_ifs
      · funext i; simp [h1, h2, h3, arr5, i4 a' h1 h2 h3]
      · rw [arr5]; exact i4 a' h1 h2 h3

theorem enC_den (aG aX aB aC aWb aWc : ℕ) (G : List ℕ) (gb gc : ℕ → ℤ) (Fm Mm n lev p ρ W cap1 : ℕ) (σ : St)
    (hw : 1 ≤ E.w) (hnw : n ≤ E.w)
    (hGX : aG ≠ aX ∧ aG ≠ aB ∧ aG ≠ aC) (hBX : aWb ≠ aX ∧ aWb ≠ aB ∧ aWb ≠ aC) (hCX : aWc ≠ aX ∧ aWc ≠ aB ∧ aWc ≠ aC)
    (hXB : aX ≠ aB) (hXC : aX ≠ aC) (hBC : aB ≠ aC)
    (hL : σ.reg amL = G.length) (hlw : G.length < E.w)
    (hAG : E.A * (G.length + 1) ≤ 2 ^ (E.w - 1)) (hG : ∀ b (h : b < G.length), σ.arr aG b = G[b])
    (hGn : ∀ g ∈ G, g < n)
    (hF : σ.reg awF = Fm) (hFw : Fm < 2 ^ E.w) (hM : σ.reg awM = Mm) (hMw : Mm < 2 ^ E.w)
    (hN : σ.reg awN = n) (hNw : n < 2 ^ E.w) (hAN : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hBa : ∀ j < n, σ.arr aWb j = zenc E.w (gb j)) (hCa : ∀ j < n, σ.arr aWc j = zenc E.w (gc j))
    (hLv : σ.reg eLev = lev) (hLw : lev < 2 ^ E.w) (hR : σ.reg eRho = ρ) (hRw : ρ < 2 ^ E.w)
    (hOf : σ.reg eOff = p * W) (hP : σ.reg atp = p) (hp : 0 < p) (hpw : p < 2 ^ E.w)
    (hWa : ∀ x, |wR gb Fm x n| ≤ W) (hWw : (p + 1) * W < 2 ^ E.w)
    (hcap : σ.reg eCap1 = cap1) (hcapw : cap1 < 2 ^ E.w) (hAc : E.A * cap1 ≤ 2 ^ (E.w - 1))
    (hZw : 2 ^ G.length + 1 < 2 ^ E.w) :
    ∃ τ c, den E (enC aG aX aB aC aWb aWc) σ = (.ok τ, c) ∧
      c ≤ 2 ^ G.length * (30 * G.length + 63 * n + 73) + 20 ∧
      τ.reg eCnt = ((subsL G).filter (enP gb Fm Mm n lev p (ρ : ℤ))).length ∧
      (∀ i (hi : i < ((subsL G).filter (enP gb Fm Mm n lev p (ρ : ℤ))).length), i < cap1 →
        τ.arr aX i = ((subsL G).filter (enP gb Fm Mm n lev p (ρ : ℤ)))[i] ∧
        τ.arr aB i = zenc E.w (wR gb Fm ((subsL G).filter (enP gb Fm Mm n lev p (ρ : ℤ)))[i] n) ∧
        τ.arr aC i = zenc E.w (wR gc Fm ((subsL G).filter (enP gb Fm Mm n lev p (ρ : ℤ)))[i] n)) ∧
      (∀ y, y ∉ enW → τ.reg y = σ.reg y) ∧ (∀ a', a' ≠ aX → a' ≠ aB → a' ≠ aC → τ.arr a' = σ.arr a') ∧
      τ.pos = σ.pos := by
  have hlw' : G.length < 2 ^ E.w := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) hlw.le)
  have hTw : 2 ^ G.length < 2 ^ E.w := by omega
  have m1 : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hdT : den E (.asg eTop (.bin .shl (.k 1) (.r amL))) (σ.set amO 0) =
      (.ok ((σ.set amO 0).set eTop (2 ^ G.length)), 6) := by
    simp [den, ev, sf, opv, hL, Nat.mod_eq_of_lt m1, Nat.mod_eq_of_lt hlw', Nat.shiftLeft_eq, Nat.mod_eq_of_lt hTw]
  set σ1 := ((σ.set amO 0).set eTop (2 ^ G.length)).set eCnt 0 with hσ1
  have nb : ∀ y : ℕ, y ∈ [amL, awF, awM, awN, eLev, eRho, eOff, atp, eCap1] → σ1.reg y = σ.reg y := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    simp only [σ1, St.set_reg]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hT1 : σ1.reg eTop = 2 ^ G.length := by simp [σ1]
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := enBody aG aX aB aC aWb aWc) (c := eZ) (n := eTop) (σ := σ1)
    (by rw [hT1]; exact hTw) (30 * G.length + 63 * n + 70)
    (EInv (E := E) aX aB aC G (enP gb Fm Mm n lev p (ρ : ℤ)) gb gc Fm n cap1 σ1)
    ⟨by simp [σ1, enL], by simp [enL], fun _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩
    (fun z hz τ hI => en_step aG aX aB aC aWb aWc G gb gc Fm Mm n lev p ρ W cap1 σ1 hw hnw hGX hBX hCX hXB hXC hBC
      (by simp [σ1]) (by rw [nb _ (by simp)]; exact hL) hlw' hAG (fun b hb => by simp [σ1, hG b hb]) hGn
      (by rw [nb _ (by simp)]; exact hF) hFw (by rw [nb _ (by simp)]; exact hM) hMw (by rw [nb _ (by simp)]; exact hN)
      hNw hAN (fun j hj => by simp [σ1, hBa j hj]) (fun j hj => by simp [σ1, hCa j hj])
      (by rw [nb _ (by simp)]; exact hLv) hLw (by rw [nb _ (by simp)]; exact hR) hRw
      (by rw [nb _ (by simp)]; exact hOf) (by rw [nb _ (by simp)]; exact hP) hp hpw hWa hWw
      (by rw [nb _ (by simp)]; exact hcap) hcapw hAc (2 ^ G.length) hZw z (by rw [hT1] at hz; exact hz) τ hI)
  rw [hT1] at hr hc hI
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI
  have eL : enL G (enP gb Fm Mm n lev p (ρ : ℤ)) (2 ^ G.length) = (subsL G).filter (enP gb Fm Mm n lev p (ρ : ℤ)) := rfl
  rw [eL] at i1 i2
  refine ⟨τ.set eZ (2 ^ G.length), 2 + (6 + (2 + c')), ?_, by nlinarith, by simp [i1], by simpa using i2, ?_,
    by simpa [σ1] using i4, by simp [i5, σ1]⟩
  · rw [enC, den_seq_ok (al_set0 _ _), den_seq_ok hdT, den_seq_ok (al_set0 _ _), hr]
  · intro y hy
    have hy' : y ∉ enBW := by
      intro h; apply hy; simp only [enBW, List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [enW, List.mem_cons, List.not_mem_nil, or_false]; omega
    simp only [enW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    rw [St.set_reg, if_neg hy.2.2.2.1, i3 y hy']
    simp only [σ1, St.set_reg]; rw [if_neg hy.2.2.1, if_neg hy.2.1, if_neg hy.1]

end

end SS.Fast.Impl.HL
