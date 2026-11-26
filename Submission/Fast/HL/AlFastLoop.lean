import Submission.Fast.HL.AlFastPair

/-!
# Fast alias output: the pairing loop

`pvis` is the list of right masks visited for one left mask (two blocks of the sorted right keys);
`pvis_perm` shows it is a permutation of the right masks that pair with it (`qP`).  `pPre_den` computes the
block bounds on the machine, and `pLoop_den` runs the loop over all left masks with saturation at `cap + 1`.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

/-! ## The offset encoding -/

theorem af_enc_off (w W : ℕ) (a : ℤ) (ha : |a| ≤ W) (hW : 2 * W < 2 ^ w) :
    (zenc w a + W) % 2 ^ w = (a + W).toNat := by
  have h1 := abs_le.mp ha
  have hp : (0 : ℤ) < 2 ^ w := by positivity
  apply Int.ofNat.inj
  have hW' : (2 * W : ℤ) < 2 ^ w := by exact_mod_cast hW
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_mod, Nat.cast_add, zenc_cast,
    Int.toNat_of_nonneg (by linarith), Nat.cast_pow, Nat.cast_ofNat, Int.emod_add_emod]
  exact Int.emod_eq_of_lt (by linarith) (by linarith)

theorem af_match_iff (w W : ℕ) (a b T : ℤ) (hw : 3 ≤ w) (ha : |a| ≤ W) (hb : |b| ≤ W) (hW : W ≤ 2 ^ (w - 3))
    (hT : |T| < 2 ^ (w - 1)) : (a + W).toNat = zenc w (T - b + W) ↔ b + a = T := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  have h3 := abs_lt.mp hT
  have e1 : (2 : ℤ) ^ (w - 1) = 4 * 2 ^ (w - 3) := by
    rw [show w - 1 = (w - 3) + 2 by omega, pow_add]; ring
  have e2 : (2 : ℤ) ^ w = 8 * 2 ^ (w - 3) := by
    rw [show w = (w - 3) + 3 by omega, pow_add]; norm_num [show w - 3 + 3 - 3 = w - 3 by omega]; ring
  have hW' : (W : ℤ) ≤ 2 ^ (w - 3) := by exact_mod_cast hW
  constructor
  · intro h
    have hc : ((zenc w (T - b + W) : ℕ) : ℤ) = a + W := by rw [← h, Int.toNat_of_nonneg (by linarith)]
    rw [zenc_cast] at hc
    have hq := Int.emod_add_mul_ediv (T - b + W) (2 ^ w)
    rw [hc] at hq
    set q := (T - b + W) / 2 ^ w
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hq' | hq' | hq'
      · have : (2 : ℤ) ^ w * q ≤ -2 ^ w := by nlinarith
        nlinarith
      · exact hq'
      · have : (2 : ℤ) ^ w ≤ 2 ^ w * q := by nlinarith
        nlinarith
    rw [hq0] at hq; linarith
  · intro h
    rw [show T - b + W = a + W by rw [← h]; ring]
    apply Int.ofNat.inj
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.toNat_of_nonneg (by linarith),
      zenc_of_nonneg w _ (by linarith) (by rw [e2]; linarith)]

/-! ## The visited right masks of one left mask -/

def pL1 (S : List ℕ) (NR SC β : ℕ) : ℕ := if β < SC then flen S (β * SC * NR) else 0
def pN1 (S : List ℕ) (NR SC β γ : ℕ) : ℕ :=
  if β < SC then flen S ((β * SC + γ) * NR) - flen S (β * SC * NR) else 0
def pL2 (S : List ℕ) (NR SC β γ : ℕ) : ℕ := if β < SC then flen S ((β * SC + γ + 1) * NR) else 0
def pN2 (S : List ℕ) (NR SC β γ : ℕ) : ℕ :=
  if β < SC then flen S ((β + 1) * SC * NR) - flen S ((β * SC + γ + 1) * NR) else 0

def pvis (S R : List ℕ) (NR SC β γ : ℕ) : List ℕ :=
  blY S R NR (pL1 S NR SC β) (pN1 S NR SC β γ) ++ blY S R NR (pL2 S NR SC β γ) (pN2 S NR SC β γ)

theorem pvis_len (S R : List ℕ) (NR SC β γ : ℕ) :
    (pvis S R NR SC β γ).length = pN1 S NR SC β γ + pN2 S NR SC β γ := by
  unfold pvis pL1 pN1 pL2 pN2 blY
  split_ifs with h
  · simp only [List.length_append, List.length_map, List.length_take, List.length_drop]
    have a1 := flen_le S ((β * SC + γ) * NR)
    have a2 := flen_le S ((β + 1) * SC * NR)
    unfold flen at a1 a2 ⊢
    omega
  · simp

theorem blY_blk (S R : List ℕ) (NR a b : ℕ) (hs : S.Pairwise (· ≤ ·)) :
    blY S R NR (flen S (a * NR)) (flen S (b * NR) - flen S (a * NR)) = (blkI S NR a b).map (gD R) := by
  unfold blY flen blkI
  rw [blk_pos S hs, List.map_map]; rfl

theorem pvis_perm (w W SC NR : ℕ) (S R RB RC : List ℕ) (fb fc : ℕ → ℤ) (TB TC : ℤ) (x β γ0 : ℕ)
    (hw : 3 ≤ w) (hW : W ≤ 2 ^ (w - 3)) (hSC : SC = 2 * W + 1)
    (hSs : S.Pairwise (· < ·)) (hSm : ∀ k, k ∈ S ↔ k ∈ keyL NR (kvF w W SC RB RC) NR)
    (hNR : R.length = NR) (hRB : ∀ j < NR, gD RB j = zenc w (fb (gD R j)))
    (hRC : ∀ j < NR, gD RC j = zenc w (fc (gD R j)))
    (hbR : ∀ y ∈ R, |fb y| ≤ W) (hcR : ∀ y ∈ R, |fc y| ≤ W) (hbx : |fb x| ≤ W) (hcx : |fc x| ≤ W)
    (hTB : |TB| < 2 ^ (w - 1)) (hTC : |TC| < 2 ^ (w - 1))
    (hβ : β = zenc w (TB - fb x + W)) (hγ : γ0 = zenc w (TC - fc x + W)) :
    (pvis S R NR SC β (if γ0 < SC then γ0 else SC)).Perm (R.filter (qP fb fc TB TC x)) := by
  have h2W : 2 * W < 2 ^ w := by
    have h8 : 2 ^ w = 2 ^ (w - 3) * 2 ^ 3 := by rw [← pow_add]; congr 1; omega
    have : 0 < 2 ^ (w - 3) := by positivity
    rw [h8]; norm_num; omega
  have hSnd : S.Nodup := hSs.imp (fun h => Nat.ne_of_lt h)
  have hSl : S.Pairwise (· ≤ ·) := hSs.imp le_of_lt
  -- the key parts of a right mask
  have hbp : ∀ j < NR, (gD RB j + W) % 2 ^ w = (fb (gD R j) + W).toNat := fun j hj => by
    rw [hRB j hj]; exact af_enc_off w W _ (hbR _ (by rw [gD_eq R j (by omega)]; exact List.getElem_mem _)) h2W
  have hcp : ∀ j < NR, (gD RC j + W) % 2 ^ w = (fc (gD R j) + W).toNat := fun j hj => by
    rw [hRC j hj]; exact af_enc_off w W _ (hcR _ (by rw [gD_eq R j (by omega)]; exact List.getElem_mem _)) h2W
  have hyR : ∀ j < NR, gD R j ∈ R := fun j hj => by rw [gD_eq R j (by omega)]; exact List.getElem_mem _
  set γ := if γ0 < SC then γ0 else SC with hγd
  by_cases hβS : β < SC
  · have e : pvis S R NR SC β γ = (visI S NR (β * SC) (β * SC + γ) (β * SC + γ + 1) ((β + 1) * SC)).map (gD R) := by
      unfold pvis pL1 pN1 pL2 pN2 visI
      simp only [hβS, ↓reduceIte]
      rw [blY_blk S R NR _ _ hSl, blY_blk S R NR _ _ hSl, List.map_append]
    rw [e]
    have hv := visI_perm S NR (kvF w W SC RB RC) NR hSnd hSm le_rfl (β * SC) (β * SC + γ) (β * SC + γ + 1)
      ((β + 1) * SC) (fun j => qP fb fc TB TC x (gD R j)) ?_ ?_
    · refine (hv.map _).trans (List.Perm.of_eq ?_)
      rw [← hNR, filter_gD]
    · intro j hj
      have ecp : (fc (gD R j) + W).toNat < SC := by
        have := abs_le.mp (hcR _ (hyR j hj)); omega
      have hγS : γ ≤ SC := by rw [hγd]; split_ifs <;> omega
      unfold kvF
      rw [hbp j hj, hcp j hj, pk_iff SC _ _ β γ ecp hγS]
      have m1 := af_match_iff w W (fb (gD R j)) (fb x) TB hw (hbR _ (hyR j hj)) hbx hW hTB
      have m2 := af_match_iff w W (fc (gD R j)) (fc x) TC hw (hcR _ (hyR j hj)) hcx hW hTC
      rw [← hβ] at m1; rw [← hγ] at m2
      have m3 : (fc (gD R j) + W).toNat ≠ γ ↔ (fc (gD R j) + W).toNat ≠ γ0 := by
        rw [hγd]; split_ifs with hh
        · exact Iff.rfl
        · constructor
          · intro _ h; omega
          · intro _ h; omega
      rw [m3, m1, ne_eq, m2]
      simp [qP]
    · intro j hj; exact pk_disj SC _ _ β γ
  · have e : pvis S R NR SC β γ = [] := by simp [pvis, pL1, pN1, pL2, pN2, hβS, blY]
    rw [e]
    symm; rw [List.perm_nil, List.filter_eq_nil_iff]
    intro y hy hq
    simp only [qP, Bool.and_eq_true, decide_eq_true_eq] at hq
    have m1 := (af_match_iff w W (fb y) (fb x) TB hw (hbR y hy) hbx hW hTB).mpr hq.1
    have := abs_le.mp (hbR y hy)
    rw [← hβ] at m1; omega


/-! ## One left mask's block bounds on the machine -/

def pPW : List ℕ := lpX :: ypBt :: ypG :: srW

section
variable {E : Env}

theorem pPre_den (τ : St) (LX LB LC S : List ℕ) (t TBe TCe W SC NR K : ℕ) (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hT : τ.reg ypT = t) (ht : t < LX.length) (hLB : LB.length = LX.length) (hLC : LC.length = LX.length)
    (hX : ArrL yaLX LX τ) (hB : ArrL yaLB LB τ) (hC : ArrL yaLC LC τ)
    (hAL : E.A * (LX.length + 1) ≤ 2 ^ (E.w - 1)) (hXw : ∀ v ∈ LX, v < 2 ^ E.w)
    (hTB : τ.reg lpTB = TBe) (hTC : τ.reg lpTC = TCe) (hTBw : TBe < 2 ^ E.w) (hTCw : TCe < 2 ^ E.w)
    (hW : τ.reg zqW = W) (hWw : W < 2 ^ E.w) (hSCr : τ.reg ypSC = SC)
    (hAS : E.A * (2 * S.length + 2) ≤ 2 ^ (E.w - 1)) (hS : ArrL yaRS S τ) (hSs : S.Pairwise (· ≤ ·))
    (hN : τ.reg bN = S.length) (hK : τ.reg bS = K) (hKw : K < 2 ^ E.w) (hSK : S.length < 2 ^ K)
    (hNR : τ.reg lpNR = NR) (hKw2 : (SC * SC + 1) * (NR + 1) < 2 ^ E.w) :
    ∃ τ' c, den E pPre τ = (.ok τ', c) ∧ c ≤ 4 * (43 * K + 7) + 120 ∧ τ'.reg lpX = LX[t] ∧
      τ'.reg ypL1 = pL1 S NR SC (opv E.w .add (opv E.w .sub TBe LB[t]) W) ∧
      τ'.reg ypN1 = pN1 S NR SC (opv E.w .add (opv E.w .sub TBe LB[t]) W)
        (if opv E.w .add (opv E.w .sub TCe LC[t]) W < SC then opv E.w .add (opv E.w .sub TCe LC[t]) W else SC) ∧
      τ'.reg ypL2 = pL2 S NR SC (opv E.w .add (opv E.w .sub TBe LB[t]) W)
        (if opv E.w .add (opv E.w .sub TCe LC[t]) W < SC then opv E.w .add (opv E.w .sub TCe LC[t]) W else SC) ∧
      τ'.reg ypN2 = pN2 S NR SC (opv E.w .add (opv E.w .sub TBe LB[t]) W)
        (if opv E.w .add (opv E.w .sub TCe LC[t]) W < SC then opv E.w .add (opv E.w .sub TCe LC[t]) W else SC) ∧
      (∀ y, y ∉ pPW → τ'.reg y = τ.reg y) ∧ τ'.arr = τ.arr ∧ τ'.pos = τ.pos := by
  set β := opv E.w .add (opv E.w .sub TBe LB[t]) W with hβd
  set γ0 := opv E.w .add (opv E.w .sub TCe LC[t]) W with hγd
  have hβw : β < 2 ^ E.w := by rw [hβd, opv]; exact Nat.mod_lt _ (by positivity)
  have hγw : γ0 < 2 ^ E.w := by rw [hγd, opv]; exact Nat.mod_lt _ (by positivity)
  have htw : t < 2 ^ E.w := lt_trans ht (lt_of_A hA1 hw hAL)
  have hAt : E.A * (τ.reg ypT + 1) ≤ 2 ^ (E.w - 1) := by rw [hT]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAL
  have hxv : τ.arr yaLX (τ.reg ypT) = LX[t] := by rw [hT]; exact hX t ht
  have d1 := al_ldr (E := E) τ lpX yaLX ypT (by rw [hT]; exact htw) hAt (by rw [hxv]; exact hXw _ (List.getElem_mem _))
  rw [hxv] at d1
  set τ1 := τ.set lpX LX[t]
  have r1 : ∀ y, y ≠ lpX → τ1.reg y = τ.reg y := fun y h => by simp [τ1, h]
  have hT1 : τ1.reg ypT = t := by rw [r1 _ (by decide), hT]
  have eB : ev E τ1 (.bin .add (.bin .sub (.r lpTB) (.ld yaLB (.r ypT))) (.r zqW)) = β := by
    have q1 : τ1.reg lpTB = TBe := by rw [r1 _ (by decide), hTB]
    have q2 : τ1.reg zqW = W := by rw [r1 _ (by decide), hW]
    simp only [ev, q1, q2, hT1, Nat.mod_eq_of_lt hTBw, Nat.mod_eq_of_lt hWw, Nat.mod_eq_of_lt htw]
    simp only [τ1, St.set_arr]; rw [hB t (by omega)]
  have sB : sf E τ1 (.bin .add (.bin .sub (.r lpTB) (.ld yaLB (.r ypT))) (.r zqW)) = true := by
    simp only [sf, ev, Bool.true_and, Bool.and_true, decide_eq_true_eq, hT1, Nat.mod_eq_of_lt htw]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAL
  have d2 := den_asg_eq (E := E) (x := ypBt) sB eB hβw
  set τ2 := τ1.set ypBt β
  have r2 : ∀ y, y ≠ lpX → y ≠ ypBt → τ2.reg y = τ.reg y := fun y h1 h2 => by simp [τ2, h2, r1 y h1]
  have hT2 : τ2.reg ypT = t := by rw [r2 _ (by decide) (by decide), hT]
  have eC : ev E τ2 (.bin .add (.bin .sub (.r lpTC) (.ld yaLC (.r ypT))) (.r zqW)) = γ0 := by
    have q1 : τ2.reg lpTC = TCe := by rw [r2 _ (by decide) (by decide), hTC]
    have q2 : τ2.reg zqW = W := by rw [r2 _ (by decide) (by decide), hW]
    simp only [ev, q1, q2, hT2, Nat.mod_eq_of_lt hTCw, Nat.mod_eq_of_lt hWw, Nat.mod_eq_of_lt htw]
    simp only [τ2, τ1, St.set_arr]; rw [hC t (by omega)]
  have sC : sf E τ2 (.bin .add (.bin .sub (.r lpTC) (.ld yaLC (.r ypT))) (.r zqW)) = true := by
    simp only [sf, ev, Bool.true_and, Bool.and_true, decide_eq_true_eq, hT2, Nat.mod_eq_of_lt htw]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAL
  have d3 := den_asg_eq (E := E) (x := ypG) sC eC hγw
  set τ3 := τ2.set ypG γ0
  set γ := if γ0 < SC then γ0 else SC with hγ
  have hSCw : SC < 2 ^ E.w := by
    have h1 : SC ≤ SC * SC + 1 := by
      rcases Nat.eq_zero_or_pos SC with h | h
      · omega
      · have := Nat.le_mul_of_pos_left SC h; omega
    have h2 : SC * SC + 1 ≤ (SC * SC + 1) * (NR + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- the cap of γ
  have hcapG : ∃ c4, den E (.ite (.r ypG) (.r ypSC) .skip (asR ypG ypSC)) τ3 = (.ok (τ3.set ypG γ), c4) ∧ c4 ≤ 6 := by
    have e1 : ev E τ3 (.r ypG) = γ0 := ev_r' (by simp [τ3]) hγw
    have e2 : ev E τ3 (.r ypSC) = SC := ev_r' (by simp [τ3, τ2, τ1, hSCr]) hSCw
    by_cases hg : γ0 < SC
    · refine ⟨_, by rw [al_ite_t rfl rfl (by rw [e1, e2]; exact hg)]; simp only [den, hγ, hg, ↓reduceIte, τ3,
        St.set_set]; rfl, by simp [ecost]⟩
    · have hr : τ3.reg ypSC = SC := by simp [τ3, τ2, τ1, hSCr]
      refine ⟨_, by rw [al_ite_f rfl rfl (by rw [e1, e2]; exact hg), al_movr (E := E) τ3 ypG ypSC
        (by rw [hr]; exact hSCw), hr]; simp only [hγ, hg, ↓reduceIte]; rfl, by simp [ecost]⟩
  obtain ⟨c4, d4, hc4⟩ := hcapG
  set τ4 := τ3.set ypG γ
  have r4 : ∀ y, y ∉ pPW → τ4.reg y = τ.reg y := fun y hy => by
    have h1 : y ≠ lpX := fun h => hy (by simp [pPW, h])
    have h2 : y ≠ ypBt := fun h => hy (by simp [pPW, h])
    have h3 : y ≠ ypG := fun h => hy (by simp [pPW, h])
    simp [τ4, τ3, h3]; exact r2 y h1 h2
  have a4 : τ4.arr = τ.arr := by simp [τ4, τ3, τ2, τ1]
  have p4 : τ4.pos = τ.pos := by simp [τ4, τ3, τ2, τ1]
  have hγS : γ ≤ SC := by rw [hγ]; split_ifs <;> omega
  have b4 : τ4.reg ypBt = β := by simp [τ4, τ3, τ2]
  have g4 : τ4.reg ypG = γ := by simp [τ4]
  have hX4 : τ4.reg lpX = LX[t] := by simp [τ4, τ3, τ2, τ1]
  have rw4 : ∀ y, y ∉ pPW → τ4.reg y = τ.reg y := r4
  have hlpX : lpX ∉ srW := by decide
  by_cases hβS : β < SC
  · obtain ⟨τ5, c5, d5, hc5, l1, n1, l2, n2, f5, a5, p5⟩ := srch_den (E := E) τ4 S K β γ SC NR hA1 hw hAS
      (by intro i hi; rw [a4]; exact hS i hi) hSs (by rw [rw4 _ (by decide), hN]) (by rw [rw4 _ (by decide), hK])
      hKw hSK b4 g4 (by rw [rw4 _ (by decide), hSCr]) (by rw [rw4 _ (by decide), hNR]) hβS hγS hKw2
    have e5 : ev E τ4 (.r ypBt) = β := ev_r' b4 hβw
    have e6 : ev E τ4 (.r ypSC) = SC := ev_r' (by rw [rw4 _ (by decide), hSCr]) hSCw
    refine ⟨τ5, _, by rw [pPre, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4,
      al_ite_t rfl rfl (by rw [e5, e6]; exact hβS), d5], ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [a5, a4], by rw [p5, p4]⟩
    · simp only [ecost] at hc4 ⊢; omega
    · rw [f5 _ hlpX, hX4]
    · rw [l1, pL1]; simp only [hβS, ↓reduceIte]
    · rw [n1, pN1]; simp only [hβS, ↓reduceIte]
    · rw [l2, pL2]; simp only [hβS, ↓reduceIte]
    · rw [n2, pN2]; simp only [hβS, ↓reduceIte]
    · intro y hy
      rw [f5 y (fun h => hy (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))), r4 y hy]
  · have e5 : ev E τ4 (.r ypBt) = β := ev_r' b4 hβw
    have e6 : ev E τ4 (.r ypSC) = SC := ev_r' (by rw [rw4 _ (by decide), hSCr]) hSCw
    have dz : den E zer τ4 = (.ok ((((τ4.set ypL1 0).set ypN1 0).set ypL2 0).set ypN2 0), 8) := by
      simp [zer, den, ev, sf, ecost, cc_one]
    refine ⟨_, _, by rw [pPre, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4,
      al_ite_f rfl rfl (by rw [e5, e6]; exact hβS), dz], ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [a4], by simp [p4]⟩
    · simp only [ecost] at hc4 ⊢; omega
    · simp [hX4]
    · simp [pL1, hβS]
    · simp [pN1, hβS]
    · simp [pL2, hβS]
    · simp [pN2, hβS]
    · intro y hy
      have : y ∉ srW := fun h => hy (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      simp only [srW, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      simp [this.2.2.2.2.2.1, this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2, r4 y hy]

end


/-! ## The loop over the left masks -/

def pSat : Ex := .bin .add (.bin .add (.r lpCnt) (.r ypN1)) (.r ypN2)
def pEm : Cm := .seq (asR ypLo ypL1) (.seq (asR ypLn ypN1) (.seq emB (.seq (asR ypLo ypL2) (.seq (asR ypLn ypN2) emB))))
def pBody : Cm := .seq pPre (.ite (.r zqCap) pSat (.asg lpCnt (.bin .add (.r zqCap) (.k 1))) pEm)
def pLoop : Cm := .rep ypT lpNL pBody

/-- The block-search inputs of left mask `t`. -/
def pBF (w TBe W : ℕ) (LB : List ℕ) (t : ℕ) : ℕ := opv w .add (opv w .sub TBe (gD LB t)) W
def pGF (w TCe W SC : ℕ) (LC : List ℕ) (t : ℕ) : ℕ :=
  if opv w .add (opv w .sub TCe (gD LC t)) W < SC then opv w .add (opv w .sub TCe (gD LC t)) W else SC

def pVy (S R : List ℕ) (NR SC : ℕ) (βF γF : ℕ → ℕ) (s : ℕ) : List ℕ := pvis S R NR SC (βF s) (γF s)
def pV (S R : List ℕ) (NR SC : ℕ) (βF γF : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((List.range t).map fun s => (pVy S R NR SC βF γF s).length).sum
def pEmL (S R LX : List ℕ) (NR SC Fm : ℕ) (βF γF : ℕ → ℕ) (t : ℕ) : List ℕ :=
  (List.range t).flatMap fun s => emL Fm (gD LX s) (pVy S R NR SC βF γF s)

theorem pV_succ (S R : List ℕ) (NR SC : ℕ) (βF γF : ℕ → ℕ) (t : ℕ) :
    pV S R NR SC βF γF (t + 1) = pV S R NR SC βF γF t + (pVy S R NR SC βF γF t).length := by
  simp [pV, List.range_succ]

theorem pEmL_succ (S R LX : List ℕ) (NR SC Fm : ℕ) (βF γF : ℕ → ℕ) (t : ℕ) :
    pEmL S R LX NR SC Fm βF γF (t + 1) = pEmL S R LX NR SC Fm βF γF t ++ emL Fm (gD LX t) (pVy S R NR SC βF γF t) := by
  simp [pEmL, List.range_succ, List.flatMap_append]

theorem pEmL_len (S R LX : List ℕ) (NR SC Fm : ℕ) (βF γF : ℕ → ℕ) (t : ℕ) :
    (pEmL S R LX NR SC Fm βF γF t).length ≤ pV S R NR SC βF γF t := by
  induction t with
  | zero => simp [pEmL, pV]
  | succ t ih =>
    rw [pEmL_succ, pV_succ, List.length_append]
    have := emL_len_le Fm (gD LX t) (pVy S R NR SC βF γF t); omega

theorem pV_mono (S R : List ℕ) (NR SC : ℕ) (βF γF : ℕ → ℕ) (t : ℕ) :
    pV S R NR SC βF γF t ≤ pV S R NR SC βF γF (t + 1) := by rw [pV_succ]; omega

theorem emL_append (Fm x : ℕ) (l1 l2 : List ℕ) : emL Fm x (l1 ++ l2) = emL Fm x l1 ++ emL Fm x l2 := by
  unfold emL; rw [List.filter_append, List.map_append]

theorem pN_le (S : List ℕ) (NR SC β γ : ℕ) :
    pL1 S NR SC β + pN1 S NR SC β γ ≤ S.length ∧ pL2 S NR SC β γ + pN2 S NR SC β γ ≤ S.length ∧
      pN1 S NR SC β γ ≤ S.length ∧ pN2 S NR SC β γ ≤ S.length := by
  unfold pL1 pN1 pL2 pN2
  split_ifs
  · have a1 := flen_le S ((β * SC + γ) * NR)
    have a2 := flen_le S ((β + 1) * SC * NR)
    have a3 := flen_le S (β * SC * NR)
    have a4 := flen_le S ((β * SC + γ + 1) * NR)
    omega
  · simp

def plW : List ℕ := ypT :: lpCnt :: asF :: ypLo :: ypLn :: ypD :: ypK :: lpY :: pPW

/-- The loop invariant after `t` left masks. -/
def PLI (S R LX : List ℕ) (NR SC cap Fm f0 : ℕ) (βF γF : ℕ → ℕ) (σ0 : St) (t : ℕ) (τ : St) : Prop :=
  (pV S R NR SC βF γF t ≤ cap → τ.reg lpCnt = pV S R NR SC βF γF t ∧
      τ.reg asF = f0 + (pEmL S R LX NR SC Fm βF γF t).length ∧
      ∀ i (hi : i < (pEmL S R LX NR SC Fm βF γF t).length),
        τ.arr zaFnd (f0 + i) = (pEmL S R LX NR SC Fm βF γF t)[i]) ∧
    (cap < pV S R NR SC βF γF t → τ.reg lpCnt = cap + 1) ∧
    f0 ≤ τ.reg asF ∧ τ.reg asF ≤ f0 + cap ∧
    (∀ i < f0, τ.arr zaFnd i = σ0.arr zaFnd i) ∧
    (∀ y, y ∉ plW → τ.reg y = σ0.reg y) ∧ (∀ a, a ≠ zaFnd → τ.arr a = σ0.arr a) ∧ τ.pos = σ0.pos

section
variable {E : Env}


theorem af_getElem_congr {l l' : List ℕ} (h : l = l') (i : ℕ) (hi : i < l.length) (hi' : i < l'.length) :
    l[i] = l'[i] := by subst h; rfl

def pEW : List ℕ := [ypLo, ypLn, ypD, ypK, lpY, lpCnt, asF]

theorem pEm_den (τ5 : St) (S R : List ℕ) (NR L1 N1 L2 N2 x Fm c0 f0 : ℕ) (em0 : List ℕ)
    (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w) (hS : ArrL yaRS S τ5) (hR : ArrL yaRX R τ5)
    (hl1 : τ5.reg ypL1 = L1) (hn1 : τ5.reg ypN1 = N1) (hl2 : τ5.reg ypL2 = L2) (hn2 : τ5.reg ypN2 = N2)
    (hNR : τ5.reg lpNR = NR) (hb1 : L1 + N1 ≤ S.length) (hb2 : L2 + N2 ≤ S.length)
    (hNRw : NR < 2 ^ E.w) (hAS : E.A * (S.length + 1) ≤ 2 ^ (E.w - 1)) (hSk : ∀ k ∈ S, k % NR < R.length)
    (hAR : E.A * (R.length + 1) ≤ 2 ^ (E.w - 1)) (hRw : ∀ y ∈ R, y < 2 ^ E.w)
    (hX : τ5.reg lpX = x) (hx : x < 2 ^ E.w) (hF : τ5.reg afF = Fm) (hFw : Fm < 2 ^ E.w)
    (hc0 : τ5.reg lpCnt = c0) (hf0 : τ5.reg asF = f0 + em0.length)
    (he0 : ∀ i (hi : i < em0.length), τ5.arr zaFnd (f0 + i) = em0[i])
    (hcw : c0 + N1 + N2 + 1 < 2 ^ E.w) (hfw : f0 + em0.length + N1 + N2 + 1 < 2 ^ E.w)
    (hAf : E.A * (f0 + em0.length + N1 + N2 + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E pEm τ5 = (.ok τ, c) ∧ c ≤ 60 * (N1 + N2) + 14 ∧ τ.reg lpCnt = c0 + N1 + N2 ∧
      τ.reg asF = f0 + (em0 ++ emL Fm x (blY S R NR L1 N1 ++ blY S R NR L2 N2)).length ∧
      (∀ i (hi : i < (em0 ++ emL Fm x (blY S R NR L1 N1 ++ blY S R NR L2 N2)).length),
        τ.arr zaFnd (f0 + i) = (em0 ++ emL Fm x (blY S R NR L1 N1 ++ blY S R NR L2 N2))[i]) ∧
      (∀ i < f0, τ.arr zaFnd i = τ5.arr zaFnd i) ∧
      (∀ y, y ∉ pEW → τ.reg y = τ5.reg y) ∧ (∀ a, a ≠ zaFnd → τ.arr a = τ5.arr a) ∧ τ.pos = τ5.pos := by
  have hSl : S.length < 2 ^ E.w := lt_of_A hA1 hw hAS
  have d6 := al_movr (E := E) τ5 ypLo ypL1 (by rw [hl1]; omega)
  set τ6 := τ5.set ypLo (τ5.reg ypL1)
  have d7 := al_movr (E := E) τ6 ypLn ypN1 (by simp [τ6, hn1]; omega)
  set τ7 := τ6.set ypLn (τ6.reg ypN1)
  have q7 : ∀ y, y ≠ ypLo → y ≠ ypLn → τ7.reg y = τ5.reg y := fun y h1 h2 => by simp [τ7, τ6, h1, h2]
  have a7 : τ7.arr = τ5.arr := by simp [τ7, τ6]
  obtain ⟨τ8, c8, d8, hc8, eb1, eb2, eb3, eb4, eb5, eb6, eb7⟩ := emB_den (E := E) S R NR L1 N1 x Fm c0 f0 em0 τ7
    hA1 hw (fun i hi => by rw [a7]; exact hS i hi) (fun i hi => by rw [a7]; exact hR i hi)
    (by simp [τ7, τ6, hl1]) (by simp [τ7, τ6, hn1]) (by rw [q7 _ (by decide) (by decide), hNR]) hb1 hNRw hAS hSk
    hAR hRw (by rw [q7 _ (by decide) (by decide), hX]) hx (by rw [q7 _ (by decide) (by decide), hF]) hFw
    (by rw [q7 _ (by decide) (by decide), hc0]) (by rw [q7 _ (by decide) (by decide), hf0])
    (fun i hi => by rw [a7]; exact he0 i hi) (by omega) (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAf)
  set τ8' := τ8.set ypD N1
  have q8 : ∀ y, y ≠ ypD → y ≠ ypK → y ≠ lpY → y ≠ lpCnt → y ≠ asF → τ8'.reg y = τ7.reg y :=
    fun y h1 h2 h3 h4 h5 => by rw [St.set_reg, if_neg h1, eb5 y h1 h2 h3 h4 h5]
  have t8l2 : τ8'.reg ypL2 = L2 := by
    rw [q8 _ (by decide) (by decide) (by decide) (by decide) (by decide), q7 _ (by decide) (by decide), hl2]
  have t8n2 : τ8'.reg ypN2 = N2 := by
    rw [q8 _ (by decide) (by decide) (by decide) (by decide) (by decide), q7 _ (by decide) (by decide), hn2]
  have d9 := al_movr (E := E) τ8' ypLo ypL2 (by rw [t8l2]; omega)
  set τ9 := τ8'.set ypLo (τ8'.reg ypL2)
  have t9 : τ9.reg ypN2 = N2 := by rw [show τ9.reg ypN2 = τ8'.reg ypN2 by simp [τ9], t8n2]
  have d10 := al_movr (E := E) τ9 ypLn ypN2 (by rw [t9]; omega)
  set τ10 := τ9.set ypLn (τ9.reg ypN2)
  have q10 : ∀ y, y ≠ ypLo → y ≠ ypLn → τ10.reg y = τ8'.reg y := fun y h1 h2 => by simp [τ10, τ9, h1, h2]
  have a10 : ∀ a, τ10.arr a = τ8.arr a := fun a => by simp [τ10, τ9, τ8']
  have r10 : ∀ y, y ≠ ypLo → y ≠ ypLn → y ≠ ypD → y ≠ ypK → y ≠ lpY → y ≠ lpCnt → y ≠ asF → τ10.reg y = τ5.reg y :=
    fun y h1 h2 h3 h4 h5 h6 h7 => by rw [q10 y h1 h2, q8 y h3 h4 h5 h6 h7, q7 y h1 h2]
  have t10lo : τ10.reg ypLo = L2 := by rw [show τ10.reg ypLo = τ8'.reg ypL2 by simp [τ10, τ9], t8l2]
  have t10ln : τ10.reg ypLn = N2 := by rw [show τ10.reg ypLn = τ9.reg ypN2 by simp [τ10], t9]
  have hl1' : (em0 ++ emL Fm x (blY S R NR L1 N1)).length ≤ em0.length + N1 := by
    have h1 := emL_len_le Fm x (blY S R NR L1 N1)
    have h2 : (blY S R NR L1 N1).length ≤ N1 := by simp [blY]
    simp only [List.length_append]; omega
  obtain ⟨τ11, c11, d11, hc11, ec1, ec2, ec3, ec4, ec5, ec6, ec7⟩ := emB_den (E := E) S R NR L2 N2 x Fm (c0 + N1) f0
    (em0 ++ emL Fm x (blY S R NR L1 N1)) τ10 hA1 hw (fun i hi => by rw [a10, eb6 _ (by decide), a7]; exact hS i hi)
    (fun i hi => by rw [a10, eb6 _ (by decide), a7]; exact hR i hi) t10lo t10ln
    (by rw [r10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hNR])
    hb2 hNRw hAS hSk hAR hRw
    (by rw [r10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hX]) hx
    (by rw [r10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hF]) hFw
    (by rw [q10 _ (by decide) (by decide)]; simp [τ8', eb1]) (by rw [q10 _ (by decide) (by decide)]; simp [τ8', eb2])
    (fun i hi => by rw [a10]; exact eb3 i hi) (by omega) (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAf)
  refine ⟨τ11.set ypD N2, _, by rw [pEm, den_seq_ok d6, den_seq_ok d7, den_seq_ok d8, den_seq_ok d9,
    den_seq_ok d10, d11], by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [St.set_reg, if_neg (show lpCnt ≠ ypD by decide)]; rw [ec1]; try omega
  · simp only [St.set_reg, if_neg (show asF ≠ ypD by decide)]; rw [ec2, emL_append]; simp
  · intro i hi
    have heq : em0 ++ emL Fm x (blY S R NR L1 N1 ++ blY S R NR L2 N2) =
        em0 ++ emL Fm x (blY S R NR L1 N1) ++ emL Fm x (blY S R NR L2 N2) := by rw [emL_append, List.append_assoc]
    simp only [St.set_arr]
    rw [ec3 i (by rw [← heq]; exact hi)]; exact af_getElem_congr heq.symm i _ hi
  · intro i hi; simp only [St.set_arr]; rw [ec4 i hi, a10, eb4 i hi, a7]
  · intro y hy
    simp only [pEW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hy
    rw [St.set_reg, if_neg h3, ec5 y h3 h4 h5 h6 h7, r10 y h1 h2 h3 h4 h5 h6 h7]
  · intro a h; simp only [St.set_arr]; rw [ec6 a h, a10, eb6 a h, a7]
  · simp only [St.set_pos]; rw [ec7]; simp [τ10, τ9, τ8', eb7, τ7, τ6]

set_option maxHeartbeats 1000000 in
theorem pLoop_den (σ0 : St) (LX LB LC S R : List ℕ) (TBe TCe W SC NR K cap Fm f0 : ℕ)
    (hA1 : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNL : σ0.reg lpNL = LX.length) (hLB : LB.length = LX.length) (hLC : LC.length = LX.length)
    (hX : ArrL yaLX LX σ0) (hB : ArrL yaLB LB σ0) (hC : ArrL yaLC LC σ0)
    (hAL : E.A * (LX.length + 1) ≤ 2 ^ (E.w - 1)) (hXw : ∀ v ∈ LX, v < 2 ^ E.w)
    (hTB : σ0.reg lpTB = TBe) (hTC : σ0.reg lpTC = TCe) (hTBw : TBe < 2 ^ E.w) (hTCw : TCe < 2 ^ E.w)
    (hW : σ0.reg zqW = W) (hWw : W < 2 ^ E.w) (hSCr : σ0.reg ypSC = SC)
    (hAS : E.A * (2 * S.length + 2) ≤ 2 ^ (E.w - 1)) (hS : ArrL yaRS S σ0) (hSs : S.Pairwise (· ≤ ·))
    (hN : σ0.reg bN = S.length) (hK : σ0.reg bS = K) (hKw : K < 2 ^ E.w) (hSK : S.length < 2 ^ K)
    (hNR : σ0.reg lpNR = NR) (hKw2 : (SC * SC + 1) * (NR + 1) < 2 ^ E.w)
    (hR : ArrL yaRX R σ0) (hSk : ∀ k ∈ S, k % NR < R.length) (hAR : E.A * (R.length + 1) ≤ 2 ^ (E.w - 1))
    (hRw : ∀ y ∈ R, y < 2 ^ E.w)
    (hF : σ0.reg afF = Fm) (hFw : Fm < 2 ^ E.w) (hcap : σ0.reg zqCap = cap)
    (hc0 : σ0.reg lpCnt = 0) (hf0 : σ0.reg asF = f0)
    (hcw : cap + 2 * S.length + 2 < 2 ^ E.w) (hfw : f0 + cap + 1 < 2 ^ E.w)
    (hAf : E.A * (f0 + cap + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E pLoop σ0 = (.ok (τ.set ypT LX.length), c) ∧
      c ≤ LX.length * (4 * (43 * K + 7) + 153) + 3 + 60 * (cap + 1) ∧
      PLI S R LX NR SC cap Fm f0 (pBF E.w TBe W LB) (pGF E.w TCe W SC LC) σ0 LX.length τ := by
  set βF := pBF E.w TBe W LB
  set γF := pGF E.w TCe W SC LC
  have hNLw : LX.length < 2 ^ E.w := lt_of_A hA1 hw hAL
  have hSl : S.length < 2 ^ E.w := by omega
  have hAS1 : E.A * (S.length + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAS
  have hNRw : NR < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) hKw2
  have hcapw : cap + 1 < 2 ^ E.w := by omega
  have nz : (2 : ℕ) ≠ 0 := by decide
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_am (E := E) (s := pBody) (c := ypT) (n := lpNL) (σ := σ0)
    (by rw [hNL]; exact hNLw) (4 * (43 * K + 7) + 150) (fun k => 60 * min (pV S R NR SC βF γF k) (cap + 1))
    (PLI S R LX NR SC cap Fm f0 βF γF σ0)
    ⟨fun _ => ⟨by rw [hc0]; rfl, by simp [pEmL, hf0], fun i hi => by simp [pEmL] at hi⟩,
      fun h => by simp [pV] at h, by omega, by omega, fun i _ => rfl, fun y _ => rfl, fun a _ => rfl, rfl⟩
    (fun k hk τ hI => by
      rw [hNL] at hk
      obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hI
      set τ' := τ.set ypT k
      have r' : ∀ y, y ∉ plW → τ'.reg y = σ0.reg y := fun y hy => by
        have : y ≠ ypT := fun h => hy (by simp [plW, h])
        simp [τ', this, i6 y hy]
      have a' : ∀ a, a ≠ zaFnd → τ'.arr a = σ0.arr a := fun a h => by simp [τ', i7 a h]
      have ar : ∀ a l, a ≠ zaFnd → ArrL a l σ0 → ArrL a l τ' := fun a l h hl i hi => by rw [a' a h]; exact hl i hi
      obtain ⟨τ5, c5, d5, hc5, x5, l15, n15, l25, n25, f5, a5, p5⟩ := pPre_den (E := E) τ' LX LB LC S k TBe TCe W SC
        NR K hA1 hw (by simp [τ']) hk hLB hLC (ar _ _ (by decide) hX) (ar _ _ (by decide) hB) (ar _ _ (by decide) hC)
        hAL hXw (by rw [r' _ (by decide), hTB]) (by rw [r' _ (by decide), hTC]) hTBw hTCw (by rw [r' _ (by decide), hW])
        hWw (by rw [r' _ (by decide), hSCr]) hAS (ar _ _ (by decide) hS) hSs (by rw [r' _ (by decide), hN])
        (by rw [r' _ (by decide), hK]) hKw hSK (by rw [r' _ (by decide), hNR]) hKw2
      have eβ : opv E.w .add (opv E.w .sub TBe LB[k]) W = βF k := by
        simp only [βF, pBF]; rw [gD_eq LB k (by omega)]
      have eγ : (if opv E.w .add (opv E.w .sub TCe LC[k]) W < SC then opv E.w .add (opv E.w .sub TCe LC[k]) W else SC)
          = γF k := by simp only [γF, pGF]; rw [gD_eq LC k (by omega)]
      rw [eβ] at l15 n15 l25 n25; rw [eγ] at n15 l25 n25
      have hb := pN_le S NR SC (βF k) (γF k)
      have hlen : (pVy S R NR SC βF γF k).length = pN1 S NR SC (βF k) (γF k) + pN2 S NR SC (βF k) (γF k) :=
        pvis_len S R NR SC (βF k) (γF k)
      have r5 : ∀ y, y ∉ plW → τ5.reg y = σ0.reg y := fun y hy => by
        rw [f5 y (fun h => hy (by simp only [plW, List.mem_cons] at h ⊢; tauto))]; exact r' y hy
      have a5' : ∀ a, a ≠ zaFnd → τ5.arr a = σ0.arr a := fun a h => by rw [a5]; exact a' a h
      have c5' : τ5.reg lpCnt = τ.reg lpCnt := by rw [f5 _ (by decide)]; simp [τ']
      have f5' : τ5.reg asF = τ.reg asF := by rw [f5 _ (by decide)]; simp [τ']
      have hcnt : τ.reg lpCnt ≤ cap + 1 := by
        by_cases hv : pV S R NR SC βF γF k ≤ cap
        · rw [(i1 hv).1]; omega
        · rw [i2 (by omega)]
      have e1 : ev E τ5 (.r zqCap) = cap := ev_r' (by rw [r5 _ (by decide), hcap]) (by omega)
      have e2 : ev E τ5 pSat = τ.reg lpCnt + pN1 S NR SC (βF k) (γF k) + pN2 S NR SC (βF k) (γF k) :=
        ev_add (ev_add (ev_r' c5' (by omega)) (ev_r' n15 (by omega)) (by omega)) (ev_r' n25 (by omega)) (by omega)
      have hVs := pV_succ S R NR SC βF γF k
      by_cases hsat : cap < τ.reg lpCnt + pN1 S NR SC (βF k) (γF k) + pN2 S NR SC (βF k) (γF k)
      · -- saturate
        have d6 := den_asg_eq (E := E) (x := lpCnt) (e := .bin .add (.r zqCap) (.k 1)) (σ := τ5) rfl
          (ev_add e1 (ev_k (by omega)) hcapw) hcapw
        refine ⟨_, _, by rw [pBody, den_seq_ok d5, al_ite_t rfl rfl (by rw [e1, e2]; exact hsat), d6], ?_, ?_⟩
        · have hm : min (pV S R NR SC βF γF k) (cap + 1) ≤ min (pV S R NR SC βF γF (k + 1)) (cap + 1) :=
            min_le_min_right _ (pV_mono _ _ _ _ _ _ _)
          simp only [pSat, ecost, cc_one]; omega
        · have hv1 : cap < pV S R NR SC βF γF (k + 1) := by
            by_cases hv : pV S R NR SC βF γF k ≤ cap
            · rw [(i1 hv).1] at hsat; omega
            · omega
          refine ⟨fun h => absurd h (by omega), fun _ => by simp, by simp [f5']; exact i3,
            by simp [f5']; exact i4, fun i hi => by simp [a5]; exact i5 i hi, ?_, fun a h => by simp [a5' a h],
            by simp [p5, τ', i8]⟩
          intro y hy
          have : y ≠ lpCnt := fun h => hy (by simp [plW, h])
          simp [this, r5 y hy]
      · -- emit both blocks
        have hv : pV S R NR SC βF γF k ≤ cap := by
          by_contra hv; rw [i2 (by omega)] at hsat; omega
        obtain ⟨g1, g2, g3⟩ := i1 hv
        rw [g1] at hsat
        have hel := pEmL_len S R LX NR SC Fm βF γF k
        have hxk : LX[k] < 2 ^ E.w := hXw _ (List.getElem_mem _)
        obtain ⟨τ6, c6, d6, hc6, u1, u2, u3, u4, u5, u6, u7⟩ := pEm_den (E := E) τ5 S R NR
          (pL1 S NR SC (βF k)) (pN1 S NR SC (βF k) (γF k)) (pL2 S NR SC (βF k) (γF k)) (pN2 S NR SC (βF k) (γF k))
          LX[k] Fm (pV S R NR SC βF γF k) f0 (pEmL S R LX NR SC Fm βF γF k) hA1 hw
          (fun i hi => by rw [a5' _ (by decide)]; exact hS i hi) (fun i hi => by rw [a5' _ (by decide)]; exact hR i hi)
          l15 n15 l25 n25 (by rw [r5 _ (by decide), hNR]) hb.1 hb.2.1 hNRw hAS1 hSk hAR hRw x5 hxk
          (by rw [r5 _ (by decide), hF]) hFw (by rw [c5', g1]) (by rw [f5', g2]) (fun i hi => by rw [a5]; exact g3 i hi)
          (by omega) (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAf)
        have hEm : pEmL S R LX NR SC Fm βF γF (k + 1) = pEmL S R LX NR SC Fm βF γF k ++
            emL Fm LX[k] (blY S R NR (pL1 S NR SC (βF k)) (pN1 S NR SC (βF k) (γF k)) ++
              blY S R NR (pL2 S NR SC (βF k) (γF k)) (pN2 S NR SC (βF k) (γF k))) := by
          rw [pEmL_succ, gD_eq LX k hk]; rfl
        have hV1 : pV S R NR SC βF γF (k + 1) =
            pV S R NR SC βF γF k + pN1 S NR SC (βF k) (γF k) + pN2 S NR SC (βF k) (γF k) := by rw [hVs, hlen]; omega
        refine ⟨τ6, _, by rw [pBody, den_seq_ok d5, al_ite_f rfl rfl (by rw [e1, e2, g1]; exact hsat), d6], ?_, ?_⟩
        · have hm1 : min (pV S R NR SC βF γF k) (cap + 1) = pV S R NR SC βF γF k := min_eq_left (by omega)
          have hm2 : min (pV S R NR SC βF γF (k + 1)) (cap + 1) = pV S R NR SC βF γF (k + 1) := min_eq_left (by omega)
          rw [hm1, hm2, hV1]
          simp only [pSat, ecost] at hc5 ⊢
          omega
        · have hl1 := pEmL_len S R LX NR SC Fm βF γF (k + 1)
          have hc11 : τ6.reg lpCnt = pV S R NR SC βF γF (k + 1) := by rw [u1, hV1]
          have hf11 : τ6.reg asF = f0 + (pEmL S R LX NR SC Fm βF γF (k + 1)).length := by rw [u2, hEm]
          refine ⟨fun _ => ⟨hc11, hf11, fun i hi => ?_⟩, fun h => by omega, by rw [hf11]; omega, by rw [hf11]; omega,
            fun i hi => ?_, ?_, fun a h => ?_, ?_⟩
          · rw [u3 i (by rw [← hEm]; exact hi)]; exact af_getElem_congr hEm.symm i _ hi
          · rw [u4 i hi, a5]; exact i5 i hi
          · intro y hy
            have hsub : y ∉ pEW := by
              intro h; apply hy
              simp only [pEW, plW, pPW, srW, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega
            rw [u5 y hsub]; exact r5 y hy
          · rw [u6 a h]; exact a5' a h
          · rw [u7, p5]; simp [τ', i8])
  rw [hNL] at hr hc hI
  refine ⟨τ, c', hr, ?_, hI⟩
  have : min (pV S R NR SC βF γF LX.length) (cap + 1) ≤ cap + 1 := min_le_right _ _
  have h0 : pV S R NR SC βF γF 0 = 0 := by simp [pV]
  rw [h0, Nat.zero_min, show 4 * (43 * K + 7) + 150 + 3 = 4 * (43 * K + 7) + 153 by omega] at hc; omega

end

end SS.Fast.Impl.HL
