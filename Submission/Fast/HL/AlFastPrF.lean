import Submission.Fast.HL.AlFastLen

/-!
# Fast alias output: the pairing routine

`prF` keys the right masks by their two weights, sorts the keys, runs the saturating loop `pLoop` over the left
masks, and drops the appended masks when the count went over the cap. `prF_den`: the count is `pcntL` and the
appended masks are a permutation of `pfndL`.
-/

open Finset

namespace SS.Fast.Impl.HL

open SS.Fast

def prF : Cm :=
  .seq (.asg ypSC (.bin .add (.bin .mul (.k 2) (.r zqW)) (.k 1))) (.seq rkC (.seq (asR oN lpNR)
  (.seq (sortDD yaRK yaRS) (.seq (asR bN oL) (.seq (.asg bS (.bin .add (.r afN) (.k 1)))
  (.seq (.asg lpCnt (.k 0)) (.seq pLoop (.ite (.r zqCap) (.r lpCnt) (asR asF zqF0) .skip))))))))

theorem gD_map (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < l.length) : gD (l.map f) i = f (gD l i) := by
  rw [gD_eq _ _ (by simpa using hi), gD_eq _ _ hi, List.getElem_map]

/-- The visited right masks of one left mask, as a function of the mask. -/
def pfX (w W SC NR : ℕ) (S R : List ℕ) (fb fc : ℕ → ℤ) (TB TC : ℤ) (x : ℕ) : List ℕ :=
  pvis S R NR SC (zenc w (TB - fb x + W))
    (if zenc w (TC - fc x + W) < SC then zenc w (TC - fc x + W) else SC)

theorem pVy_eq (w W SC NR : ℕ) (S R LL : List ℕ) (fb fc : ℕ → ℤ) (TB TC : ℤ) (hWw : W < 2 ^ w) (s : ℕ)
    (hs : s < LL.length) :
    pVy S R NR SC (pBF w (zenc w TB) W (LL.map fun x => zenc w (fb x)))
      (pGF w (zenc w TC) W SC (LL.map fun x => zenc w (fc x))) s = pfX w W SC NR S R fb fc TB TC (gD LL s) := by
  unfold pVy pBF pGF pfX
  rw [gD_map _ _ _ hs, gD_map _ _ _ hs, zenc_sub, zenc_sub, ← zenc_natCast w W hWw, zenc_add, zenc_add,
    zenc_natCast w W hWw]

section
variable {E : Env}

theorem prF_den (σ : St) (LL RL : List ℕ) (fb fc : ℕ → ℤ) (TB TC : ℤ) (W cap Fm f0 n : ℕ)
    (hA1 : 1 ≤ E.A) (hw : 3 ≤ E.w)
    (hLX : ArrL yaLX LL σ) (hLB : ArrL yaLB (LL.map fun x => zenc E.w (fb x)) σ)
    (hLC : ArrL yaLC (LL.map fun x => zenc E.w (fc x)) σ)
    (hRX : ArrL yaRX RL σ) (hRB : ArrL yaRB (RL.map fun x => zenc E.w (fb x)) σ)
    (hRC : ArrL yaRC (RL.map fun x => zenc E.w (fc x)) σ)
    (hNL : σ.reg lpNL = LL.length) (hNR : σ.reg lpNR = RL.length)
    (hTB : σ.reg lpTB = zenc E.w TB) (hTC : σ.reg lpTC = zenc E.w TC)
    (hTBb : |TB| < 2 ^ (E.w - 1)) (hTCb : |TC| < 2 ^ (E.w - 1))
    (hW : σ.reg zqW = W) (hW3 : W ≤ 2 ^ (E.w - 3))
    (hbL : ∀ x ∈ LL, |fb x| ≤ W ∧ |fc x| ≤ W) (hbR : ∀ y ∈ RL, |fb y| ≤ W ∧ |fc y| ≤ W)
    (hKw : ((2 * W + 1) * (2 * W + 1) + 1) * (cap + 1) < 2 ^ E.w)
    (hN : σ.reg afN = n) (hRn : RL.length < 2 ^ (n + 1)) (hnw : n + 1 < 2 ^ E.w)
    (hF : σ.reg afF = Fm) (hFw : Fm < 2 ^ E.w)
    (hcap : σ.reg zqCap = cap) (hf0 : σ.reg asF = f0) (hz0 : σ.reg zqF0 = f0)
    (hLc : LL.length ≤ cap) (hRc : RL.length ≤ cap)
    (hAc : E.A * (4 * cap + 4) ≤ 2 ^ (E.w - 1))
    (hfw : f0 + cap + 1 < 2 ^ E.w) (hAf : E.A * (f0 + cap + 1) ≤ 2 ^ (E.w - 1))
    (hLw : ∀ v ∈ LL, v < 2 ^ E.w) (hRw : ∀ y ∈ RL, y < 2 ^ E.w) :
    ∃ τ c, ∃ L' : List ℕ, den E prF σ = (.ok τ, c) ∧
      c ≤ 40 * RL.length + 350 * (RL.length * (n + 1) + 1) + LL.length * (172 * (n + 1) + 181) + 60 * cap + 100 ∧
      L'.Perm (pfndL fb fc TB TC Fm LL RL) ∧
      (pcntL fb fc TB TC LL RL ≤ cap → τ.reg asF = f0 + L'.length ∧
        ∀ i (hi : i < L'.length), τ.arr zaFnd (f0 + i) = L'[i]) ∧
      (cap < pcntL fb fc TB TC LL RL → τ.reg asF = f0) ∧
      (∀ i < f0, τ.arr zaFnd i = σ.arr zaFnd i) := by
  set SC := 2 * W + 1 with hSCd
  set NR := RL.length with hNRd
  set RB := RL.map fun x => zenc E.w (fb x) with hRBd
  set RC := RL.map fun x => zenc E.w (fc x) with hRCd
  have hw1 : 1 ≤ E.w := by omega
  have h2w : 2 < 2 ^ E.w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 ≤ E.w by omega); omega
  have hSCw : SC * SC < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) hKw
  have hSw : SC < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_self SC) hSCw
  have hWw : W < 2 ^ E.w := by omega
  have hKw2 : (SC * SC + 1) * (NR + 1) < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hKw
  have hcapw : cap < 2 ^ E.w := by omega
  have hA2 : E.A * (2 * cap + 2) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAc
  have hAN : E.A * (NR + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAc
  have hAL : E.A * (LL.length + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAc
  have h2W : 2 * W < 2 ^ E.w := by omega
  have hc4w : 4 * cap + 3 < 2 ^ E.w := lt_of_A hA1 hw1 (show E.A * (4 * cap + 3 + 1) ≤ _ from hAc)
  -- SC
  have hv1 : ev E σ (.bin .add (.bin .mul (.k 2) (.r zqW)) (.k 1)) = SC :=
    ev_add (ev_mul (ev_k h2w) (ev_r' hW hWw) (by omega)) (ev_k (by omega)) (by omega)
  have hd1 := den_asg_eq (E := E) (x := ypSC) (σ := σ) rfl hv1 hSw
  set τ1 := σ.set ypSC SC
  have r1 : ∀ y, y ≠ ypSC → τ1.reg y = σ.reg y := fun y h => by simp [τ1, h]
  -- keys
  obtain ⟨τ2, c2, hd2, hc2, ar2, r2, a2, -⟩ := rkC_den (E := E) τ1 RB RC W SC NR hA1 hw1 hRB hRC
    (by rw [r1 _ (by decide), hNR]) (by rw [hRBd, List.length_map]) (by rw [hRCd, List.length_map]) (by rw [r1 _ (by decide), hW]) hWw (by simp [τ1])
    (fun v hv => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      rw [af_enc_off E.w W _ (hbR y hy).1 h2W]; have := abs_le.mp (hbR y hy).1; omega)
    (fun v hv => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      rw [af_enc_off E.w W _ (hbR y hy).2 h2W]; have := abs_le.mp (hbR y hy).2; omega)
    hKw2 hAN (fun v hv => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hv; exact zenc_lt _ _)
    (fun v hv => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hv; exact zenc_lt _ _)
  have r2' : ∀ y, y ≠ ypI → y ≠ ypSC → τ2.reg y = σ.reg y := fun y h1 h2 => by rw [r2 y h1, r1 y h2]
  have hd3 := al_movr (E := E) τ2 oN lpNR (by rw [r2' _ (by decide) (by decide), hNR]; omega)
  rw [r2' lpNR (by decide) (by decide), hNR] at hd3
  set τ3 := τ2.set oN NR
  obtain ⟨τ4, c4, hd4, hc4, ⟨S, arS, hoL, hSs, hSm⟩, r4, a4, -⟩ := sortDD_den (E := E) yaRK yaRS
    (keyL NR (kvF E.w W SC RB RC) NR) τ3 (by decide) hA1 hw1
    (by simp only [keyL, List.length_map, List.length_range]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAc)
    (fun i hi => by simp only [τ3, St.set_arr]; exact ar2 i hi) (by simp [τ3, keyL])
  have hSnd : S.Nodup := hSs.imp (fun h => Nat.ne_of_lt h)
  have hSlen : S.length = NR := by
    have := (List.perm_ext_iff_of_nodup hSnd (keyL_nodup _ _ _ le_rfl)).mpr hSm
    rw [this.length_eq]; simp [keyL]
  have r4' : ∀ y, (y < oW ∨ oL < y) → y ≠ oN → y ≠ ypI → y ≠ ypSC → τ4.reg y = σ.reg y :=
    fun y h1 h2 h3 h4 => by rw [r4 y h1]; simp only [τ3, St.set_reg]; rw [if_neg h2, r2' y h3 h4]
  have hd5 := al_movr (E := E) τ4 bN oL (by rw [hoL, hSlen]; omega)
  rw [hoL, hSlen] at hd5
  set τ5 := τ4.set bN NR
  have hv6 : ev E τ5 (.bin .add (.r afN) (.k 1)) = n + 1 :=
    ev_add (ev_r' (by simp only [τ5, St.set_reg]; rw [if_neg (by decide), r4' _ (by decide) (by decide) (by decide)
      (by decide), hN]) (by omega)) (ev_k (by omega)) hnw
  have hd6 := den_asg_eq (E := E) (x := bS) (σ := τ5) rfl hv6 hnw
  set τ6 := τ5.set bS (n + 1)
  have hd7 := al_set0 (E := E) τ6 lpCnt
  set τ7 := τ6.set lpCnt 0
  have r7 : ∀ y, (y < oW ∨ oL < y) → y ≠ oN → y ≠ ypI → y ≠ ypSC → y ≠ bN → y ≠ bS → y ≠ lpCnt →
      τ7.reg y = σ.reg y := fun y h1 h2 h3 h4 h5 h6 h7 => by
    simp only [τ7, τ6, τ5, St.set_reg]; rw [if_neg h7, if_neg h6, if_neg h5, r4' y h1 h2 h3 h4]
  have a7 : ∀ a, a ≠ yaRK → a ≠ yaRS → τ7.arr a = σ.arr a := fun a h1 h2 => by
    simp only [τ7, τ6, τ5, St.set_arr]; rw [a4 a h1 h2]; simp only [τ3, St.set_arr]; rw [a2 a h1]; rfl
  have ar7 : ∀ a l, a ≠ yaRK → a ≠ yaRS → ArrL a l σ → ArrL a l τ7 := fun a l h1 h2 hl i hi => by
    rw [a7 a h1 h2]; exact hl i hi
  have hSk : ∀ k ∈ S, k % NR < RL.length := fun k hk => by
    obtain ⟨j, hj, rfl⟩ := mem_keyL_lt _ _ _ k ((hSm k).mp hk)
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]; exact hj
  have hSK : S.length < 2 ^ (n + 1) := by rw [hSlen]; exact hRn
  obtain ⟨τ8, c8, hd8, hc8, hI⟩ := pLoop_den (E := E) τ7 LL (LL.map fun x => zenc E.w (fb x))
    (LL.map fun x => zenc E.w (fc x)) S RL (zenc E.w TB) (zenc E.w TC) W SC NR (n + 1) cap Fm f0 hA1 hw1
    (by rw [r7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hNL])
    (by simp) (by simp) (ar7 _ _ (by decide) (by decide) hLX) (ar7 _ _ (by decide) (by decide) hLB)
    (ar7 _ _ (by decide) (by decide) hLC) hAL hLw
    (by rw [r7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hTB])
    (by rw [r7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hTC])
    (zenc_lt _ _) (zenc_lt _ _)
    (by rw [r7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hW]) hWw
    (by simp [τ7, τ6, τ5]; rw [r4 _ (by decide)]; simp [τ3]; rw [r2 _ (by decide)]; simp [τ1])
    (by rw [hSlen]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hA2)
    (fun i hi => by simp only [τ7, τ6, τ5, St.set_arr]; exact arS i hi) (hSs.imp le_of_lt)
    (by simp [τ7, τ6, τ5, hSlen]) (by simp [τ7, τ6]) hnw hSK
    (by rw [r7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hNR])
    hKw2 (ar7 _ _ (by decide) (by decide) hRX) hSk hAN hRw
    (by rw [r7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hF]) hFw
    (by rw [r7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcap])
    (by simp [τ7]) (by rw [r7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hf0])
    (by rw [hSlen]; omega) hfw hAf
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, -⟩ := hI
  -- the math
  set βF := pBF E.w (zenc E.w TB) W (LL.map fun x => zenc E.w (fb x))
  set γF := pGF E.w (zenc E.w TC) W SC (LL.map fun x => zenc E.w (fc x))
  set pf := pfX E.w W SC NR S RL fb fc TB TC
  have hpf : ∀ x ∈ LL, (pf x).Perm (RL.filter (qP fb fc TB TC x)) := fun x hx =>
    pvis_perm E.w W SC NR S RL RB RC fb fc TB TC x _ _ hw hW3 rfl hSs hSm rfl
      (fun j hj => by rw [hRBd, gD_map _ _ _ hj]) (fun j hj => by rw [hRCd, gD_map _ _ _ hj])
      (fun y hy => (hbR y hy).1) (fun y hy => (hbR y hy).2) (hbL x hx).1 (hbL x hx).2 hTBb hTCb rfl rfl
  have eV : pV S RL NR SC βF γF LL.length = pcntL fb fc TB TC LL RL := by
    rw [← cntPerm_eq fb fc TB TC LL RL pf hpf]
    unfold pV
    conv_rhs => rw [← map_gD_range LL, List.map_map]
    congr 1; apply List.map_congr_left; intro s hs
    simp only [Function.comp]; rw [pVy_eq E.w W SC NR S RL LL fb fc TB TC hWw s (List.mem_range.mp hs)]
  have eE : pEmL S RL LL NR SC Fm βF γF LL.length = LL.flatMap fun x => emL Fm x (pf x) := by
    unfold pEmL
    rw [← flatMap_range_gD LL (fun x => emL Fm x (pf x))]
    apply List.flatMap_congr; intro s hs
    rw [pVy_eq E.w W SC NR S RL LL fb fc TB TC hWw s (List.mem_range.mp hs)]
  have hperm := found_perm fb fc TB TC Fm LL RL pf hpf
  rw [← eE] at hperm
  set L' := pEmL S RL LL NR SC Fm βF γF LL.length
  -- the final test
  have q8 : ∀ y, y ∉ plW → (τ8.set ypT LL.length).reg y = τ7.reg y := fun y hy => by
    have : y ≠ ypT := fun h => hy (by simp [plW, h])
    simp [this, i6 y hy]
  have hz8 : (τ8.set ypT LL.length).reg zqF0 = f0 := by
    rw [q8 _ (by decide), r7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz0]
  have hc8' : (τ8.set ypT LL.length).reg zqCap = cap := by
    rw [q8 _ (by decide), r7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcap]
  have hpl := pfndL_le_pcntL fb fc TB TC Fm RL LL
  have hlen := hperm.length_eq
  have hcost0 : c2 + c4 + c8 ≤ 40 * NR + 350 * (NR * (n + 1) + 1) + LL.length * (172 * (n + 1) + 181) + 60 * cap + 66 := by
    have hlog : Nat.log 2 (keyL NR (kvF E.w W SC RB RC) NR).length ≤ n := by
      simp only [keyL, List.length_map, List.length_range]
      rcases Nat.eq_zero_or_pos NR with h0 | h0
      · rw [h0]; simp
      · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hRn)
    have e4 : (keyL NR (kvF E.w W SC RB RC) NR).length = NR := by simp [keyL]
    rw [e4] at hc4 hlog
    have m4 : NR * (Nat.log 2 NR + 1) ≤ NR * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    have m8 : LL.length * (4 * (43 * (n + 1) + 7) + 153) = LL.length * (172 * (n + 1) + 181) := by ring_nf
    omega
  by_cases hg : pcntL fb fc TB TC LL RL ≤ cap
  · obtain ⟨g1, g2, g3⟩ := i1 (by rw [eV]; exact hg)
    have hd9 := al_ite_rr_f (E := E) (a := zqCap) (b := lpCnt) (s := asR asF zqF0) (t := .skip)
      (σ := τ8.set ypT LL.length) (by rw [hc8']; exact hcapw)
      (by rw [show (τ8.set ypT LL.length).reg lpCnt = τ8.reg lpCnt by simp, g1, eV]; omega)
      (by rw [hc8', show (τ8.set ypT LL.length).reg lpCnt = τ8.reg lpCnt by simp, g1, eV]; omega)
    have hden : den E prF σ = (.ok (τ8.set ypT LL.length), (den E prF σ).2) := by
      conv_lhs => rw [prF, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5,
        den_seq_ok hd6, den_seq_ok hd7, den_seq_ok hd8, hd9, den_skip']
      conv_rhs => rw [prF, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5,
        den_seq_ok hd6, den_seq_ok hd7, den_seq_ok hd8, hd9, den_skip']
    refine ⟨τ8.set ypT LL.length, (den E prF σ).2, L', hden, ?_, hperm,
      fun _ => ⟨by simp [g2], fun i hi => by simp [g3 i hi]⟩,
      fun h => absurd h (by omega), fun i hi => by simp [i5 i hi]; rw [a7 _ (by decide) (by decide)]⟩
    rw [prF, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5, den_seq_ok hd6,
      den_seq_ok hd7, den_seq_ok hd8, hd9, den_skip']
    simp only [ecost, cc]; norm_num; omega
  · have hcnt : τ8.reg lpCnt = cap + 1 := i2 (by rw [eV]; omega)
    have hd9 := al_ite_rr_t (E := E) (a := zqCap) (b := lpCnt) (s := asR asF zqF0) (t := .skip)
      (σ := τ8.set ypT LL.length) (by rw [hc8']; exact hcapw)
      (by rw [show (τ8.set ypT LL.length).reg lpCnt = τ8.reg lpCnt by simp, hcnt]; omega)
      (by rw [hc8', show (τ8.set ypT LL.length).reg lpCnt = τ8.reg lpCnt by simp, hcnt]; omega)
    have hd10 := al_movr (E := E) (τ8.set ypT LL.length) asF zqF0 (by rw [hz8]; omega)
    rw [hz8] at hd10
    have hden : den E prF σ = (.ok ((τ8.set ypT LL.length).set asF f0), (den E prF σ).2) := by
      conv_lhs => rw [prF, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5,
        den_seq_ok hd6, den_seq_ok hd7, den_seq_ok hd8, hd9, hd10]
      conv_rhs => rw [prF, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5,
        den_seq_ok hd6, den_seq_ok hd7, den_seq_ok hd8, hd9, hd10]
    refine ⟨(τ8.set ypT LL.length).set asF f0, (den E prF σ).2, L', hden, ?_, hperm, fun h => absurd h hg,
      fun _ => by simp, fun i hi => by simp [i5 i hi]; rw [a7 _ (by decide) (by decide)]⟩
    rw [prF, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, den_seq_ok hd4, den_seq_ok hd5, den_seq_ok hd6,
      den_seq_ok hd7, den_seq_ok hd8, hd9, hd10]
    simp only [ecost, cc]; norm_num; omega

end
end SS.Fast.Impl.HL
