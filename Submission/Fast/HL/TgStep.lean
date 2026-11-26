import Submission.Fast.HL.TgStage

/-!
# One carry stage of the per-target routine

`tgSt`: set the stage count, the carry target `T = t % P + r P` and `t`, run the stage, then append its found
masks (masked to `n` bits) to the accumulated list.  `tg_st_den`: the stage reads the words of `stage … out`,
its result is the set of the appended masks, and only the stage's and the copy's registers change.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

def tgSt (oc : Cm) (aFnd : ℕ) : Cm :=
  .seq (.asg asN (.r svN)) (.seq (.asg zqT (.bin .add (.r tgTm) (.bin .mul (.r tgR) (.r svP))))
    (.seq (.asg zqt (.r tgt)) (.seq (stageC 1440 oc) (.seq (tgCp aFnd) (.asg tgL (.bin .add (.r tgL) (.r asF)))))))

/-- Registers a stage step leaves alone. -/
def tgFr (y : ℕ) : Prop := y < 400 ∨ (406 < y ∧ y < 600) ∨ (622 < y ∧ y < 904) ∨ (905 < y ∧ y < 909) ∨ (910 < y ∧ y < 1300) ∨
  (1500 ≤ y ∧ y < 1600) ∨ (1700 ≤ y ∧ y ≠ 1702 ∧ y ≠ 1703)

/-- Where an output routine may write (registers and arrays). -/
def tgOR (y : ℕ) : Prop := (600 ≤ y ∧ y < 623) ∨ (1300 ≤ y ∧ y < 1500) ∨ (1600 ≤ y ∧ y < 1700)

/-- The cost bound of a stage (`stageC_den`). -/
def tgSB (n m h K Lc R N Cout : ℕ) : ℕ :=
  N * ((m * (50 * n + 23 * K + 203) + 40 * n + 2 * (15 * Lc + 23 * K + 40) + K * (40 * R + 63) + 200) +
    Cout + 7) + 10

theorem tg_st_nwr (oc : Cm) (hwO : ∀ y ∈ wr oc, tgOR y) (y : ℕ) (h1 : ¬ tgSW y) (h2 : ¬ tgOR y) :
    y ∉ wr (stageC 1440 oc) := fun h => by
  rcases tg_stage_wr oc y h with h | h
  · exact h1 h
  · exact h2 (hwO y h)

theorem tg_st_nsa (oc : Cm) (hsO : ∀ a ∈ sa oc, tgOR a) (a : ℕ) (h2 : ¬ tgOR a) (h3 : a ≠ 1440) :
    a ∉ sa (stageC 1440 oc) := fun h => by
  rcases tg_stage_sa oc a h with h | h
  · exact h3 (tg_trial_sa a h)
  · exact h2 (hsO a h)

theorem oKeep_trial {n : ℕ} {E : Env} {m h cap W : ℕ} {c : Fin n → ℤ} {P t T : ℤ} :
    ∀ σ τ, oKeep E m h cap W c P t T σ → (∀ y, y ∉ wr (trialC 1440) → τ.reg y = σ.reg y) →
      (∀ a, a ≠ 1440 → τ.arr a = σ.arr a) → oKeep E m h cap W c P t T τ := by
  intro σ' τ' hK' hr ha
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hK'
  refine ⟨by rw [hr _ (zq_nwr 1440 _ (by omega) (by omega)), k1], by rw [hr _ (zq_nwr 1440 _ (by omega) (by omega)), k2],
    by rw [hr _ (zq_nwr 1440 _ (by omega) (by omega)), k3], by rw [hr _ (zq_nwr 1440 _ (by omega) (by omega)), k4],
    by rw [hr _ (zq_nwr 1440 _ (by omega) (by omega)), k5],
    by rw [hr _ (trIn_nwr 1440 _ (by simp [trIn])), k6],
    fun i hi => by rw [ha _ (by omega), k7 i hi], fun i hi => by rw [ha _ (by omega), k8 i hi],
    fun k hk => by rw [ha _ (by omega), k9 k hk]⟩

theorem oKeep_set {n : ℕ} {E : Env} {m h cap W : ℕ} {c : Fin n → ℤ} {P t T : ℤ} :
    ∀ σ v, oKeep E m h cap W c P t T σ → oKeep E m h cap W c P t T (σ.set asI v) ∧
      oKeep E m h cap W c P t T (σ.set asF v) ∧ oKeep E m h cap W c P t T (σ.set asT v) := by
  intro σ' v hK'
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hK'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [St.set_reg, St.set_arr] <;> first | (rw [if_neg (by decide)]; assumption) | assumption

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
theorem tg_st_den {n : ℕ} (oc : Cm) (aFnd : ℕ) (out : Draw n → TOut n) (Cout cap Fmax : ℕ)
    (m h W L' k' Ka Lc2 R Ntr : ℕ) (c : Fin n → ℤ) (P : ℕ) (t : ℤ) (r : ℕ) (σ : St) (Lj : List ℕ)
    (hO : OSpec E n m h L' k' oc aFnd out Cout cap Fmax (oKeep E m h cap W c P t (t % P + r * P)))
    (hwO : ∀ y ∈ wr oc, tgOR y) (hsO : ∀ a ∈ sa oc, tgOR a) (hFE : aFnd ≠ 1440) (hF1 : aFnd ≠ 1701)
    (hK : ∃ t0 T0, oKeep E m h cap W c P t0 T0 σ)
    (hN : σ.reg apN = n) (hKr : σ.reg apK = Ka) (hm : σ.reg apm = m) (hH : σ.reg atH1 = h + 1)
    (hLc : σ.reg atLc = Lc2) (hqA : σ.reg aqA = 2 ^ L') (hqB : σ.reg aqB = 2 ^ (L' + k')) (hqR : σ.reg aqR = R)
    (h_N : σ.reg svN = Ntr) (h_P : σ.reg svP = P) (h_Mk : σ.reg svMk = 2 ^ n - 1) (h_R : σ.reg tgR = r)
    (h_Tm : σ.reg tgTm = (t % P).toNat) (h_t : σ.reg tgt = zenc E.w t)
    (hL : ArrL 1701 Lj σ) (h_L : σ.reg tgL = Lj.length) (hLr : Lj.length ≤ r * Fmax) (hrn : r < n)
    (hw : 3 ≤ E.w) (hnw : n < E.w) (hmn : m ≤ n) (hKw : Ka < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hρw : ∀ p, E.ρ p < 2 ^ E.w) (hhw : h + 1 < 2 ^ E.w) (hLcw : Lc2 < 2 ^ E.w)
    (hbh : bitsFor (h + 1) ≤ Lc2 + 1) (hbhw : bitsFor (h + 1) < E.w) (hL1 : 1 ≤ L') (hLk : L' + k' ≤ Lc2 + 1)
    (hLkw : L' + k' < E.w) (hBw : 2 ^ (L' + k') + 2 < 2 ^ E.w) (hRw : (R + 2) * (R + 2) < 2 ^ E.w)
    (hRB : 2 ^ (L' + k') < (R + 2) * (R + 2)) (hNw : Ntr < 2 ^ E.w) (hcapF : Ntr * cap ≤ Fmax) (hP0 : 0 < P)
    (hnP : n * P < 2 ^ E.w) (hnF : n * Fmax < 2 ^ E.w) (hAM : E.A * (n * Fmax + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ cst l, den E (tgSt oc aFnd) σ = (.ok τ, cst) ∧ cst ≤ tgSB n m h Ka Lc2 R Ntr Cout + Fmax * 15 + 30 ∧
      τ.pos = (runP (stage (w := E.w) n m h L' k' Ka Ntr out) ρw σ.pos).2 ∧
      (runP (stage (w := E.w) n m h L' k' Ka Ntr out) ρw σ.pos).1 = .found (mset n l) ∧
      ArrL 1701 (Lj ++ l) τ ∧ τ.reg tgL = (Lj ++ l).length ∧ l.length ≤ Fmax ∧ (∀ x ∈ l, x < 2 ^ n) ∧
      oKeep E m h cap W c P t (t % P + r * P) τ ∧ (∀ y ∈ trIn, τ.reg y = σ.reg y) ∧
      (∀ y, tgFr y → τ.reg y = σ.reg y) ∧ (∀ a, ¬ tgOR a → a ≠ 1701 → τ.arr a = σ.arr a) := by
  have hw1 : 1 ≤ E.w := by omega
  have hn2 : n < 2 ^ E.w := lt_trans hnw Nat.lt_two_pow_self
  have hPn : P ≤ n * P := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨t0, T0, hK0⟩ := hK
  set tm := (t % P).toNat with htm
  have htmP : tm < P := by
    have h1 : t % (P : ℤ) < P := Int.emod_lt_of_pos _ (by exact_mod_cast hP0)
    have h2 : 0 ≤ t % (P : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hP0.ne')
    omega
  have htmZ : t % (P : ℤ) = (tm : ℤ) := by rw [htm, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hP0.ne'))]
  have hrP : r * P + P ≤ n * P := by
    rw [show r * P + P = (r + 1) * P by ring]; exact Nat.mul_le_mul_right _ hrn
  have hv : tm + r * P < 2 ^ E.w := by omega
  have hrPw : r * P < 2 ^ E.w := by omega
  have hzT : zenc E.w (t % P + r * P) = tm + r * P := by
    rw [htmZ, show ((tm : ℤ) + (r : ℤ) * (P : ℤ)) = ((tm + r * P : ℕ) : ℤ) by push_cast; ring, zenc_natCast _ _ hv]
  -- the three settings
  have hNw' : σ.reg svN < 2 ^ E.w := by rw [h_N]; exact hNw
  have d1 := al_mov (E := E) σ asN svN hNw'
  set σa := σ.set asN (σ.reg svN) with hσa
  have d2 : den E (.asg zqT (.bin .add (.r tgTm) (.bin .mul (.r tgR) (.r svP)))) σa =
      (.ok (σa.set zqT (tm + r * P)), 6) := by
    have e1 : σa.reg tgTm = tm := by simp [σa, h_Tm]
    have e2 : σa.reg tgR = r := by simp [σa, h_R]
    have e3 : σa.reg svP = P := by simp [σa, h_P]
    simp only [den, sf, ev, opv, e1, e2, e3, Nat.mod_eq_of_lt (show tm < 2 ^ E.w by omega),
      Nat.mod_eq_of_lt (show r < 2 ^ E.w by omega), Nat.mod_eq_of_lt (show P < 2 ^ E.w by omega),
      Nat.mod_eq_of_lt hrPw, Nat.mod_eq_of_lt hv, Bool.true_and, if_true]
    simp [ecost]
  set σb := σa.set zqT (tm + r * P) with hσb
  have htw : σb.reg tgt < 2 ^ E.w := by
    simp only [σb, σa, St.set_reg]; rw [if_neg (by decide), if_neg (by decide), h_t]
    exact zenc_lt _ _
  have d3 := al_mov (E := E) σb zqt tgt htw
  set σc := σb.set zqt (σb.reg tgt) with hσc
  have rc : ∀ y, y ≠ asN → y ≠ zqT → y ≠ zqt → σc.reg y = σ.reg y := by
    intro y h1 h2 h3; simp [σc, σb, σa, h1, h2, h3]
  have hKc : oKeep E m h cap W c P t (t % P + r * P) σc :=
    hK0.tg t _ (fun y hy => rc y (by omega) (by omega) (by omega)) (fun a _ => rfl)
      (by simp [σc, σb, hzT]) (by simp [σc, σb, σa, h_t])
  have hfN : σc.reg afN = n := hKc.2.2.2.2.2.1
  obtain ⟨τ1, c1, s1, hc1, hp1, hr1, hT1, hK1, hin1, hkc⟩ := tg_stageC_den ρw hρ 1440 aFnd oc out Cout cap Fmax
    (oKeep E m h cap W c P t (t % P + r * P)) m h L' k' hO hFE oKeep_trial oKeep_set Ka Lc2 R Ntr σc
    (by omega) hnw hmn hKw hA hρw (by rw [rc _ (by decide) (by decide) (by decide), hN])
    (by rw [rc _ (by decide) (by decide) (by decide), hKr]) (by rw [rc _ (by decide) (by decide) (by decide), hm])
    hfN (by rw [rc _ (by decide) (by decide) (by decide), hH]) (by rw [rc _ (by decide) (by decide) (by decide), hLc])
    (by rw [rc _ (by decide) (by decide) (by decide), hqA]) (by rw [rc _ (by decide) (by decide) (by decide), hqB])
    (by rw [rc _ (by decide) (by decide) (by decide), hqR]) hhw hLcw hbh hbhw hL1 hLk hLkw hBw hRw hRB
    (by simp [σc, σb, σa, h_N]) hNw hcapF hKc
  have fr1 : ∀ y, ¬ tgSW y → ¬ tgOR y → τ1.reg y = σc.reg y := fun y a b =>
    den_frame (E := E) _ σc τ1 (by rw [s1]) y (tg_st_nwr oc hwO y a b)
  have fa1 : ∀ a, ¬ tgOR a → a ≠ 1440 → τ1.arr a = σc.arr a := fun a a1 a2 =>
    den_arrF E _ σc τ1 (by rw [s1]) a (tg_st_nsa oc hsO a a1 a2)
  set k := τ1.reg asF with hk
  have hkF : k ≤ Fmax := le_trans hkc hcapF
  have hFn : Fmax ≤ n * Fmax := Nat.le_mul_of_pos_left _ (by omega)
  have hLk' : Lj.length + k ≤ n * Fmax := by
    calc Lj.length + k ≤ r * Fmax + Fmax := by omega
      _ = (r + 1) * Fmax := by ring
      _ ≤ n * Fmax := Nat.mul_le_mul_right _ hrn
  have hL1' : ArrL 1701 Lj τ1 := by
    intro i hi; rw [fa1 1701 (by simp [tgOR]) (by decide)]; exact hL i hi
  have hL1L : τ1.reg tgL = Lj.length := by
    rw [fr1 _ (by simp [tgSW]) (by simp [tgOR]), rc _ (by decide) (by decide) (by decide), h_L]
  have hMk1 : τ1.reg svMk = 2 ^ n - 1 := by
    rw [fr1 _ (by simp [tgSW]) (by simp [tgOR]), rc _ (by decide) (by decide) (by decide), h_Mk]
  have h2n : 2 ^ n ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨τ2, c2, s2, hc2, hl2, fr2, fa2, hp2⟩ := tg_cp_den (E := E) aFnd n τ1 Lj k hF1 hL1' hL1L rfl
    (by omega) hMk1 h2n (le_trans (Nat.mul_le_mul_left _ (by omega)) hAM)
    (le_trans (Nat.mul_le_mul_left _ (by omega)) hAM)
  have e4 : τ2.reg tgL = Lj.length := by rw [fr2 _ (by decide), hL1L]
  have e5 : τ2.reg asF = k := by rw [fr2 _ (by decide)]
  have d4 : den E (.asg tgL (.bin .add (.r tgL) (.r asF))) τ2 = (.ok (τ2.set tgL (Lj.length + k)), 4) := by
    simp only [den, sf, ev, opv, e4, e5, Nat.mod_eq_of_lt (show Lj.length < 2 ^ E.w by omega),
      Nat.mod_eq_of_lt (show k < 2 ^ E.w by omega), Nat.mod_eq_of_lt (show Lj.length + k < 2 ^ E.w by omega),
      Bool.true_and, if_true]
    simp [ecost]
  set l := (List.range k).map fun i => τ1.arr aFnd i &&& (2 ^ n - 1) with hl
  refine ⟨τ2.set tgL (Lj.length + k), 2 + (6 + (2 + (c1 + (c2 + 4)))), l, ?_, ?_, ?_, ?_, hl2.set _ _, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [tgSt, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok s1, den_seq_ok s2, d4]
  · have := Nat.mul_le_mul_right 15 hkF; unfold tgSB; omega
  · have hpc : σc.pos = σ.pos := by simp [σc, σb, σa]
    simp only [St.set_pos, hp2, hp1, hpc]
  · have hpc : σc.pos = σ.pos := by simp [σc, σb, σa]
    rw [← hpc, hr1, hl, tg_mset_copy]
  · simp [l]
  · simp [l]; exact hkF
  · intro x hx; simp only [l, List.mem_map] at hx; obtain ⟨i, -, rfl⟩ := hx; exact tg_and_lt _ _
  · refine hK1.tg t _ (fun y hy => ?_) (fun a ha => ?_) ?_ ?_
    · simp only [St.set_reg]; rw [if_neg (by omega), fr2 y (by omega)]
    · simp only [St.set_arr]; exact fa2 a (by omega)
    · simp only [St.set_reg]; rw [if_neg (by decide), fr2 _ (by decide)]; exact hK1.2.2.2.1
    · simp only [St.set_reg]; rw [if_neg (by decide), fr2 _ (by decide)]; exact hK1.2.2.2.2.1
  · intro y hy
    have hy' : y ≠ tgL ∧ y ≠ tgI := by simp only [trIn, List.mem_cons, List.not_mem_nil, or_false] at hy; omega
    simp only [St.set_reg]; rw [if_neg hy'.1, fr2 y hy'.2, hin1 y hy]
    simp only [trIn, List.mem_cons, List.not_mem_nil, or_false] at hy
    exact rc y (by omega) (by omega) (by omega)
  · intro y hy
    unfold tgFr at hy
    simp only [St.set_reg]; rw [if_neg (by omega), fr2 y (by omega), fr1 y (by simp only [tgSW]; omega)
      (by simp only [tgOR]; omega), rc y (by omega) (by omega) (by omega)]
  · intro a ha1 ha2
    simp only [St.set_arr]; rw [fa2 a ha2, fa1 a ha1 (by intro h; exact ha1 (by simp [tgOR, h]))]
    simp [σc, σb, σa]

end

end SS.Fast.Impl.HL
