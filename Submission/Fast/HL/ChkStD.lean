import Submission.Fast.HL.ChkStC

/-!
# Pattern step, stage D: the global hypotheses and the routine contexts of a valid pattern
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL

/-- **The numeric hypotheses** of the whole checksum machine. -/
structure GH (E : Env) (P q d s n : ℕ) (e : Fin n ≃ Co q d s) (F L N MM K Kb Lc CL CD HB : ℕ) : Prop where
  lay : ∀ (j : Fin q) (i : Fin d), (e.symm (.inl (j, i))).val = j.val * d + i.val
  liw : nLI q d < 2 ^ E.w
  lia : E.A * (nLI q d + 1) ≤ 2 ^ (E.w - 1)
  a512 : E.A * 512 ≤ 2 ^ (E.w - 1)
  aqd : E.A * (q * d) ≤ 2 ^ (E.w - 1)
  aq : E.A * q ≤ 2 ^ (E.w - 1)
  pP : 2 ^ 10 * (P * P + P) < 2 ^ E.w
  bB : 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) < 2 ^ E.w
  d2 : 2 * d < E.w
  w34 : 34 ≤ E.w
  w1 : (q + 1) * (Rmax d + 1) < 2 ^ E.w
  A0 : 1 ≤ E.A
  A1 : E.A * (q * (Rmax d + 1) + 1) ≤ 2 ^ (E.w - 1)
  Cw : (CL + 1) * (Rmax d + 1) < 2 ^ E.w
  CA : E.A * (4 * CL + 4) ≤ 2 ^ (E.w - 1)
  M3w : M3 d < 2 ^ E.w
  nPw : nPat q d < 2 ^ E.w
  Sw : q * Cc d + 2 ^ 25 * d + 2 ^ 20 * d + 567045 * d + 2 * Cc d < 2 ^ E.w
  hdw : 2 ^ 25 * d < 2 ^ E.w
  zB : ∀ pt : Pat q d, Checksum.Valid pt → TabOK pt → P + 2 ^ eB s pt < 2 ^ E.w
  zK : ∀ pt : Pat q d, Checksum.Valid pt → TabOK pt → Hc P (Bz s pt) * Rmax d ^ q * Bz s pt < 2 ^ E.w
  zR : ∀ pt : Pat q d, Checksum.Valid pt → TabOK pt → ∏ j, Rz s pt j < 2 ^ (E.w - 2)
  zH : ∀ pt : Pat q d, Checksum.Valid pt → TabOK pt → Hc P (Bz s pt) + Bz s pt ≤ HB
  AL : E.A * (L + 2) ≤ 2 ^ (E.w - 1)
  AN : E.A * (n + 1) ≤ 2 ^ (E.w - 1)
  PLw : P * 2 ^ L < 2 ^ E.w
  hD : ((n : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1
  CCw : CL * CL < 2 ^ E.w
  Kbw : Kb < 2 ^ E.w
  CLK : CL + 1 < 2 ^ Kb
  MM1 : 1 ≤ MM
  bML : bitsFor MM ≤ Lc + 1
  bMw : bitsFor MM < E.w
  Kw : K < 2 ^ E.w
  Lcw : Lc < 2 ^ E.w
  Nw : N < 2 ^ (E.w - 2)
  NA : E.A * (N + 1) ≤ 2 ^ (E.w - 1)
  MMw : MM < 2 ^ E.w
  Bd : N * (CL * CL * 2 ^ (F + 1)) < 2 ^ (E.w - 2)
  CDw : CD < 2 ^ E.w
  CDL : CD ≤ CL
  N0 : 0 < N

theorem prod3_lt {a b c W : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (h : a * b * c < W) :
    a * b < W ∧ a * c < W ∧ b * c < W ∧ a < W ∧ b < W ∧ c < W := by
  have h1 : a * b ≤ a * b * c := Nat.le_mul_of_pos_right _ hc
  have h2 : a * c ≤ a * b * c := by
    calc a * c = a * 1 * c := by ring
      _ ≤ a * b * c := by gcongr
  have h3 : b * c ≤ a * b * c := by
    calc b * c = 1 * b * c := by ring
      _ ≤ a * b * c := by gcongr
  have h4 : a ≤ a * b := Nat.le_mul_of_pos_right _ hb
  have h5 : b ≤ a * b := Nat.le_mul_of_pos_left _ ha
  have h6 : c ≤ b * c := Nat.le_mul_of_pos_left _ hb
  omega

theorem Hc_pos' {P B : ℕ} (hP : 1 ≤ P) (hB : 0 < B) : 1 ≤ Hc P B := by
  unfold Hc; rw [Nat.le_div_iff_mul_le hB]; omega

/-- The registers that stay fixed from the end of `parC` to the start of `drawC`. -/
def prot2 (y : ℕ) : Prop :=
  ctxR y ∨ y = 707 ∨ y = 725 ∨ y = 726 ∨ y = 703 ∨ y = 727 ∨ y = 732 ∨ y = 1124 ∨ y = 1200 ∨ y = 1209 ∨ y = 1210

theorem kW_rng : ∀ x ∈ kW, x = 600 ∨ (740 ≤ x ∧ x ≤ 763) ∨ (800 ≤ x ∧ x ≤ 817) ∨ (1000 ≤ x ∧ x ≤ 1007) := by
  decide

theorem grpW_rng : ∀ x ∈ grpW, (616 ≤ x ∧ x ≤ 622) ∨ (1103 ≤ x ∧ x ≤ 1105) ∨ x = 1108 ∨ x = 1109 := by decide

theorem prot2_kW (y : ℕ) (h : prot2 y) : y ∉ kW := by
  intro hm; have := kW_rng y hm; simp only [prot2, ctxR] at h; omega

theorem prot2_grpW (y : ℕ) (h : prot2 y) : y ∉ grpW := by
  intro hm; have := grpW_rng y hm; simp only [prot2, ctxR] at h; omega

section
variable (E : Env) {P : ℕ} [NeZero P] {q d s n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ) (b φ : Co q d s → ZMod P)
  (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)

/-- The routine contexts of a valid pattern after its parameters are computed. -/
theorem mkKV (A : GA) (N MM K Kb Lc CL CD HB : ℕ) (σ : St)
    (G : GH E P q d s n e F L N MM K Kb Lc CL CD HB) (HC : Ctx E e F L b ρ A N MM K Kb Lc CL CD φ ω σ)
    (hlow : A.Low) (hV : Checksum.Valid pt) (hT : TabOK pt)
    (hPD : ∀ j : Fin q, σ.arr A.aPD j = (pt j).1.val) (hPA : ∀ j : Fin q, σ.arr A.aPA j = (pt j).2.1.val)
    (hPE : ∀ j : Fin q, σ.arr A.aPE j = (pt j).2.2.val)
    (hOff : σ.reg rOff = 2 ^ 25 * d) (hPat : σ.reg rPat = (ePat q d pt).val)
    (hAQ : σ.reg rAQ = aQ s pt) (hBQ : σ.reg rBQ = bQ s pt) (hBz : σ.reg rBz = Bz s pt)
    (hHc : σ.reg rHc = Hc P (Bz s pt)) (hRB : σ.reg vaRB = Rmax d ^ q * Bz s pt)
    (hRZ : ∀ j : Fin q, σ.arr A.aRZ j = Rz s pt j) :
    KeysH E s pt b φ ω A.aPhi A.aB A.aOm A.aF A.aG A.aPA A.aPE A.aRZ A.aCnt A.aLst A.aHK A.aSc CL σ ∧
    ValH E e F L b φ ω ρ pt A.aPhi A.aB A.aOm A.aF A.aG A.aD A.aA A.aE A.aPD A.aPA A.aPE A.aRZ A.aPhi
      A.aB A.aRe A.aIm σ := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hlow
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.2 (NeZero.ne P)
  have hRq : 1 ≤ Rmax d ^ q := Nat.one_le_iff_ne_zero.2 (by unfold Rmax; positivity)
  have hB1 : 1 ≤ Bz s pt := Bz_pos pt
  have hH1 : 1 ≤ Hc P (Bz s pt) := Hc_pos' hP1 (Bz_pos pt)
  obtain ⟨p1, p2, p3, -, -, -⟩ := prod3_lt hH1 hRq hB1 (G.zK pt hV hT)
  have PH : PassH E s pt P A.aOm ω σ :=
    { hq := HC.xq, hd := HC.xd, hoff := hOff, haq := hAQ, hbq := hBQ, hpat := hPat, hp := HC.xp,
      hom := HC.om, hliw := G.liw, hlia := by have := G.lia; nlinarith [G.A0], ha512 := G.a512,
      haqd := G.aqd, haq' := G.aq, hpP := G.pP, hbB := G.bB, hd2 := G.d2, hw34 := G.w34 }
  have hphi : ∀ (j : Fin q) (i : Fin d), σ.arr A.aPhi (j.val * d + i.val) = (φ (.inl (j, i))).val :=
    fun j i => by rw [← G.lay j i]; exact HC.phi _
  have hba : ∀ (j : Fin q) (i : Fin d), σ.arr A.aB (j.val * d + i.val) = (b (.inl (j, i))).val :=
    fun j i => by rw [← G.lay j i]; exact HC.bb _
  have hAA : E.A * (CL + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) G.CA
  refine ⟨⟨PH, hBz, hHc, HC.xcl, hphi, hba, HC.tF, HC.tG, hPA, hPE, hRZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      G.w1, G.A0, G.A1, G.Cw, hAA, by rw [mul_comm] at p2; rw [mul_comm]; exact p2, p1, by rw [mul_comm]; exact p3⟩,
    ⟨PH, HC.fix, HC.tab, hBz, hRB, p3, HC.xvn, HC.xvr, hphi, hba, HC.tF, HC.tG, HC.tD, HC.tA, HC.tE,
      hPD, hPA, hPE, hRZ, ?_, ?_, by have := G.A0; omega, G.AL,
      le_trans (Nat.mul_le_mul_left _ (by omega)) G.AN, G.PLw, G.zR pt hV hT, G.hD⟩⟩
  all_goals first
    | (simp only [GA.aCnt, GA.aLst, GA.aHK, GA.aSc, GA.aPA, GA.aPE, GA.aRZ]; omega)
    | skip
  · intro i hi
    simp only [clist, List.map_map, List.length_map, List.length_finRange] at hi ⊢
    rw [List.getElem_map, List.getElem_finRange]
    have := HC.phi (e ⟨i, hi⟩); simpa using this
  · intro i hi
    simp only [clist, List.map_map, List.length_map, List.length_finRange] at hi ⊢
    rw [List.getElem_map, List.getElem_finRange]
    have := HC.bb (e ⟨i, hi⟩); simpa using this

theorem hk_lt {HK LK : List ℕ} (hK : KeysOK b φ ω pt HK LK) :
    ∀ x ∈ HK, x + 1 ≤ Hc P (Bz s pt) * Rmax d ^ q := by
  intro x hx
  obtain ⟨h, r, ⟨hh, -⟩, rfl⟩ := (hK.hm x).1 hx
  have := rcode_lt r
  calc h * Rmax d ^ q + rcode r + 1 ≤ (h + 1) * Rmax d ^ q := by rw [add_mul]; omega
    _ ≤ Hc P (Bz s pt) * Rmax d ^ q := Nat.mul_le_mul_right _ hh

theorem lk_lt {HK LK : List ℕ} (hK : KeysOK b φ ω pt HK LK) :
    ∀ x ∈ LK, x < Rmax d ^ q * Bz s pt := by
  intro x hx
  obtain ⟨r, l, ⟨hl, -⟩, rfl⟩ := (hK.lm x).1 hx
  have := rcode_lt r
  calc rcode r * Bz s pt + l < (rcode r + 1) * Bz s pt := by rw [add_mul]; omega
    _ ≤ Rmax d ^ q * Bz s pt := Nat.mul_le_mul_right _ this

theorem allK_lt' {HK LK : List ℕ} (hK : KeysOK b φ ω pt HK LK) :
    ∀ x ∈ allK (Bz s pt) (Rmax d ^ q) HK LK, x < Hc P (Bz s pt) * Rmax d ^ q * Bz s pt := by
  intro x hx
  have h := (OM.mem_allK_parts b φ ω pt HK LK hK x hx).1
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (by unfold Rmax; positivity) (Bz_pos pt))] at h
  rw [mul_assoc]; exact h

end

end SS.Fast.Impl.HL
