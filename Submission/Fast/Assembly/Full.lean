import Submission.Fast.Assembly.StageBound

/-!
# The full randomized algorithm and its error

`fullRun`: the preliminary search, then the tie vector and the main prime, then every target with the concrete
checksum program and carry stages. The deterministic parts (`pOut`, `outC`, `outA`, `dec`) are abstract, with
specs. `full_err`: the error is at most the larger of
* the preliminary search's silence bound (when the input's mean deficiency is at least `Ahi`), and
* isolation + prime draw + `(n Nv + 1)(EC + n ES)` (otherwise; the low mean deficiency gives the alias stages'
  deficiency hypothesis through the isolated weights).
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast.Checksum

namespace SS.Fast

variable {w : ℕ}

theorem low_defi {n : ℕ} (Nv : ℕ) (a : Fin n → ℤ) (u : Fin n → Fin (Nv + 1)) (Kb h : ℕ) (hKb : Kb * h ≤ n / 2)
    (hKb0 : 0 < Kb) (Ahi : ℝ)
    (hA : avg ((univ : Finset (Fin n)).powersetCard (n / 2)) (defi a) < Ahi) :
    avg ((univ : Finset (Fin n)).powersetCard h) (defi (cOf Nv a u)) ≤ Ahi / Kb := by
  have h1 := avg_mul_le (cOf Nv a u) (univ : Finset (Fin n)) h (n / 2) Kb (by simp; omega) hKb
  have h2 : avg ((univ : Finset (Fin n)).powersetCard (n / 2)) (defi (cOf Nv a u)) ≤
      avg ((univ : Finset (Fin n)).powersetCard (n / 2)) (defi a) :=
    avg_le_avg' _ _ _ fun V _ => defi_cOf_le Nv a u V
  have hK : (0 : ℝ) < Kb := by exact_mod_cast hKb0
  rw [le_div_iff₀ hK]; linarith

/-- All the counts of the algorithm. -/
structure Par where
  Kp : ℕ
  cap0 : ℕ
  Nv : ℕ
  Lv : ℕ
  Kv : ℕ
  L0 : ℕ
  k0 : ℕ
  K0 : ℕ
  q : ℕ
  d : ℕ
  s : ℕ
  Kc : ℕ
  Nc : ℕ
  MM : ℕ
  m : ℕ
  h : ℕ
  L' : ℕ
  k' : ℕ
  Ka : ℕ
  cap : ℕ
  Ntr : ℕ
  capL : ℕ
  capD : ℕ

section
variable {n : ℕ} (p : Par)

/-- The checksum programs for a tie vector. -/
noncomputable def chkU (e : Fin n ≃ Co p.q p.d p.s) (a : Fin n → ℤ) (u : Fin n → Fin (p.Nv + 1))
    (outC : (P : ℕ) → ℕ → (Co p.q p.d p.s → ZMod P) → (LI p.q p.d → Option (ZMod P)) →
      (Pat p.q p.d × Fin p.Nc → Fin p.MM) → Option ℂ)
    (P j : ℕ) : Prog (BitVec w) (Option ((Co p.q p.d p.s → ZMod P) × ℂ)) :=
  if hP : P = 0 then ret none else
    haveI : NeZero P := ⟨hP⟩
    chkRun (w := w) e (cOf p.Nv a u) p.Kc p.Nc p.MM p.capL p.capD (outC P j)

/-- The whole algorithm. -/
noncomputable def fullRun (e : Fin n ≃ Co p.q p.d p.s) (a : Fin n → ℤ)
    (pOut : Finset (Fin n) → Option Bool)
    (outC : (Fin n → Fin (p.Nv + 1)) → (P : ℕ) → ℕ → (Co p.q p.d p.s → ZMod P) → (LI p.q p.d → Option (ZMod P)) →
      (Pat p.q p.d × Fin p.Nc → Fin p.MM) → Option ℂ)
    (outA : (Fin n → Fin (p.Nv + 1)) → ℕ → ℕ → ℕ → Draw n → TOut n)
    (dec : (P : ℕ) → (Fin n → ZMod P) → ℂ → Finset (Finset (Fin n)) → Bool) : Prog (BitVec w) Bool :=
  mainRun n p.Kp p.Nv p.Lv p.Kv p.L0 p.k0 p.K0 pOut fun u P =>
    bodyRun p.Nv (chkU (w := w) p e a u (outC u)) (fun P j r => stage n p.m p.h p.L' p.k' p.Ka p.Ntr (outA u P j r))
      (fun P φ => φ ∘ e) dec P

end


section
variable {n : ℕ} (p : Par)

/-- The checksum's error bound (the right side of `chk_EC`). -/
noncomputable def ecBound (η : ℝ) : ℝ :=
  (1 - (1 - (1 / 2 : ℝ) ^ p.Kc) ^ (Fintype.card (Co p.q p.d p.s) + Fintype.card (LI p.q p.d) +
      Fintype.card (Pat p.q p.d × Fin p.Nc))) +
    (3 * (2 : ℝ) ^ (-((εq : ℝ) * nn (q := p.q) (d := p.d) p.s)) +
      (2 * (Fintype.card (Pat p.q p.d) : ℝ) *
        (Fintype.card (Pat p.q p.d) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := p.q) (d := p.d) p.s) * 2 *
          (2 : ℝ) ^ (4 * (εq : ℝ) * p.q * p.d + p.q) *
          (2 : ℝ) ^ (-((11 : ℝ) / 10000 * nn (q := p.q) (d := p.d) p.s)) *
          ((2 : ℝ) ^ (10 * (11 / 10000 * (p.s : ℝ))) + 1) *
          ((2 : ℝ) ^ ((2000 : ℝ) / 4096)) ^ (p.q * p.d) * 4 ^ p.s / p.Nc) +
        2 * (4 ^ (p.q * p.d + p.s) * (p.q * Real.exp (-((2 : ℝ) ^ ((εq : ℝ) * p.d) / 2))))) /
      (1 / 4 - η) ^ 2)

/-- One carry stage's error bound (the right side of `stage_ES`). -/
noncomputable def esBound (B Bd : ℕ) (x S X : ℝ) : ℝ :=
  (∑ j ∈ range (p.m + 1), (n.choose j : ℝ)) ^ 2 * (B / (p.L0 * ((2 : ℝ) ^ p.L0 - 2))) +
    (2 * X + 2 ^ (n - p.m) * S * (B / (p.L0 * ((2 : ℝ) ^ p.L0 - 2)))) / (2 ^ p.L' * p.cap) /
      (coverLB p.m p.h p.L' p.k' Bd x / 2) +
    2 ^ n * (1 - trialFac p.m p.L' p.k' p.Ka * (coverLB p.m p.h p.L' p.k' Bd x / 2)) ^ p.Ntr

open Classical in
theorem full_err_low (hn : 0 < n) (e : Fin n ≃ Co p.q p.d p.s) (a : Fin n → ℤ) (s : ℤ)
    (pOut : Finset (Fin n) → Option Bool) (hpre : PrelimSpec a s p.cap0 pOut)
    (outC : (Fin n → Fin (p.Nv + 1)) → (P : ℕ) → ℕ → (Co p.q p.d p.s → ZMod P) → (LI p.q p.d → Option (ZMod P)) →
      (Pat p.q p.d × Fin p.Nc → Fin p.MM) → Option ℂ)
    (outA : (Fin n → Fin (p.Nv + 1)) → ℕ → ℕ → ℕ → Draw n → TOut n)
    (dec : (P : ℕ) → (Fin n → ZMod P) → ℂ → Finset (Finset (Fin n)) → Bool)
    (hdec : ∀ P [NeZero P], DecSpec (dec P))
    -- isolation and the prime
    (hNL : p.Nv + 1 ≤ 2 ^ p.Lv) (hL2 : 2 ^ p.Lv ≤ 2 * (p.Nv + 1)) (hLw : p.Lv ≤ w)
    (hw0 : p.L0 + p.k0 ≤ w) (hL0 : 2 ≤ p.L0) (hk0 : 2 * (p.L0 + p.k0) ≤ 2 ^ p.k0)
    -- the checksum
    (hNc : 0 < p.Nc) (η : ℝ) (hη : η < 1 / 4)
    (hMM1 : 0 < p.MM) (hMM : ∀ u (P : ℕ) [NeZero P], P ∈ primeSet p.L0 p.k0 → ∀ (φ : Co p.q p.d p.s → ZMod P) ω,
      Good (bCo e (cOf p.Nv a u)) φ ω → ∀ pt, Checksum.Valid (q := _) (d := _) pt → TabOK pt → Mc1 (bCo e (cOf p.Nv a u)) φ ω pt ≤ p.MM) (hwM : bitsFor p.MM ≤ w)
    (hout : ∀ u (P : ℕ) [NeZero P], P ∈ primeSet p.L0 p.k0 → ∀ j ≤ n * p.Nv,
      ∃ en : ∀ (φ : Co p.q p.d p.s → ZMod P) ω pt,
          Mt (bCo e (cOf p.Nv a u)) φ ω pt ≃ Fin (Mc (bCo e (cOf p.Nv a u)) φ ω pt),
        ∀ φ ω idx, Good (bCo e (cOf p.Nv a u)) φ ω → ∃ z, outC u P j φ ω idx = some z ∧
          ‖z - est (bCo e (cOf p.Nv a u)) φ ω ((tOf n p.Nv s j : ℤ) : ZMod P) p.Nc p.MM (en φ ω) idx‖ ≤ η)
    (hwP : ∀ P ∈ primeSet p.L0 p.k0, bitsFor P ≤ w)
    (hwL : ∀ P ∈ primeSet p.L0 p.k0, ∀ pt : Pat p.q p.d, bitsFor (Det.bQ p.s pt * P) ≤ w)
    (hCL : capS p.q p.d p.s ≤ p.capL)
    (hCD : ∀ P ∈ primeSet p.L0 p.k0, ∀ pt : Pat p.q p.d, Checksum.Valid pt → ¬ Samp p.s pt →
      capM P p.q p.d p.s pt ≤ p.capD)
    (hP40 : ∀ P ∈ primeSet p.L0 p.k0, 2 ^ 40 ≤ P)
    (hPlo : ∀ P ∈ primeSet p.L0 p.k0, (2 : ℝ) ^ ((τq : ℝ) * nn (q := p.q) (d := p.d) p.s + 1) ≤ P)
    (hPup : ∀ P ∈ primeSet p.L0 p.k0, (P : ℝ) ≤ (2 : ℝ) ^ ((ηq : ℝ) * nn (q := p.q) (d := p.d) p.s + 1))
    (hd0 : 0 < p.d) (hd : 3 * ((Fintype.card (Fin p.d) : ℝ) * (2 * 32) ^ 2 / ((εq : ℝ) * p.d) ^ 2) ≤ 1 / 2)
    (EC : ℝ) (hEC : ecBound p η ≤ EC) (hEC0 : 0 ≤ EC)
    -- the carry stages
    (hA : ∀ u (P : ℕ), P ∈ primeSet p.L0 p.k0 → ∀ j ≤ n * p.Nv, ∀ r < n,
      OutSpec (cOf p.Nv a u) (P : ℤ) (tOf n p.Nv s j) (tOf n p.Nv s j % P + r * P) (balSel n p.m p.h) p.h p.cap
        (outA u P j r))
    (hhm : p.h ≤ p.m) (hnm : 2 * p.m ≤ n) (x : ℝ) (hx : 0 < x)
    (hw1 : 1 ≤ w) (hwn : ∀ c, c ≤ n → bitsFor c ≤ w) (hwh : bitsFor (p.h + 1) ≤ w) (hw' : p.L' + p.k' ≤ w)
    (hL' : 2 ≤ p.L') (hk' : 2 * (p.L' + p.k') ≤ 2 ^ p.k')
    (B : ℕ) (hB : ∀ u, ∀ j ≤ n * p.Nv, 6 * ∑ i, |cOf p.Nv a u i| + |tOf n p.Nv s j| < 2 ^ B)
    (Bd : ℕ) (hBd : 2 * (n : ℤ) * 2 ^ (p.L0 + p.k0) < 2 ^ Bd)
    (hLB : 0 < coverLB p.m p.h p.L' p.k' Bd x) (hLB1 : coverLB p.m p.h p.L' p.k' Bd x ≤ 1)
    (S X : ℝ) (hS : ∀ k ≤ p.h, ((p.m.choose k * p.m.choose (p.h - k) : ℕ) : ℝ) ≤ S)
    (hX0 : 0 ≤ X) (hX : (4 : ℝ) ^ p.m + 4 * (2 ^ (n - p.m) * S) ≤ X ^ 2) (hcap : 0 < p.cap)
    (ES : ℝ) (hES : esBound (n := n) p B Bd x S X ≤ ES) (hES0 : 0 ≤ ES)
    -- the low-deficiency case
    (Kb : ℕ) (hKb : Kb * p.h ≤ n / 2) (hKb0 : 0 < Kb) (Ahi : ℝ) (hAx : Ahi / Kb ≤ x / 2)
    (hlow : avg ((univ : Finset (Fin n)).powersetCard (n / 2)) (defi a) < Ahi) :
    E (fullRun (w := w) p e a pOut outC outA dec) (wrongInd a s) ≤
      (1 - (1 - (1 / 2 : ℝ) ^ p.Kv) ^ n) + n / ((p.Nv : ℝ) + 1) +
        ((2 ^ (p.L0 + p.k0) - (primeSet p.L0 p.k0).card : ℝ) / 2 ^ (p.L0 + p.k0)) ^ p.K0 +
        ((n * p.Nv + 1 : ℕ) : ℝ) * (EC + n * ES) := by
  have hne := primeSet_nonempty p.L0 p.k0 hL0 hk0
  have hP0 : ∀ P ∈ primeSet p.L0 p.k0, P ≠ 0 := fun P hP => (mem_primeSet hP).1.ne_zero
  refine mainRun_err_low a s p.Kp p.Nv p.Lv p.Kv p.L0 p.k0 p.K0 p.cap0 pOut hpre _ hNL hL2 hLw hw0 hL0 hk0
    _ (by positivity) fun u hu => ?_
  refine body_err p.Nv hn a u s hu _ _ _ dec p.L0 p.k0 hne hP0 hdec
    (fun P j r => allQ_stage_ne_fail _ _ _ _ _ _ _) EC ?_ ES ?_
  · intro P _ hPm j hj
    unfold chkU
    rw [dif_neg (hP0 P hPm)]
    obtain ⟨en, hen⟩ := hout u P hPm j hj
    exact (chk_EC (w := w) e (cOf p.Nv a u) p.Kc p.Nc p.MM p.capL p.capD hNc hCL (hCD P hPm) (outC u P j) _
      hMM1 (hMM u P hPm) hwM en η hen hη
      (hwP P hPm) (hwL P hPm) (hP40 P hPm) (hPlo P hPm) (hPup P hPm) hd0 hd).trans hEC
  · intro j hj r hr
    have hdef := (low_defi p.Nv a u Kb p.h hKb hKb0 Ahi hlow).trans hAx
    exact (stage_ES (w := w) (cOf p.Nv a u) (tOf n p.Nv s j) r p.L0 p.k0 p.m p.h p.L' p.k' p.Ka p.cap p.Ntr B
      (outA u · j r) (fun P hP => hA u P hP j hj r hr) hhm hnm x hx hdef hw1 hwn hwh hw' hL' hk' hL0 hk0
      (hB u j hj) Bd hBd hLB hLB1 S X hS hX0 hX hcap).trans hES

open Classical in
theorem full_err_high (e : Fin n ≃ Co p.q p.d p.s) (a : Fin n → ℤ) (s : ℤ)
    (pOut : Finset (Fin n) → Option Bool) (hpre : PrelimSpec a s p.cap0 pOut)
    (outC : (Fin n → Fin (p.Nv + 1)) → (P : ℕ) → ℕ → (Co p.q p.d p.s → ZMod P) → (LI p.q p.d → Option (ZMod P)) →
      (Pat p.q p.d × Fin p.Nc → Fin p.MM) → Option ℂ)
    (outA : (Fin n → Fin (p.Nv + 1)) → ℕ → ℕ → ℕ → Draw n → TOut n)
    (dec : (P : ℕ) → (Fin n → ZMod P) → ℂ → Finset (Finset (Fin n)) → Bool)
    (hwn : ∀ c, c ≤ n → bitsFor c ≤ w)
    (Ahi B0 : ℝ) (hAB : B0 < Ahi) (hhigh : Ahi ≤ avg ((univ : Finset (Fin n)).powersetCard (n / 2)) (defi a))
    (hcap : (2 : ℝ) ^ (((n - n / 2 : ℕ) : ℝ) - B0) ≤ p.cap0) :
    E (fullRun (w := w) p e a pOut outC outA dec) (wrongInd a s) ≤
      (1 - (1 - (1 / 2 : ℝ) ^ p.Kp) ^ (n / 2)) + n / (Ahi - B0) ^ 2 :=
  (mainRun_err_high a s p.Kp p.Nv p.Lv p.Kv p.L0 p.k0 p.K0 p.cap0 pOut hpre _).trans
    (prelim_none_le a s p.cap0 p.Kp pOut hpre hwn Ahi B0 hAB hhigh hcap)

end

end SS.Fast
