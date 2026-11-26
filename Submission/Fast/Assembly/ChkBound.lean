import Submission.Fast.Assembly.Body
import Submission.Fast.Checksum.Samplers
import Submission.Fast.Det.Enum

/-!
# The checksum program for one target, and its error bound

`chkRun`: the checksum program with the concrete samplers (uniform phases, labels, sample indices) and a
deterministic part `out`. `chk_EC`: it misses (no answer, or off by `1/4` or more from the true checksum of the
residues, read on `Fin n`) with probability at most the sampler failures plus the good-event, sampling and
uncovered-mass bounds.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast.Checksum

namespace SS.Fast

variable {w : ℕ} {P : ℕ} [NeZero P] {q d s : ℕ}

/-- The residues of the weights, on the checksum's coordinates. -/
def bCo {n : ℕ} (e : Fin n ≃ Co q d s) (c : Fin n → ℤ) : Co q d s → ZMod P := fun x => ((c (e.symm x) : ℤ) : ZMod P)

theorem Vc_bCo {n : ℕ} (e : Fin n ≃ Co q d s) (c : Fin n → ℤ) (φ : Co q d s → ZMod P) (ρ : ZMod P) :
    Vc (bCo e c) φ ρ = Vc (fun i => ((c i : ℤ) : ZMod P)) (φ ∘ e) ρ := by
  rw [← Vc_equiv e (bCo e c) φ ρ]
  congr 1; funext i; simp [bCo]

open Classical in
/-- A pattern that can occur whose lists, or (unsampled) match count, exceed the caps. -/
def Ovf (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (CL CD : ℕ) (pt : Pat q d) : Prop :=
  Checksum.Valid pt ∧ TabOK pt ∧ (CL < nHi b φ ω pt ∨ CL < nLo b ω pt ∨ (¬ Samp s pt ∧ CD < Mc b φ ω pt))

theorem not_Ovf (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (CL CD : ℕ)
    (hCL : capS q d s ≤ CL) (hCD : ∀ pt : Pat q d, Checksum.Valid pt → ¬ Samp s pt → capM P q d s pt ≤ CD)
    (hG : Good b φ ω) (pt : Pat q d) : ¬ Ovf b φ ω CL CD pt := by
  rintro ⟨hv, _, h⟩
  have g := hG pt hv
  rcases h with h | h | ⟨hs, h⟩
  · have : (CL : ℝ) < nHi b φ ω pt := by exact_mod_cast h
    linarith [g.1]
  · have : (CL : ℝ) < nLo b ω pt := by exact_mod_cast h
    linarith [g.2.1]
  · have : (CD : ℝ) < Mc b φ ω pt := by exact_mod_cast h
    have hM : (Mc b φ ω pt : ℝ) = nM b φ ω pt := by unfold Mc; rw [card_Mt]
    linarith [g.2.2, hCD pt hv hs]

open Classical in
/-- The sample index sampler: fails on overflow, else uniform below the pattern's count. -/
noncomputable def pIdx (b : Co q d s → ZMod P) (K N MM CL CD : ℕ) (φ : Co q d s → ZMod P)
    (ω : LI q d → Option (ZMod P)) (i : Pat q d × Fin N) : Prog (BitVec w) (Option (Fin MM)) :=
  if Ovf b φ ω CL CD i.1 then ret none else idxSamp (w := w) (sCnt b φ ω MM i.1) MM K

/-- The checksum program. -/
noncomputable def chkRun {n : ℕ} (e : Fin n ≃ Co q d s) (c : Fin n → ℤ) (K N MM CL CD : ℕ)
    (out : (Co q d s → ZMod P) → (LI q d → Option (ZMod P)) → (Pat q d × Fin N → Fin MM) → Option ℂ) :
    Prog (BitVec w) (Option ((Co q d s → ZMod P) × ℂ)) :=
  chkProg e.symm (Det.eLI q d) (Det.eIdx q d N)
    (fun _ => unifZ (w := w) P (bitsFor P) K) (labOf (w := w) (P := P) s K)
    (pIdx (w := w) (bCo e c) K N MM CL CD) out

open Classical in
theorem chk_EC {n : ℕ} (e : Fin n ≃ Co q d s) (c : Fin n → ℤ) (K N MM CL CD : ℕ) (hN : 0 < N)
    (hCL : capS q d s ≤ CL) (hCD : ∀ pt : Pat q d, Checksum.Valid pt → ¬ Samp s pt → capM P q d s pt ≤ CD)
    (out : (Co q d s → ZMod P) → (LI q d → Option (ZMod P)) → (Pat q d × Fin N → Fin MM) → Option ℂ)
    (ρ : ZMod P) (hMM1 : 0 < MM) (hMM : ∀ (φ : Co q d s → ZMod P) ω, Good (bCo e c) φ ω → ∀ pt, Checksum.Valid (q := _) (d := _) pt → TabOK pt → Mc1 (bCo e c) φ ω pt ≤ MM) (hwM : bitsFor MM ≤ w)
    (en : ∀ (φ : Co q d s → ZMod P) ω pt, Mt (bCo e c) φ ω pt ≃ Fin (Mc (bCo e c) φ ω pt))
    (η : ℝ) (hout : ∀ φ ω idx, Good (bCo e c) φ ω → ∃ z, out φ ω idx = some z ∧
      ‖z - est (bCo e c) φ ω ρ N MM (en φ ω) idx‖ ≤ η) (hη : η < 1 / 4)
    (hwP : bitsFor P ≤ w) (hwL : ∀ pt : Pat q d, bitsFor (Det.bQ s pt * P) ≤ w)
    (hP : 2 ^ 40 ≤ P) (hPlo : (2 : ℝ) ^ ((τq : ℝ) * nn (q := q) (d := d) s + 1) ≤ P)
    (hPup : (P : ℝ) ≤ (2 : ℝ) ^ ((ηq : ℝ) * nn (q := q) (d := d) s + 1)) (hd0 : 0 < d)
    (hd : 3 * ((Fintype.card (Fin d) : ℝ) * (2 * 32) ^ 2 / ((εq : ℝ) * d) ^ 2) ≤ 1 / 2) :
    E (chkRun (w := w) e c K N MM CL CD out) (fun o => o.elim 1 (fun r =>
        if ‖r.2 - Vc (fun i => ((c i : ℤ) : ZMod P)) (r.1 ∘ e) ρ‖ < 1 / 4 then 0 else 1)) ≤
      (1 - (1 - (1 / 2 : ℝ) ^ K) ^ (Fintype.card (Co q d s) + Fintype.card (LI q d) +
          Fintype.card (Pat q d × Fin N))) +
        (3 * (2 : ℝ) ^ (-((εq : ℝ) * nn (q := q) (d := d) s)) +
          (2 * (Fintype.card (Pat q d) : ℝ) *
            (Fintype.card (Pat q d) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := q) (d := d) s) * 2 *
              (2 : ℝ) ^ (4 * (εq : ℝ) * q * d + q) * (2 : ℝ) ^ (-((11 : ℝ) / 10000 * nn (q := q) (d := d) s)) *
              ((2 : ℝ) ^ (10 * (11 / 10000 * (s : ℝ))) + 1) *
              ((2 : ℝ) ^ ((2000 : ℝ) / 4096)) ^ (q * d) * 4 ^ s / N) +
            2 * (4 ^ (q * d + s) * (q * Real.exp (-((2 : ℝ) ^ ((εq : ℝ) * d) / 2))))) /
          (1 / 4 - η) ^ 2) := by
  have hK0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ K := by
    linarith [show (1 / 2 : ℝ) ^ K ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)]
  have hK1 : 1 - (1 / 2 : ℝ) ^ K ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 / 2) ^ K by positivity]
  have main := chkProg_bad e.symm (Det.eLI q d)
    (Det.eIdx q d N) (fun _ => unifZ (w := w) P (bitsFor P) K) (labOf (w := w) (P := P) s K)
    (pIdx (w := w) (bCo e c) K N MM CL CD) out (bCo e c) ρ hN hMM1 hMM en
    (1 - (1 / 2 : ℝ) ^ K) hK0 hK1
    (fun i f hf => hφ_unifZ K hwP i f hf) (fun i f hf => hω_labOf K hwL i f hf)
    (fun φ ω hG i f hf => by
      unfold pIdx
      rw [if_neg (not_Ovf (bCo e c) φ ω CL CD hCL hCD hG i.1)]
      exact hI_idxSamp (bCo e c) φ ω N MM K hMM1 hwM i f hf)
    hout (δ := 1 / 4 - η) (by linarith)
    (bad_prob hP hPlo hPup (bCo e c)) (samp_total hP N (bCo e c) ρ)
    (fun φ => by simpa [Unc] using bias_bound hP hd0 hd (bCo e c) φ ρ)
  rw [show Fintype.card (Co q d s) = n by rw [Fintype.card_congr e.symm, Fintype.card_fin],
    Det.card_LI_eq, Det.card_Idx_eq]
  refine le_trans (le_of_eq ?_) main
  unfold chkRun
  congr 1; funext o
  cases o with
  | none => rfl
  | some r =>
    simp only [Option.elim, Vc_bCo, sub_add_cancel]
