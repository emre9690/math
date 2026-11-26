import Submission.Fast.HL.ChkIdx
import Submission.Fast.Assembly.ChkBound
import Submission.Fast.Det.Out

/-!
# The pattern loop of the checksum stage

`patLoop patC`: for each pattern index `p < nPat` (register `cP`), while the flag `cFl` is up, run one pattern
step `patC`. `PatSpec`: what one step must do: on overflow, drop the flag without drawing; else draw the pattern's
`N` indices (`idxSamp (sCnt …)`), and on success add `outPt` of the pattern to the signed accumulator `cA1, cA2`.
`patLoop_run`: the loop then reads the words of the fold of all index draws `pIdx` in the order `eIdx`, and the
accumulator holds the sum of `outPt` over the patterns.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum

namespace SS.Fast.Impl.HL

scoped notation "cNC" => (1205 : ℕ)
scoped notation "cNL" => (1206 : ℕ)
scoped notation "cP" => (1207 : ℕ)
scoped notation "cNP" => (1208 : ℕ)
scoped notation "cA1" => (1209 : ℕ)
scoped notation "cA2" => (1210 : ℕ)

def patLoop (patC : Cm) : Cm := .rep cP cNP (.ite (.k 0) (.r cFl) patC .skip)

section
variable (E : Env) (ρw : ℕ → BitVec E.w)
variable {P : ℕ} [NeZero P] {q d s : ℕ} {n : ℕ} (e : Fin n ≃ Co q d s) (F L N MM : ℕ)
variable (b : Co q d s → ZMod P) (ρ : ZMod P) (K CL CD : ℕ) (x0 : Fin MM)

/-- The index draws in the machine's order, as a function of the machine index. -/
noncomputable def gIdx (φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (j : ℕ) :
    Prog (BitVec E.w) (Option (Fin MM)) :=
  if h : j < Det.nPat q d * N then pIdx (w := E.w) b K N MM CL CD φ ω ((Det.eIdx q d N).symm ⟨j, h⟩) else ret none

/-- The draws of one pattern. -/
def blkD (m : ℕ) (r : ℕ) : Option (List (Fin MM)) × ℕ :=
  dfold ρw (fun _ => idxSamp (w := E.w) m MM K) N (some [], r)

/-- The output sum of the first `k` patterns, from the list of drawn indices. -/
noncomputable def accS (φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (l : List (Fin MM)) (k : ℕ) :
    ℤ × ℤ :=
  ∑ p ∈ range k, if h : p < Det.nPat q d then
    Det.outPt e F L N MM b φ ω ρ ((Det.ePat q d).symm ⟨p, h⟩) (fun t => l.getD (p * N + t.val) x0) else 0

/-- **What one pattern step does.** -/
def PatSpec (patC : Cm) (Ctx : (Co q d s → ZMod P) → (LI q d → Option (ZMod P)) → St → Prop) (Cp : ℕ) : Prop :=
  ∀ φ ω (pt : Pat q d) (A : ℤ × ℤ) (τ : St), Ctx φ ω τ → τ.reg cFl = 1 → τ.reg cP = (Det.ePat q d pt).val →
    τ.reg cA1 = zenc E.w A.1 → τ.reg cA2 = zenc E.w A.2 →
    Runs E patC τ fun τ' c => c ≤ Cp ∧ Ctx φ ω τ' ∧
      (Ovf b φ ω CL CD pt → τ'.pos = τ.pos ∧ τ'.reg cFl = 0) ∧
      (¬ Ovf b φ ω CL CD pt →
        τ'.pos = (blkD E ρw N MM K (sCnt b φ ω MM pt) τ.pos).2 ∧
        τ'.reg cFl = (if (blkD E ρw N MM K (sCnt b φ ω MM pt) τ.pos).1.isSome then 1 else 0) ∧
        ∀ u, (blkD E ρw N MM K (sCnt b φ ω MM pt) τ.pos).1 = some u →
          τ'.reg cA1 = zenc E.w (A + Det.outPt e F L N MM b φ ω ρ pt (fun t => u.getD t.val x0)).1 ∧
          τ'.reg cA2 = zenc E.w (A + Det.outPt e F L N MM b φ ω ρ pt (fun t => u.getD t.val x0)).2)

theorem eIdx_symm_blk (p t : ℕ) (hp : p < Det.nPat q d) (ht : t < N) (h : p * N + t < Det.nPat q d * N) :
    (Det.eIdx q d N).symm ⟨p * N + t, h⟩ = ((Det.ePat q d).symm ⟨p, hp⟩, ⟨t, ht⟩) := by
  apply (Det.eIdx q d N).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp [Det.eIdx, finProdFinEquiv]
  ring

theorem eIdx_val (pt : Pat q d) (t : Fin N) : ((Det.eIdx q d N) (pt, t)).val = (Det.ePat q d pt).val * N + t.val := by
  simp [Det.eIdx, finProdFinEquiv]; ring

/-- The loop invariant. -/
def LInv (Ctx : (Co q d s → ZMod P) → (LI q d → Option (ZMod P)) → St → Prop) (φ : Co q d s → ZMod P)
    (ω : LI q d → Option (ZMod P)) (p0 k : ℕ) (τ : St) : Prop :=
  Ctx φ ω τ ∧ τ.pos = (dfold ρw (gIdx E N MM b K CL CD φ ω) (k * N) (some [], p0)).2 ∧
    τ.reg cFl = (if (dfold ρw (gIdx E N MM b K CL CD φ ω) (k * N) (some [], p0)).1.isSome then 1 else 0) ∧
    ∀ l, (dfold ρw (gIdx E N MM b K CL CD φ ω) (k * N) (some [], p0)).1 = some l →
      τ.reg cA1 = zenc E.w (accS e F L N MM b ρ x0 φ ω l k).1 ∧
      τ.reg cA2 = zenc E.w (accS e F L N MM b ρ x0 φ ω l k).2

theorem accS_congr (φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (l l' : List (Fin MM)) (k : ℕ)
    (h : ∀ i < k * N, l.getD i x0 = l'.getD i x0) :
    accS e F L N MM b ρ x0 φ ω l k = accS e F L N MM b ρ x0 φ ω l' k := by
  unfold accS
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  split_ifs with h1
  · congr 1; funext t
    apply h
    have := t.isLt
    calc p * N + t.val < p * N + N := by omega
      _ = (p + 1) * N := by ring
      _ ≤ k * N := Nat.mul_le_mul_right _ (by omega)
  · rfl

theorem patLoop_run (patC : Cm) (Ctx : (Co q d s → ZMod P) → (LI q d → Option (ZMod P)) → St → Prop) (Cp : ℕ)
    (hS : PatSpec E ρw e F L N MM b ρ K CL CD x0 patC Ctx Cp) (hN : 0 < N)
    (hCset : ∀ φ ω τ v, Ctx φ ω τ → Ctx φ ω (τ.set cP v))
    (φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (σ : St) (hC : Ctx φ ω σ)
    (hF : σ.reg cFl = 1) (hA1 : σ.reg cA1 = 0) (hA2 : σ.reg cA2 = 0) (hNP : σ.reg cNP = Det.nPat q d)
    (hNPw : Det.nPat q d < 2 ^ E.w) (hw : 1 ≤ E.w) :
    Runs E (patLoop patC) σ fun τ c => c ≤ Det.nPat q d * (Cp + 7) + 3 ∧
      LInv E ρw e F L N MM b ρ K CL CD x0 (Ctx := Ctx) φ ω σ.pos (Det.nPat q d) τ := by
  unfold patLoop
  have h1w : (1 : ℕ) < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  refine runs_rep (by rw [hNP]; exact hNPw) (Cp + 4) (LInv E ρw e F L N MM b ρ K CL CD x0 (Ctx := Ctx) φ ω σ.pos)
    ⟨hC, by simp [dfold], by simp [dfold, hF], fun l hl => by
      simp [dfold] at hl; subst hl; simp [accS, hA1, hA2, zenc]⟩ ?_ ?_
  · intro k hk τ ⟨hCt, hpos, hFl, hacc⟩
    rw [hNP] at hk
    set G := gIdx E N MM b K CL CD φ ω with hG
    have hsplit : dfold ρw G ((k + 1) * N) (some [], σ.pos) =
        dfold ρw (fun j => G (k * N + j)) N (dfold ρw G (k * N) (some [], σ.pos)) := by
      rw [show (k + 1) * N = k * N + N by ring, dfold_add]
    have hCt' := hCset φ ω τ k hCt
    rcases hD : dfold ρw G (k * N) (some [], σ.pos) with ⟨_ | l, r⟩
    · rw [hD] at hFl hpos
      simp only [Option.isSome_none, Bool.false_eq_true, if_false] at hFl
      refine runs_ite (by okt []; omega) (by okt [hFl]; omega) (fun h => by simp [hFl] at h) (fun _ => ?_)
      refine runs_skip ⟨by simp only [ecost_k, ecost_r, cc_zero]; omega, hCt', ?_, ?_, ?_⟩
      · rw [hsplit, hD, dfold_none]; simpa using hpos
      · rw [hsplit, hD, dfold_none]; simpa using hFl
      · intro l' hl'; rw [hsplit, hD, dfold_none] at hl'; cases hl'
    · rw [hD] at hFl hpos
      simp only at hpos
      simp only [Option.isSome_some, if_true] at hFl
      have hlen : l.length = k * N := dfold_length ρw G (k * N) σ.pos l (by rw [hD])
      obtain ⟨a1, a2⟩ := hacc l (by rw [hD])
      set pt := (Det.ePat q d).symm ⟨k, hk⟩ with hpt
      have hpv : (Det.ePat q d pt).val = k := by rw [hpt, Equiv.apply_symm_apply]
      have hGb : ∀ j (hj : j < N), G (k * N + j) = pIdx (w := E.w) b K N MM CL CD φ ω (pt, ⟨j, hj⟩) := by
        intro j hj
        have hlt : k * N + j < Det.nPat q d * N := by
          calc k * N + j < k * N + N := by omega
            _ = (k + 1) * N := by ring
            _ ≤ Det.nPat q d * N := Nat.mul_le_mul_right _ hk
        rw [hG, gIdx, dif_pos hlt, eIdx_symm_blk N k j hk hj hlt]
      refine runs_ite (by okt []; omega) (by okt [hFl]; omega) (fun _ => ?_) (fun h => by simp [hFl] at h)
      have hR := hS φ ω pt (accS e F L N MM b ρ x0 φ ω l k) (τ.set cP k) hCt' (by simp [hFl])
        (by simp [hpv]) (by simpa using a1) (by simpa using a2)
      refine hR.mono fun τ' c ⟨hc, hC', hO, hNO⟩ => ⟨by simp only [ecost_k, ecost_r, cc_zero]; omega, hC', ?_⟩
      simp only [St.set_pos] at hO hNO
      by_cases hov : Ovf b φ ω CL CD pt
      · obtain ⟨h1, h2⟩ := hO hov
        have hf : dfold ρw (fun j => G (k * N + j)) N (some l, r) = (none, r) := by
          rw [dfold_pre, dfold_fail ρw _ N hN (fun j hj => by rw [hGb j hj]; unfold pIdx; rw [if_pos hov])]
          rfl
        refine ⟨by rw [hsplit, hD, hf, h1, hpos], by rw [hsplit, hD, hf, h2]; rfl, fun l' hl' => ?_⟩
        rw [hsplit, hD, hf] at hl'; cases hl'
      · obtain ⟨h1, h2, h3⟩ := hNO hov
        have hb : dfold ρw (fun j => G (k * N + j)) N (some [], r) = blkD E ρw N MM K (sCnt b φ ω MM pt) r := by
          unfold blkD
          exact dfold_congr ρw _ _ N (fun j hj => by rw [hGb j hj]; unfold pIdx; rw [if_neg hov]) _
        have hf : dfold ρw (fun j => G (k * N + j)) N (some l, r) =
            ((blkD E ρw N MM K (sCnt b φ ω MM pt) r).1.map (fun u => l ++ u),
              (blkD E ρw N MM K (sCnt b φ ω MM pt) r).2) := by
          rw [dfold_pre, hb]
        simp only [hpos] at h1 h2 h3
        refine ⟨by rw [hsplit, hD, hf, h1], ?_, ?_⟩
        · rw [hsplit, hD, hf, h2]
          rcases (blkD E ρw N MM K (sCnt b φ ω MM pt) r).1 <;> rfl
        · intro l' hl'
          rw [hsplit, hD, hf] at hl'
          simp only [Option.map_eq_some_iff] at hl'
          obtain ⟨u, hu, rfl⟩ := hl'
          obtain ⟨e1, e2⟩ := h3 u hu
          have hacc' : accS e F L N MM b ρ x0 φ ω (l ++ u) (k + 1) =
              accS e F L N MM b ρ x0 φ ω l k + Det.outPt e F L N MM b φ ω ρ pt (fun t => u.getD t.val x0) := by
            unfold accS
            rw [Finset.sum_range_succ, dif_pos hk]
            have := accS_congr e F L N MM b ρ x0 φ ω (l ++ u) l k (fun i hi => by
              rw [List.getD_append _ _ _ _ (by omega)])
            unfold accS at this
            rw [this]
            congr 2
            funext t
            rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left]
          rw [hacc']; exact ⟨e1, e2⟩
  · intro τ c' hc' hI
    rw [hNP] at hc' hI ⊢
    obtain ⟨hCt, hpos, hFl, hacc⟩ := hI
    refine ⟨by omega, hCset φ ω τ _ hCt, by simpa using hpos, by simpa using hFl, fun l hl => ?_⟩
    obtain ⟨a1, a2⟩ := hacc l hl
    exact ⟨by simpa using a1, by simpa using a2⟩

end

end SS.Fast.Impl.HL
