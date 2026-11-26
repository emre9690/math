import Submission.Fast.Det.Out

/-!
# The per-pattern output as the machine computes it

`keyOf B Rq x`: the frequency `h B + l` of the match with key `x = (h Rq + rc) B + l`.
`vX c x`: the value of that match, scaled by `c` (`c = Mc` for sampled patterns, `c = 1` for the direct sum).
`outL`: the pattern's output from the match-key list `AK` (the list `allK` of the key lists) and the sample
indices `u`.
-/

open Finset SS.Fast.Checksum SS.Fast.Det

namespace SS.Fast.Impl.HL.OM

variable {P : ℕ} [NeZero P] {q d s : ℕ}

/-- The frequency of a match key. -/
def keyOf (B Rq x : ℕ) : ℕ := x / (Rq * B) * B + x % B

section
variable {n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ)
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)

open Classical in
/-- The value of the match with key `x`, scaled by `c`. -/
noncomputable def vX (c x : ℕ) : ℤ × ℤ :=
  if keyOf (Bz s pt) (Rmax d ^ q) x < P ∧
      patOf (xk b φ ((keyOf (Bz s pt) (Rmax d ^ q) x : ℕ) : ZMod P)) = pt then
    dvZ (smulZ c (pJ e F L b φ ρ (keyOf (Bz s pt) (Rmax d ^ q) x)))
      (mu b φ ω pt (x / (Rmax d ^ q * Bz s pt)) (x % Bz s pt))
  else 0

open Classical in
/-- The pattern's output from its match keys and its sample indices. -/
noncomputable def outL (N : ℕ) (AK : List ℕ) (u : Fin N → ℕ) : ℤ × ℤ :=
  if Valid pt ∧ TabOK pt ∧ Samp s pt ∧ 0 < AK.length then
    dvZ (∑ t, if u t < AK.length then vX e F L b φ ω ρ pt AK.length (AK.getD (u t) 0) else 0) N
  else if Valid pt ∧ TabOK pt then (AK.map (vX e F L b φ ω ρ pt 1)).sum else 0

end

end SS.Fast.Impl.HL.OM
