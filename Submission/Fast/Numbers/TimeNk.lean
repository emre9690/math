import Submission.Fast.Numbers.TimeGen
import Submission.Fast.Numbers.NkTop

/-!
# The time bound at parameter record `nkK n b`

`nkK n b` fixes `L = log₂ n + 6`, `F = 2L`, `Kb = n`, `Lc = 2n + 1`, `HB = 2^(⌊0.4999n⌋+3)`, `W1 = 2n`,
`W2 = nkW2 n b`, `Lc2 = n`, `R = nkR n`, `Fmax = Ntr·cap`; with `Z = nkZ n` and `R0 = nkR0 n`. Only `W2`
depends on `b`, and `W2` does not enter the cost, so the per-target bound is a function of `n` alone.
-/

open Filter Topology SS.Fast.Checksum SS.Fast.Det SS.Fast.Impl.HL

namespace SS.Fast.Numbers

/-- The per-target bound at `nkK`, with `Cout` from `outFA_spec` at `Z = nkZ n`. -/
def tmTgNk (n : ℕ) : ℕ := tmTgG nkL (fun n => n) nkLc nkHB (fun n => n) nkR nkFmax (tmCoutZ nkZ) n

/-- It is `tgTB` of the record `nkK n b`, for every `b`. -/
theorem tm_tgNk_eq (n b : ℕ) :
    let k := nkK n b
    tgTB (par n).q (par n).d n k.L k.N k.K k.Kb k.Lc k.CL k.HB k.m k.h k.Ka k.Lc2 k.R k.Ntr (tmCoutZ nkZ n) k.Fmax =
      tmTgNk n := rfl

/-- `tmMainG tmTgNk nkR0` is `sp_main`'s cost at `nkK n b` with `R = nkR0 n`, for every `b`. -/
theorem tm_mainNk_eq (n b : ℕ) :
    let p := par n
    let k := nkK n b
    (17 * n + 10 * p.Kp + 40) * (n / 2) + 6 * n + 10 + ((58 * p.cap0 + 27) * n * 2 + 36 * p.cap0 + 42) + 4 +
        ((10 * p.Kv + 13) * n + 5) + 2 + (p.K0 * (40 * nkR0 n + 63) + (38 * n + 21) + (n * p.Nv + 1) *
          ((8 + tgTB p.q p.d n k.L k.N k.K k.Kb k.Lc k.CL k.HB k.m k.h k.Ka k.Lc2 k.R k.Ntr (tmCoutZ nkZ n) k.Fmax)
            + 9) + 40) = tmMainG tmTgNk nkR0 n := rfl

theorem tm_nkZ : tmN nkZ tmAC :=
  tm_Z_lin nkZ 2 fun n => by unfold nkZ; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem tm_tgNk : tmN tmTgNk (tmAC + e45) := by
  have hHB : tmN nkHB tmAC := by
    have := tmN_two_pow_lin (fun n => 4999 * n / 10000 + 3) 10000 4999 0 30000 (by norm_num) (fun n => by omega)
    exact tmN_le (by unfold tmAC; norm_num) (tmN_mono (fun n => le_refl _) this)
  have hL : tmN nkL 0 := tmN_mono (fun n => by unfold nkL; omega) (tmN_lin 2 0)
  exact tm_tgG hL tmN_id (tmN_lin 2 1) hHB tmN_id tm_Rt tm_Fmax (tm_CoutZ tm_nkZ)

/-- **The time bound at parameters**: `BigO (tmTG B N0 Ci tmTgNk nkR0) 0.49995`. -/
theorem tm_bigO_nk (B N0 : ℕ) (Ci : ℕ → ℕ) (hCi : tmN Ci (4999 / 10000)) :
    BigOSpeedrun.SubsetSum.BigO (tmTG B N0 Ci tmTgNk nkR0) (49995 / 100000) :=
  tm_bigO_gen B N0 Ci tmTgNk nkR0 hCi tm_tgNk tm_R0

end SS.Fast.Numbers
