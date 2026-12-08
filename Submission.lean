import Submission.Final

/-!
# Average sensitivity of polynomial threshold functions: `AS ≤ C d √n`

Standalone proof of `BigOSpeedrun.AverageSensitivity.Bound C` for a rational `C` just above
`8 / √(2π)`, written from scratch for github.com/emre9690/math.

Mathematical source: the weighted-grading argument of the OpenAI preprint "Average Sensitivity of
Polynomial Threshold Functions" (2026), which gives the constant `8 / √(2π)`. The only files not
written here are `Submission/Model.lean` (OpenAI's frozen model definitions) and
`Submission/Statement.lean` (the Big O Speedrun target), reproduced unchanged as the verifier
requires; they keep their own headers.

Layout: `Cube` (characters), `Basis` (weighted orthonormal graded basis), `Grading` (grading
operator, edge recovery), `Cert` (dual certificates), `Binom` (centred binomial sum, Wallis),
`Core` (edge count for nowhere-zero polynomials), `Final` (arbitrary polynomials, numerics, `π`).
-/

theorem Race.bound : BigOSpeedrun.AverageSensitivity.Bound
    ((797884560802865355879892119868763737 : ℚ) / 250000000000000000000000000000000000) := by
  intro n d hn hd hdn p hp
  have hπ := AvgSens.pi_gt_d38
  have h := AvgSens.avgSens_le
    (C := (797884560802865355879892119868763737 : ℝ) / 250000000000000000000000000000000000)
    (by norm_num) (by
      have : (32 : ℝ) ≤ ((797884560802865355879892119868763737 : ℝ) /
          250000000000000000000000000000000000) ^ 2 *
          3.14159265358979323846264338327950288419 := by norm_num
      nlinarith [this]) n d hn hd hdn p hp
  simpa using h
