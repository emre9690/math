# Average sensitivity of polynomial threshold functions

Lean 4 proof of `BigOSpeedrun.AverageSensitivity.Bound C` (the `average-sensitivity` profile of
[bigospeedrun/verifier](https://github.com/bigospeedrun/verifier)) with

    C = 797884560802865355879892119868763737 / 250000000000000000000000000000000000

which is within `1e-35` of `8 / sqrt(2 pi)`: for every real polynomial `p` of total degree at most
`d` in `n` variables, `AS(sign p) <= C d sqrt(n)`.

`Submission.lean` exports `Race.bound`. The proof files under `Submission/` (`Cube`, `Basis`,
`Grading`, `Cert`, `Binom`, `Core`, `Final`) were written from scratch, following the
weighted-grading argument of the OpenAI preprint "Average Sensitivity of Polynomial Threshold
Functions". `Submission/Model.lean` and `Submission/Statement.lean` are the verifier's frozen
definitions (see `LICENSE` and `NOTICE`).

Build: Lean `v4.33.1`, `lake build`.
