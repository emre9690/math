# Exact DFT race (bigospeedrun.com/exact-dft): feasibility notes

Status: research notes only. No proof here yet.

## Where the board stands (2026-12-08)

- Trusted statement: one `DFTProgram` in the exact scalar/index RAM with work
  `O(n * sqrt(log n) * exp(C * sqrt(log log n)))`; smaller rational `C` ranks higher,
  compared after rounding up to 4 decimals. An exact saving of `1/2`
  (`O(n sqrt(log n))`) would rank first.
- Leader: josephbebel/exact-dft-quantitative-proof @ 0278c35, verifier issue #241,
  `C ~ 2.2075921853` (rounded 2.2076), Lean Verified. About 114k Lean lines.
- To take first place a proof needs `C <= 2.2075`, or the exact `1/2` saving.

## Where the leader's constant comes from

`C_inf = 1 / (2 (1 - 1/sqrt 2) sqrt(F_inf))`,
`F_inf = 1/log 3 - log(17/8) / (2 (log 3)^2) ~ 0.59798`.

- `1/(1 - 1/sqrt 2)`: geometric sum over recursion levels. Each level uses
  `m = k^(1/2 - o(1))` commuting queries on a width-`k` Walsh transform and recurses
  on width about `k/m ~ sqrt k`; the per-level overhead is `2^beta` with
  `beta ~ sqrt(log m / (2 ln2 F_inf))`.
  With `m = k^a` the sum is `sqrt(a) / (1 - sqrt(1-a))`, decreasing in `a`
  (3.146 at a = 1/3, the previous record; 2.414 at a = 1/2; 1 as a -> 1).
- `a <= 1/2` is forced by the "ordinary bill": the non-recursive work is about `2m`
  events per row (`Cube/CountingWeight.lean`, `ordinary_margin` in `Cube/Policy.lean`)
  and must stay below `sqrt k`.
- `F_inf` is the label capacity of the multiscale cover: `3^L <= 2^beta` (leaf
  branching `3^n`) and `2^r 17^(2S) <= 4^beta 8^(2S)` (eligible block states
  `6 (17/8)^n`, `Multiscale/Cover.lean`), giving capacity `2 ln2 F_inf beta^2`.

## Routes to a real improvement

1. Break `m <= sqrt k`: an evaluation of the degree-`sqrt(m log m)` predictor with
   `o(m)` ordinary operations per row. Any `a > 1/2` lowers `C` (a = 0.6 gives a factor
   0.871, i.e. `C ~ 1.92`). This is a new algorithmic ingredient; none known.
2. A denser label cover (larger `F_inf`). Checked: moving the balanced target
   `floor((n-|D|)/2)` to another fraction raises the state/branching capacity slightly
   but the flip bank then covers each item with exponentially small probability
   `2^(-(1-H(tau))(n-|D|))`, which costs more than it gains. No improvement found.
3. Exact `O(n sqrt(log n))`: open (OpenAI, "The logarithmic exponent of finite Fourier
   transforms", Nov 24 2026, leaves epsilon = 0 open even for linear circuits).

Changing only the rational `C` cannot help: the leader's value is already the closest
40-digit rational above the limit of its construction.
