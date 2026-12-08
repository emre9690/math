# Subset Sum in time O(2^(0.49990477 n)), in Lean

A Lean 4 proof of

```lean
theorem Race.bound : BigOSpeedrun.SubsetSum.SolvedInTime ((49990477 : Rat) / 100000000)
```

for the Subset Sum board of [bigospeedrun.com](https://bigospeedrun.com/subset-sum):
a randomized word-RAM program that runs in time O(2^(0.49990477 n)) on every random
outcome and answers correctly with probability at least 2/3.

- `Submission/Statement.lean` is the trusted statement, copied unchanged from
  `challenges/subset-sum/Statement.lean` of the verifier repository.
- The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`,
  with no `sorry` and no `native_decide`.
- Lean `v4.34.1`, Mathlib `d13f23b`. Check with `lake build Submission`.

## Credit

The improved exponent was proved and submitted by emre9690, building on the
original `0.49995` Lean formalization by 4latte and Chiikabu Labs, assisted by
Claude Duet by Anthropic.

The algorithm follows the paper «Subset Sum in Time O(2^0.49n)» (OpenAI,
4 October 2026), using the same algorithm and parameters as the original Lean
formalization. The time analysis is sharper than the original one: blocks have
`d = 2^55 (log₂ n + 1)` coordinates and polynomially many labels each, so the
number of block patterns and the per-block rounding factor `2^q` are `2^o(n)`
(`tmN_blocks`, `tm_nPat`, `tm_two_pow_q` in `Submission/Fast/Numbers`) rather
than `2^(n/2^45)` and `2^(n/2^20)`. The whole-run growth rate is therefore
`0.4999 + 5/2^20`, strictly below the new exponent.

## Layout

- `Submission.lean`: exports `Race.bound`.
- `Submission/Fast/Main.lean`: the main theorem `solved`.
- `Submission/Fast/Impl`, `HL`: the program and its correctness on the machine.
- The other folders under `Submission/Fast`: the math of the algorithm and the
  error and time bounds.
