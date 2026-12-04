# Subset Sum in time O(2^(0.499905723 n)), in Lean

A Lean 4 proof of

```lean
theorem Race.bound : BigOSpeedrun.SubsetSum.SolvedInTime ((499905723 : Rat) / 1000000000)
```

for the Subset Sum board of [bigospeedrun.com](https://bigospeedrun.com/subset-sum):
a randomized word-RAM program that runs in time O(2^(0.499905723 n)) on every random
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
formalization. Its existing whole-run growth rate, `0.4999 + 6/2^20 + 1/2^45`,
is strictly below the new exponent.

## Layout

- `Submission.lean`: exports `Race.bound`.
- `Submission/Fast/Main.lean`: the main theorem `solved`.
- `Submission/Fast/Impl`, `HL`: the program and its correctness on the machine.
- The other folders under `Submission/Fast`: the math of the algorithm and the
  error and time bounds.
