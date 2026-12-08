# One-sample matroid prophet inequality, in Lean (in progress)

A from-scratch Lean 4 development aimed at the one-sample matroid prophet board of
[bigospeedrun.com](https://bigospeedrun.com/other/matroid-prophet). No Lean source of
another author is used.

**Status: `Race.bound` is not proved yet.** What is proved is the measure-theoretic
half of the problem; the combinatorial half is open.

## Proved

`MPStandalone.oneSample_of_fixedVector` (`Submission/OneSample.lean`): the one-sample
simulation. Let `A` be an online rule for a matroid `M` with a finite seed law `ν` and a
seed-determined sacrificed mask `B`, such that

- `A` is feasible (`OAI.MatroidProphet.Feasible M A`);
- `A` reads the sample only on the mask and the online value only off it, and never
  accepts a masked label (`Simulates A B`);
- for every fixed nonnegative vector `w`,
  `c * optimum M w ≤ ∑ r, ν.real {r} * worst A r w`, where `worst` is the minimum
  reward over all arrival orders.

Then `A` satisfies the body of the trusted `OneSampleAtAnySeed c` for `M`: for every
probability space, every independent sample/value pair with matching marginals, every
independent seed with law `ν` and every measurable arrival order that may depend on
everything, the reward is integrable and its mean is at least `c` times the mean
optimum.

This removes all probability spaces, measurability and integrability from the rest of
the proof. The file uses only `propext`, `Classical.choice` and `Quot.sound`, with no
`sorry`.

## Open

For every finite matroid, a rule, seed law and mask meeting the three conditions above
with `c > 5.1153e-10` (the current Lean Verified record). This is a finite,
deterministic statement, and it is the whole difficulty: the construction of OpenAI
(nested guarded flat paths, density expansions, reverse exposure, marked pivots) with
the refinements of Ryan Shea (quadratic exit bound, joint residual encoding,
three-state generator count) and the later parameter tunings.

## Files

- `Submission/MatroidProphetStatement.lean`: the trusted statement, byte-identical to
  `challenges/other-matroid-prophet/Statement.lean` of the verifier repository.
- `Submission/Simulation.lean`: glued vector, worst-order reward, measurability, the
  law of the glued vector.
- `Submission/OneSample.lean`: the simulation theorem.

Lean `v4.34.1`, Mathlib `d13f23b`. Check with `lake build Submission`.

## Credit

The simulation argument is Lemma 2.2 of OpenAI, «One Sample Suffices for Matroid
Prophet Inequalities against an Almighty Adversary» (2026), after Azar, Kleinberg and
Weinberg. The Lean text here was written independently.
