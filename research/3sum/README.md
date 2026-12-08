# 3SUM: structural improvement feasibility

**Outcome: no new verified bound, no submission, and no claim of novelty.**
The two structural directions examined did not produce a candidate that meets the request. This is a bounded negative result, not an impossibility theorem for 3SUM.

## Baseline and provenance

- The live site snapshot `https://bigospeedrun.com/chat-knowledge.json` reports **O(n^1.9202794081847461)**, Lean Verified, for [verifier issue 229](https://github.com/bigospeedrun/verifier/issues/229).
- Its exact exponent is `19202794081847461/10000000000000000`; submitted source is [mvp593/math, 29917d6c7c363b1b2127772687ff22b09ca4da97](https://github.com/mvp593/math/tree/29917d6c7c363b1b2127772687ff22b09ca4da97).
- The site explicitly identifies the latest gain as tighter constants and margins in **Wang-jiong-han's** proof, not a new weighted-cache construction. Inherited credits also include c0ldzy17, Joshua Wharton, Hrishik Sai Bojnal, Anthropic, Josh Alman and Virginia Vassilevska Williams.
- The six source files inspected in the current checkout were compared by Git blob hash against that exact submission: the entry point, weighted Parameters, GlobalParameters, Cache, TernaryFinalSolver, and ThreeSum/TernaryJointType all match.
- `emre9690/math` and `bigospeedrun/verifier` were not modified. No PR, leaderboard issue, or credit claim was created.

## Existing parameter barrier

[Wang-jiong-han's original source](https://github.com/Wang-jiong-han/3sum-weighted-cache/tree/e1ae71db2231f172c6541820e2ce0a54aa14fc64) contains `Submission/Optimality/Certified.lean` and `PROOF.md`.

`CacheOptimality.no_better_cache_parameters` gives a lower bound of **1.92027940818** for the six-term additive weighted-cache objective, over all admissible ternary distributions, monotone digit costs, cutoffs and Gibbs multipliers. The latest record is only **0.0000000000047461** above that bound.

This is a lower bound on that analytic objective, **not** on arbitrary 3SUM algorithms or all cache designs. It ships in the source of [issue 99](https://github.com/bigospeedrun/verifier/issues/99), whose verified target is the upper bound `Race.bound`; the barrier theorem is not that target. This session read the barrier's definitions and source but **did not replay it in Lean**, so it is relied on here as unreplayed source.

Merely changing weights, decimal constants, margins or final slack would not meet the requested structural novelty.

## Direction 1: discard cache states no valid query can reach

A query has fixed digit frequencies π = (0.812055907769638, 0.158651094452268, 0.029292997778094). A state with frequencies β can lie below some such query coordinatewise exactly when:

- β₂ ≤ π₂;
- β₁ + β₂ ≤ π₁ + π₂.

This suggests a genuinely different bank: intersect the existing weighted downset with these reachability constraints.

**Finding:** these constraints do not remove the entropy-maximizing type of the current bank. Therefore this pruning does not lower its leading exponential state-count rate at the current parameters.

The existing bank uses costs (0,1369,2740) and cutoff slope 279.0453661435908961. Its maximum-entropy distribution has masses proportional to `(1, y^1369, y^2740)`, where the expected cost equals the cutoff. Exact integer cross-multiplications bracket that root by:

```
199750991630287 / 200000000000000 < y* <
199750991630288 / 200000000000000
```

At the upper endpoint, the frequencies are approximately:

| Frequency | Value | Reachability cap |
|---|---:|---:|
| β₂ | 0.027107192155114 | 0.029292997778094 |
| β₁ + β₂ | 0.176684737546229 | 0.187944092230362 |

Both inequalities have strict slack. The root lies strictly between exact opposite-sign cost comparisons; the two upper-tail probabilities increase with y. Thus the unconstrained bank maximizer survives the proposed intersection. By the standard finite-alphabet method of types, the unrestricted and pruned banks have the same exponential count rate. This analytic argument is **not newly formalized in Lean**.

The standalone Python probe checks the signs and caps with integer arithmetic, exhaustively checks the reachability criterion on **6,652** `(query type, state)` cases through length 5, and counts finite banks at lengths 30, 100, 300 and 1000. Small-length counts do not constitute the asymptotic argument.

This rules out this particular pruning as an exponent improvement at the current schedule; it does not rule out other schedules or algorithms.

## Direction 2: increase the digit alphabet

A floating-point exploration extrapolated the six-term ledger to four and five digits. Six deterministic local-optimization starts per alphabet produced these best feasible objective values:

| Digits | Best sampled objective | Interpretation |
|---|---:|---|
| 3 | 1.920279408185 | Reproduces the existing neighborhood |
| 4 | 1.920344287859 | Worse than the record |
| 5 | 1.920346206292 | Worse than the record |

These are **heuristics, not global minima, rigorous bounds, or implementations**. The larger-alphabet ledger itself has not been connected to a word-RAM solver. A better region could have been missed.

A direct substitution of `Fin 4` for `Fin 3` also breaks a specific existing lemma: the source and output marginals no longer force a unique joint digit type. The exact counterexample uses output counts `(1,2,3,4)` and both source counts `(4,3,2,1)`, which satisfy the same uniform-split marginal formula:

```
J = [1 1 1 1]       J' = [1 2 0 1]
    [1 1 1 0]            [0 1 2 0]
    [1 1 0 0]            [2 0 0 0]
    [1 0 0 0]            [1 0 0 0]
```

Their row sums, column sums and anti-diagonal sums agree, but J ≠ J'. All entries are nonnegative and only allowed cells a+b ≤ 3 are used. The probe verifies this exactly. A four-digit construction would need new joint-type/cover and projection-fiber reasoning, enumeration, reconstruction, machine contracts and final cost proofs—not just a parameter replacement. The counterexample is not a proof that such a construction is impossible, nor a claim that this observation is new.

## Reproduction and scope

Files in this folder:

- `probe_reachability.py`: Python 3.10+ standard library, exact arithmetic checks.
- `reachability-results.json`: recorded output.
- `probe_alphabet.py`: NumPy/SciPy exploratory optimization; tested with SciPy 1.15.3.
- `alphabet-results.json`: recorded heuristic output.

Run the exact probe with `python3 probe_reachability.py`. The alphabet script writes its JSON beside itself and may emit normal SLSQP bound-clipping warnings. No Lean, Comparator or nanoda execution occurred in this session, and neither script is an end-to-end 3SUM implementation.

**Decision:** do not submit a retune or disguise inherited work as a novel record. No justified novel Lean-verifiable improvement was found in the examined directions.
