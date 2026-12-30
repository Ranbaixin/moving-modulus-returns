# Sparse returns in a Fibonacci recurrence with a moving modulus

Start at 1, 1. At index n ≥ 2 take the sum of the previous two terms modulo n. How often can the value be small? In any X consecutive positions, each fixed nonnegative integer occurs at most O(X/log X) times, with a constant that may depend on that integer. The starting position can be arbitrarily large. The same estimate holds for terms in a fixed-width band around any point of a fixed rational grid scaled by the index. This leaves open whether every nonnegative integer occurs infinitely often.

Read the [mathematical proof and related work](Theorem.md). The [independent specification](Challenge.lean) and [solution](Solution.lean) give the precise claims. Both define the same recurrence and count visits in half-open intervals.

| Theorem in ReturnWindow | Content |
|---|---|
| windowBound | At most C hits in a sufficiently late window of width w |
| translatedBound | Count in a translated interval for any block width |
| logBound | Explicit logarithmic rate for every positive interval length |
| gridSparsity | Zero upper Banach density of grid hits |
| valueSparsity | Zero upper Banach density of occurrences of one value |

## Reproduction

Use Lean 4.37.1 with its bundled Lake and Std. Run "lake build Solution" and then "lake build Challenge". The five specification holes appear exclusively in Challenge. Solution has no imports from Challenge. [Comparator configuration](comparator.json) lists the five target declarations and the permitted axioms.

OpenAI Codex (GPT-6) and its native subagents developed the derivations, produced the Lean code and exposition, conducted literature searches and checked the work. The development uses the Lean default kernel, con-ron and Lake's comparison and axiom checks. No claim of peer review or priority is made.
