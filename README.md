# Backfill interval propagation

A formal treatment of a familiar data engineering rule: when historical data changes, a backfill may need to extend beyond the corrected interval.

**Paper:** [On the Necessary and Sufficient Expansion of Backfill Intervals in Windowed Data Pipelines](Backfill_Alex_Dahl.pdf)  
**Author:** Alex Dahl (alex@dahl.dev)

## Main result

For a trailing rolling sum of width $w \geq 1$, a source correction confined to the interval $[a,b]$ requires the following minimum backfill interval to guarantee agreement with a full refresh:

$$B_{\min} = [a,\ b+w-1]$$

This bound is both necessary and sufficient in the worst case. No output outside the interval can change, and every output inside it can change under some admissible correction.

For a composition of $n$ trailing rolling sums, the extensions are additive:

$$B_{\min} = \left[a,\ b+\sum_{i=1}^{n}(w_i-1)\right]$$

For example, correcting days 3–5 of a source feeding a three-day trailing rolling sum requires recomputing days 3–7.

The model assumes discrete, consecutive temporal partitions and fixed-width trailing rolling sums. It does not claim that every potentially affected output actually changes.

## Formalization

[Backfill.lean](Backfill.lean) contains a Lean 4 formalization using Mathlib, covering:

- Exact expansion of the dependency interval.
- Invariance of outputs outside that interval.
- Existence of a correction affecting any output inside it.
- Composition of two trailing-window dependency relations.

The full composition result is proved in the paper.
