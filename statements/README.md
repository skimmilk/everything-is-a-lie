# Open Conjecture Statements (`statements/`)

This directory holds reviewed, anti-vacuous Lean 4 formal statements of our open research targets.

## Discipline

1. **Prefer zero-`sorry` `Prop` definitions:** Define the target proposition cleanly as `def Target : Prop := ...` inside `lean/EverythingIsALie/` or `statements/` (so the entire workspace compiles with **zero `sorry`**) and pair every target with an explicit **non-vacuity sanity check** (e.g., proving a witness satisfies the hypotheses, or showing a strictly weaker statement is false).
2. **No uninterpreted predicate fields:** Every structure in a statement must carry concrete mathematical meaning (no vacuous `Prop` fields that a proof could instantiate to `True`/`False`).
3. **Review statements before proving:** Review every target's type signature for vacuity before building proofs against it.
