# A Lean-checked counterexample for MathOverflow 10799

This repository formalizes the scale-dense dual-tribes counterexample to the
critical-probability conjecture discussed in
[MathOverflow 10799](https://mathoverflow.net/questions/10799/optimal-monotone-families-for-the-discrete-isoperimetric-inequality).

You can check the standalone Lean 4.33.0 version in your browser:
[Open the proof in Lean4Web](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Fkahn-kalai-conjecture-7-counterexample%2Frefs%2Fheads%2Fmain%2Flean4web%2FMO10799CounterexampleLean4Web.lean).

It proves two separate negative statements:

1. the fixed-`1000` variant registered in Formal Conjectures; and
2. the original Kahn--Kalai Conjecture 7 quantifier pattern
   `∀ C > 0, ∃ ε > 0, ...`.

The counterexample is due to Sahar Diskin and Uri Kreitner. This repository is an
independent formalization, not the discovery of the mathematical counterexample.

## Main theorems

The main FC result is stated as the literal negation of the registered formula, without hiding
the target behind an abbreviation:

```lean
theorem Mathoverflow10799.mathoverflow_10799.variants.kahn_kalai_conjecture_7_is_false :
    ¬ (∀ (n : ℕ) (_ : 2 ≤ n)
      (F : Finset (Finset (Fin n))) (_ : Mathoverflow10799.IsMonotoneIncreasing F)
      (s t : ℝ) (_ : 0 < s) (_ : s ≤ t) (_ : t < 1)
      (_ : Mathoverflow10799.μFamily t F = 1 / 2)
      (_ : t / s > 1000 * Real.log n),
      ∃ p, s ≤ p ∧ p ≤ t ∧ Mathoverflow10799.IsOptimal p F)
```

The mathlib-only file exposes the same expanded negated proposition using its local copies of
the FC definitions. Both files also prove the original Kahn--Kalai Conjecture 7 quantifier form:

```lean
theorem MO10799.kahnKalai_conjecture7_is_false :
    ¬ MO10799.KahnKalaiConjecture7
```

The Formal Conjectures version uses the definitions imported directly from
`FormalConjectures/Mathoverflow/10799.lean` and also supplies a solved `answer(False)` theorem.

## Mathematical explanation (AI-generated)

The counterexample is a **scale-dense dual-tribes family**. Its coordinates are partitioned into
disjoint blocks of many different, closely spaced sizes. The increasing family `F` consists of
the sets that meet every block. If the block sizes are `k_i`, independence gives the exact formula

$$
\mu_p(F)=\prod_i\bigl(1-(1-p)^{k_i}\bigr).
$$

The sizes and their multiplicities are chosen on a fine geometric progression. In the Lean proof
the fixed parameters are `D = 4000` and `N = 10^6`, so consecutive scales have ratio
`1 + 10⁻⁶`. For a sufficiently large number `J` of scales, continuity supplies an endpoint `t`
with `μ_t(F) = 1/2`, while the lower endpoint `s` satisfies

$$
\frac{t}{s}>1000\log n.
$$

The key scale estimate says that at every `p ∈ [s,t]`, enough block scales are simultaneously
active to make the normalized boundary too large:

$$
1000\,\mu_p(F)\log\!\frac{1}{\mu_p(F)}
   < p\,I^p(F).
$$

But the Formal Conjectures predicate `IsOptimal p F` requires the reverse weak inequality.
Therefore no `p ∈ [s,t]` is optimal, even though all the hypotheses of the registered statement
hold. This directly proves the displayed negation above.

The original Kahn--Kalai Conjecture 7 has the stronger quantifier pattern
`∀ C > 0, ∃ ε > 0, ...`. Taking `C = 1000`, the same construction can be made large enough that,
for any proposed `ε`, its entire prescribed search interval lies inside the bad interval `[s,t]`.
Thus the same families also refute the original Conjecture 7.

## Files

| Directory | Lean version | Purpose |
|---|---:|---|
| `lean/` | `v4.27.0` | Formal Conjectures dependency, pinned to commit `8adf5b7d...` |
| `lean4web/` | `v4.33.0` | Self-contained mathlib-only proof for Lean4Web |

Each directory contains exactly one `.lean` proof file. In particular,
`lean4web/MO10799CounterexampleLean4Web.lean` can be copied in full into
[Lean4Web](https://live.lean-lang.org/).

## What is formalized

The proof includes:

- the finite dual-tribes family on a literal `Fin n` cube;
- exact Bernoulli measure and pivotal/influence identities;
- an explicit injection from pivotal endpoints into the edge boundary;
- the scale telescope from the counterexample paper;
- denominator-cleared integer geometric block sizes and multiplicities;
- the half-measure root;
- the final large-`J` estimates;
- separate conclusions for the FC variant and original Conjecture 7.

## Verification

Formal Conjectures version:

```bash
cd lean
lake update
lake exe cache get
lake build
lake env lean MO10799CounterexampleFC.lean
```

Lean4Web/mathlib version:

```bash
cd lean4web
lake update
lake exe cache get
lake build
lake env lean MO10799CounterexampleLean4Web.lean
```

Both final results are kernel checked. There is no `sorry`, `admit`, `sorryAx`, custom axiom,
`native_decide`, or `unsafe` theorem. `#print axioms` reports only Lean's standard axioms:

```text
[propext, Classical.choice, Quot.sound]
```

## Sources

- [Kahn--Kalai (2006), Conjecture 7](https://arxiv.org/abs/math/0603218)
- [Scale-Dense Dual-Tribes Counterexample](https://gilkalai.wordpress.com/wp-content/uploads/2026/06/dual_tribes_more_readable.pdf)
- [Formal Conjectures: Mathoverflow/10799.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Mathoverflow/10799.lean)
- [Repository layout used as a model](https://github.com/KitaKen1/weak-tiling-counterexample)

## AI usage disclosure

This formalization was assisted by ChatGPT 5.6 sol and Codex GPT 5.6 sol with xhigh reasoning.
