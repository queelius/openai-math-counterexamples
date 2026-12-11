# Family 050 gluing exponent and bidegrees

Alexander Richard Towell, with substantial Anthropic Claude assistance on
the original ledger and OpenAI Codex assistance on review and the Lean proof.

The Lean proof checks the three explicit relative matrices from Section 2.
Their determinant is one and their orders are 6, 6 and 8. Their common
exponents are exactly the multiples of 24. The proof also identifies the
radical used in the calculation with the paper's complex exponential.

For every even degree n, the alternating bidegree recursion gives all
n + 1 displayed factors and their total after the common twist. With
m at least one and n at least two, all coordinates of the listed factors
are nonnegative exactly when n − 1 ≥ 3m. This is a statement about the
line degrees in Proposition 3.1. The vector bundle, exact sequences,
and the implication to very ampleness belong to the manuscript.

Use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
bash reproduce.sh
```

The controls check the common exponents 24 and 12 and the boundary
example m = 2, n = 6. The mutated degree condition is rejected. Set
`FAMILY050_LEAN_ENV` to reuse a Lake environment with the pinned toolchain.
The Lean code is MIT licensed. [Original audit](https://github.com/piiiico/openai-math-counterexamples/pull/77)
