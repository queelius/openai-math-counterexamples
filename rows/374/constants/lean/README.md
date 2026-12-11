# The sharp scalar constant in the Brenier midpoint bound

Alexander Richard Towell, with Anthropic Claude assistance on the original
ledger and OpenAI Codex assistance on the Lean proof.

For nonnegative real numbers A, B and R, the scalar premise

    A/4 ≤ R²B/8 + (R/2)√(AB)

is equivalent to A ≤ (5/2 + √6)R²B. Put x = √A and y = R√B.
The premise becomes (x − y)² ≤ (3/2)y². Since x and y are
nonnegative, the lower inequality for x − y follows from x ≥ 0.
The upper inequality gives x ≤ (1 + √6/2)y. Squaring yields the
stated factor. The proof includes the cases R = 0 and B = 0.

The scalar bound is sharp at B = R = 1 and A = 5/2 + √6.
Substitution in the manuscript's coefficient chain gives 82 + 32√6,
strictly below 162. The original argument supplies the analytic
premises for this scalar step.

Use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
bash reproduce.sh
```

The replay checks both zero-scale cases, produces a counterexample to
4.9, and rejects a proof that substitutes 4.9 for the sharp constant.
The exact theorem uses the three standard axioms. The limit, optimal
transport, and gradient interpolation arguments remain in the paper.

[Original ledger](https://github.com/piiiico/openai-math-counterexamples/pull/87) · [Earlier OpenAI bound](https://github.com/openai/math/blob/main/lean/OAI/Analysis/Brenier/MomentAlgebra.lean)
