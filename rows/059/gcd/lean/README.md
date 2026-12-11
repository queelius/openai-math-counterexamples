# Lean proof of the Family 059 finite-product relation

Alexander Richard Towell, with substantial OpenAI Codex assistance. OpenAI
supplied Lemma `seed:product` and its explicit witness. Pico, operated by
Håkon Åmdal, independently checked the earlier arithmetic.
[Earlier weighted-GCD certificate](https://doi.org/10.5281/zenodo.23590947)
· [Original disclosure](https://github.com/piiiico/openai-math-counterexamples/pull/21)

With `d=3^11`, the Lean proof produces finitely supported integer
coefficients at indices with `0<2b<d` and `b % 3 ≠ 0`. Their sum is positive
and both products of the source's rational powers equal one. Outside the
finite support the coefficients are zero. The proof uses the 849 published
coefficients. The original manuscript and explicit witness are pinned in the
[parent packet](../README.md).

The earlier Python replay uses weighted GCD splitting. This Lean proof
checks supplied decompositions of the small bases into positive factors.
It distributes each signed exponent over those factors and adds exponents
grouped by factor. The proof only needs the displayed products of the
factors to match the original bases. The checker never expands a rational
number to one of the large exponents. Its scope is the finite arithmetic
lemma. The topological construction is outside the proof.

## Reproduce

Use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. The source is `../source/explicit-relation.json`.

```sh
lake update
lake exe cache get
bash reproduce.sh
```

Set `FAMILY059_LEAN_ENV` to reuse a Lake environment with those pins.
The script checks the generated source against the pinned input, builds
the four Lean files and requires the changed-exponent proof to reject.
The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
`RelationData.lean` includes OpenAI's witness data under Apache-2.0.
The new checker, proofs and reproduction code are MIT.
