# Family 209 explicit orbit and the order-40 point

Alexander Richard Towell, with Anthropic Claude assistance on the original
witness computations and substantial OpenAI Codex assistance on the Lean proof.

For the specified characteristic-five coordinates, Lean verifies the
equation of the Fermat-quartic lift and the four normalized affine images.
It checks the source branch-point formulas for the Weierstrass coordinates.
The point has order 40 in Mathlib's affine point group. The four integer
weights sum to four times that point. Given the group annihilator 391,680,
the point and four times the point lie outside the image of multiplication
by five.

The [original audit](https://github.com/piiiico/openai-math-counterexamples/pull/67)
supplies the exact field constructions, the curve counts, the change of
model on the full curves and the local computations modulo five to the
sixth power. Its written proof relates the affine point group to the paper.
The broader algebraic K-theory and the exact Hensel lifts lie outside this
formal statement.

Use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
bash reproduce.sh
```

The replay checks the theorem, the 40, 20 and 8 multiple controls, and
rejection of the incorrect order-20 assertion. Set `FAMILY209_LEAN_ENV`
to reuse a Lake environment with these pins. The supplement is MIT licensed.
