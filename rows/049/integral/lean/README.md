# Family 049 over commutative rings

For the polynomial in OpenAI’s September 24 companion, the explicit point
`(h,u,v,w) = (2,1,-1,1)` has value `−1` and all four formal partial
derivatives vanish. The zero-fibre algebra is polynomial in three variables
over any commutative coefficient ring. Over a nonzero ring, no polynomial
algebra automorphism can take a variable to the companion polynomial.
In every ambient dimension `n ≥ 4`, adjoining unused variables gives the same
obstruction and a polynomial zero-fibre algebra in `n − 1` variables.

`Integral.lean` adapts OpenAI’s original proof and states the polynomial and
point directly in `family049_companion_over_commutative_rings`. The proof
covers the zero ring for the isomorphism and nonreduced rings for the
non-coordinate claim. It concerns the September 24 companion polynomial.
[Original integral contribution](https://github.com/piiiico/openai-math-counterexamples/pull/8)
· [Prove2Me’s existing complex theorem](https://prove2.me/theorems/2d385ca8-5074-4681-8bf0-87f7c3c71495)

## Reproduce

Use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
bash reproduce.sh
```

Set `FAMILY049_LEAN_ENV` to reuse an environment with these pins. The
script compiles the theorem and its characteristic-two, zero-ring,
zero-divisor and stabilization examples. It checks that the altered
critical value is rejected. The main proof uses `propext`,
`Classical.choice`, and `Quot.sound`.

Alexander Richard Towell, with substantial OpenAI Codex assistance.
See [NOTICE](NOTICE) and [source pins](source-pins.json) for predecessor
credit. The Lean adaptation is Apache-2.0.
