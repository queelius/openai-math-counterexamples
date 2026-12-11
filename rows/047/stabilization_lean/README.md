# Family 047 cylinder isomorphism over a commutative ring

Alexander Richard Towell, with OpenAI Codex assistance. The accepted
certificate and written argument come from Alex's work with Anthropic
Claude. OpenAI supplied the defining polynomial and original construction.
Pico, operated by Håkon Åmdal, independently replayed the upstream check.
[Counterexamples PR #18](https://github.com/piiiico/openai-math-counterexamples/pull/18)

Let `R` be a commutative ring, `x = s² + u³ + p²F`,
`H = x²F − (1 + 2sx)J − p²J² − pu` and
`A = R[p,s,u,F,J]/(H)`. Lean constructs an `R`-algebra
isomorphism from `A[w]` to a polynomial ring in five variables over
`R`. The original construction is Proposition 2.2 in section 2 of
OpenAI's manuscript, pinned in the [published certificate archive](https://doi.org/10.5281/zenodo.25085453).
The proof covers the cylinder isomorphism. The separate complex
non-polynomiality result is in the [completed Prove2Me mission](https://prove2.me/missions/An_explicit_failure_of_complex_affine-space_cancellation).

Use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
bash reproduce.sh
```

Set `FAMILY047_LEAN_ENV` to reuse a Lake environment with those pins.
`Target.lean` fixes the source polynomial. `Identities.lean` checks
the coordinate identities. `Stabilization.lean` assembles the algebra
maps and checks both inverses on generators. `Indexed.lean` identifies
the named variables with `Fin 5` in the order `p,s,u,F,J`.

The controls specialize the theorem to `ℤ/4ℤ` and the zero ring, check
an explicit elaborated target type, and evaluate the two signs of the
cylinder shift. At that test point the intended sign gives zero and the
opposite sign gives −4, so the latter proof file must fail. The wrapper
prints the axiom audit and the expected rejection.

## The polynomial inverse

Set `d = t((u+p²t)²+(u+p²t)u+u²)`. Moving `u` to `u+p²t`
changes its cube by `p²d`. The other coordinate shifts keep `x`
fixed and send `H` to `H−p³t`. Applying the shift with `−t`
gives the inverse. The next linear substitution in `F,J` has
determinant one.

After that substitution write the relation as `L = ph`, with
`Q(L) = Q(0)+LQ₁(L)` and `G(L)=F(L)³`. The source coordinate is
`e = −w−pG(L)−Q₁(L)h`. Set `b = u−pQ(0)+p²e`. In the quotient,
substituting the definition of `e` and using `L=ph` gives
`b=h`. The inverse therefore uses `L=pb` and
`w=−E−pG(pb)−Q₁(pb)b` with `b = u−pQ(0)+p²E`. The forward
round trip verifies `h=b` and `e=E` for these formulas by ring
identities. Both computations work over rings with zero divisors.
