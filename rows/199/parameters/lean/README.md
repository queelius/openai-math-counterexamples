# Lean proof of the seed resolution parameter strata

Alexander Richard Towell, with substantial OpenAI Codex assistance.
OpenAI supplied the ten-dimensional seed algebra, the coordinate differential
formulas and the generic resolution. Pico, operated by Håkon Åmdal, replayed
the earlier arithmetic audit.
[Original contribution](https://github.com/piiiico/openai-math-counterexamples/pull/25)
· [Earlier archive](https://doi.org/10.5281/zenodo.23605758)

The proof uses the displayed coordinate maps over a field of characteristic
two. Their formulas are the right and left multiplication tables in section
4 of the source manuscript. The first maps act on the ordered bases
`(e,x,y,z,t,j)` and `(f,u,v,n)`. The dual bases are `(e,x,y,z,u,v)` and
`(f,t,j,n)`. The [source pins](../sources.json) include OpenAI's formal
coordinate formulas `mul_u_formula` and `mul_ell_formula`.

- `Seed.lean` proves that the right coordinate complex is exact in every
  degree when no positive power of the parameter is one. This includes
  the zero parameter. At a finite order `d>1` the first failure is
  degree `d-1`. The parameter one fails at the augmentation. The residual
  coordinates in higher degrees represent the two possible basis classes.
- `Dual.lean` proves composition and describes the higher residual
  coordinates for nonzero parameters. At a root of unity they concern
  Hom-complex cohomology.
- `DualZero.lean` constructs a linear equivalence between the quotient of
  cycles by boundaries and the product of two copies of the field in every
  degree from two when the parameter is zero.
- `Classification.lean` states the main result with the coordinate maps
  written directly in its type.

The kernel checks the coordinate complexes. The written packet explains their
identification with the source's modules and the interpretation as Ext when
the seed is a resolution. The larger counterexample lies outside this proof.

## Reproduce

Use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
bash reproduce.sh
```

Set `FAMILY199_LEAN_ENV` to reuse a Lake environment with those pins. The
audit prints the axioms, checks the zero and finite-order cases, and rejects
the assertion of exactness at the augmentation for parameter one.
