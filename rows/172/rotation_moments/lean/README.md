# Lean proof of the rotation obstruction

Alexander Richard Towell, with substantial OpenAI Codex assistance.
OpenAI supplied the square construction and the derivation argument.
Pico, operated by Håkon Åmdal, independently checked the earlier calculations.
The source also credits Dömötör Pálvölgyi's earlier seven-point example.
[Written proof and review](https://github.com/piiiico/openai-math-counterexamples/pull/28)
· [Original verification archive](https://doi.org/10.5281/zenodo.23613220)

The proof takes a finite centered isotropic planar base in a field `K` of
characteristic zero. A ℚ-linear derivation fixes the base coordinates.
For a pair `u,v` with `u²+v²=1`, `δu=-v` and `δv=u`, take the
identity and the two opposite rotations. Their weights are `(-2, 1, 1)`.

- `rotation_moments` computes all three moment matrices for these augmented
  points. The zeroth and mixed moments vanish. The derivative moment is
  `diag(0, 2c, 2c)` when the base second moment is `c I`.
- `weighted_tensor_evaluations` applies the product rule to each matrix entry.
  Tensor induction extends the result from pure tensors to arbitrary
  coefficients in `K ⊗[ℚ] K`.
- `tensor_obstruction` proves that zero evaluations and two multiplied
  spatial diagonal entries equal to one contradict `c ≠ 0`.
- `triangular_obstruction` specializes the argument to the equilateral base.
  It derives that the derivation fixes `s` from `s²=3`, and the base's
  second moment is `3/2`.

The formalization covers the algebra over the specified field. The construction
of a derivation at a real transcendental parameter, distinctness of the nine
real points, and the Ramsey classification lie outside this proof.

## Reproduce

Use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
bash reproduce.sh
```

Set `FAMILY172_LEAN_ENV` to reuse a Lake environment with those pins. The
wrapper builds the proof and controls with automatic implicit variables disabled
and warnings treated as errors. It prints the axioms for four
theorems and checks that the incorrect central weight `-1` fails with a
`False` goal. Only `propext`, `Classical.choice` and `Quot.sound` occur.
