# Family 046 Frattini blocks and exact margin

Alexander Richard Towell, with substantial Anthropic Claude assistance on
the original calculations and OpenAI Codex assistance on review and the
Lean proof.

Lean checks the monomial column formulas for the involution, translations
and weight-one differential in all twelve odd shift classes. It checks the
two allowed coordinate choices in each class and both compositions of 48
proposed basis inverses. The inverse generator uses elimination. Lean
checks the resulting certificates directly. The typed coefficient proof
gives a direct-sum decomposition in the split coordinates and proves
equality of the differential's kernel and image.

The arithmetic proof gives the two weight polynomials, the exact
Golod–Shafarevich margin at 49/200, the sharp cutoff 579 for the stated
geometric-series majorant, and the five threshold roots in their
denominator-10^12 cells. It proves the increasing-side inequalities,
including which of the two conditions controls the paper's bound.
The geometric monodromy can require a larger cutoff. The Magnus
valuations, the group infinitude criterion and the geometry belong to the
source paper.

Use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. Run the original packet's
Python checker first if you want to replay its independent exact routes.
From this directory run:

```sh
lake update
lake exe cache get
bash reproduce.sh
```

The Lean replay regenerates the inverse certificates from the original
packet's `check.py`. It verifies the exact theorem, accepts cutoff 579,
and rejects cutoff 578 and the zero inverse. Set `FAMILY046_LEAN_ENV` to
reuse a Lake environment with the pinned toolchain.

The supplement is MIT licensed. [Original audit](https://github.com/piiiico/openai-math-counterexamples/pull/60)
