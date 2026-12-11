# Bin-packing score patterns and cover-size threshold

Alexander Richard Towell, with Anthropic Claude assistance on the original
ledger and OpenAI Codex assistance on the Lean proof.

`Encoding.lean` proves that the zero primary scores on five items select
the four table patterns in `instance.tex`. The input consists of 13
nonnegative subclass counts with sum five. The digit bounds make the
radix argument valid at any integer base at least 21. The manuscript
uses base 100. The kernel checks the linear classification of all
admissible counts, covering the 6,188 multisets in the original ledger.

For the last cover-size inequality at rho = 1/8, write x = d/K and
u = k/n. With x > 6, the worst case for 0 ≤ u ≤ 1 is u = 1. Clearing the
positive denominators gives x² − 438x + 2304 ≥ 0, whose upper root is
219 + √45657. Thus 433 works as an integer multiple of K for this
inequality and 432 fails. Separately, the manuscript’s printed condition
max(72K, 120K/rho) equals 960K at rho = 1/8. The scalar improvement
concerns the indicated cover-size step.

Use Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Run `lake update`,
`lake exe cache get` and `bash reproduce.sh`. The controls check a valid
pattern and a flag mismatch, and verify the integer cases 432 and 433.

[Exact ledger](https://github.com/piiiico/openai-math-counterexamples/pull/73)
· [Census correction](https://github.com/piiiico/openai-math-counterexamples/pull/84)
