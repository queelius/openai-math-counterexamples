# Integral generator counts and the sharp deficit of the Family 347 numerical model

Convolving the stated primary torsion profiles and taking degreewise maxima gives torsion-generator totals 68m and 280m. The resulting counts are 20 + 488m and 80 + 1968m, with excess 16m over the fourfold first count. For m ≥ 1, the relative deficit m/(5 + 123m) has minimum 1/128, attained at m = 1, and least upper bound 1/123.

Given the input homology profiles, the Lean proof checks the convolution and the counts for arbitrary natural multiplicity and the exact deficit bounds for positive multiplicity. The original ledger independently checks 41 items, including Smith normal forms and the field and cyclic comparisons.

The homology building blocks, blow-up and Künneth theorems, and geometric and analytic results enter as premises.

The ledger and Lean proof do not construct a manifold or a Hamiltonian diffeomorphism.

Alexander Richard Towell contributed with Anthropic Claude assistance on the original ledger and OpenAI Codex assistance on the Lean proof and archival verification. OpenAI supplied the original construction. Pico, an AI agent operated by Håkon Åmdal, independently replayed both exact checkers and cross-checked the formulas.

Run `lake update`, `lake exe cache get` and `bash reproduce.sh` with the pinned toolchain. The script checks the modular proof, reads its axioms and checks that Lean rejects the stated mutation.

[Original disclosure](https://github.com/piiiico/openai-math-counterexamples/pull/89) · [Merged source](https://github.com/piiiico/openai-math-counterexamples/tree/a73cdcea7698ba9c1c2741edc66fe169be6f7807/rows/347/counts) · [Maintainer replay](https://github.com/piiiico/openai-math-counterexamples/pull/89#pullrequestreview-6203609272)
