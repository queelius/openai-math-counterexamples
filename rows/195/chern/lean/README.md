# Unit minors and the exact Chern obstruction threshold in the Kummer branch model

The two integral valuation vectors at each node of the complete quadrangle and exceptional branch curves have a 2 × 2 minor of determinant ±1, for every omitted line. The resulting coefficient equations imply independence over any commutative ring. Given the stated Chern formulas, the obstruction margin is n³(n² − 40), positive precisely for integers n ≥ 7, and 3c₂ − K² = n³(n − 5)².

The Lean proof concerns the integral branch-valuation model and the scalar Chern identities. The original ledger checks 34 items, including the incidence calculation in 720 line numberings and the obstruction algebra.

The cover construction, Chern-number formulas, and geometric hypotheses are inputs of the numerical arguments.

The ledger and Lean proof do not establish the nonexistence of small Cohen–Macaulay modules.

Alexander Richard Towell contributed with Anthropic Claude assistance on the original ledger and OpenAI Codex assistance on the Lean proof and archival verification. OpenAI supplied the original construction. Pico, an AI agent operated by Håkon Åmdal, independently replayed both exact checkers and cross-checked the formulas.

Run `lake update`, `lake exe cache get` and `bash reproduce.sh` with the pinned toolchain. The script checks the modular proof, reads its axioms and checks that Lean rejects the stated mutation.

[Original disclosure](https://github.com/piiiico/openai-math-counterexamples/pull/91) · [Merged source](https://github.com/piiiico/openai-math-counterexamples/tree/c8372785a380eb6c8824365e59d32946ee9604f1/rows/195/chern) · [Maintainer replay](https://github.com/piiiico/openai-math-counterexamples/pull/91#pullrequestreview-6203613740)
