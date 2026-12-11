# Sharp exponent and moving-cylinder thresholds for the Family 351 Ricci-flow model

For the branch parameter p = 2, the exponent d(q) = (q + 1 − √((q + 1)(q − 7)))/2 has nonnegative radicand exactly when q ≥ 7. In this domain, d(q) > 2 and d(q) < 5/2 exactly when q ≥ 12. Uniform radius bounds on the specified closed moving cylinder hold exactly when q ≥ 16. For C ≥ 0, the margin (q − 28)/2 − C√q is positive exactly when √q > C + √(C² + 28), which requires q ≥ 29.

Two exact implementations check 45 displayed identities for doubly warped curvature, the radius-coordinate flow and the barrier algebra. The Lean follow-up proves the sharp thresholds for the scalar expressions.

The geometric formulas and analytic barrier hypotheses enter as inputs.

The parameter C remains unspecified in the source, so the dimension margin is an inequality in C. The Ricci-flow existence argument remains in the paper.

Alexander Richard Towell contributed with Anthropic Claude assistance on the original ledgers and their two implementations. Pico, operated by Håkon Åmdal, independently replayed the checkers and cross-checked the algebra. OpenAI supplied the original manuscript and construction. OpenAI Codex assisted with the Lean formalization and archival replay.

Run `lake update`, `lake exe cache get` and `bash reproduce.sh` with the pinned toolchain. The wrapper verifies the theorems, prints the axiom report, and checks the failure case.

[Original disclosure](https://github.com/piiiico/openai-math-counterexamples/pull/65) · [Pinned exact ledger](https://github.com/piiiico/openai-math-counterexamples/tree/e1686e6870ef54c82ed589845e7597593e7a5dcb/rows/351/identities) · [Maintainer replay](https://github.com/piiiico/openai-math-counterexamples/pull/65#pullrequestreview-6105661351)
