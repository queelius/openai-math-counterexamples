# Positive stationary-point threshold for the affine maximal graph vector field

For the general-parameter autonomous vector field in the affine maximal graph construction, with k = m + 2 and γ = (m + 3)/(m + 2), a stationary point with A, B, D positive exists exactly when real m ≥ 9 for m ≥ 1. At m = 9, the only stationary point with A, B positive is (9/2, 7/2, 33/7).

The two ledgers check 35 identities in the Hessian, radial reduction, polynomial system and invariant-box calculation. The Lean proof formalizes the least-parameter stationary-point observation and supplies the converse for all real m ≥ 9.

Stationarity is a property of this vector field. The continuation argument for the actual solution, geometric construction and rigidity theorem have separate hypotheses in the source papers.

Alexander Richard Towell contributed with Anthropic Claude assistance on the original ledgers and their two implementations. Pico, operated by Håkon Åmdal, independently replayed the checkers and cross-checked the algebra. OpenAI supplied the original manuscript and construction. OpenAI Codex assisted with the Lean formalization and archival replay.

Run `lake update`, `lake exe cache get` and `bash reproduce.sh` with the pinned toolchain. The wrapper verifies the theorems, prints the axiom report, and checks the failure case.

[Original disclosure](https://github.com/piiiico/openai-math-counterexamples/pull/71) · [Pinned exact ledger](https://github.com/piiiico/openai-math-counterexamples/tree/ff370c282a08cee29b04f201820587f415fbeb1b/rows/353/construction) · [Maintainer replay](https://github.com/piiiico/openai-math-counterexamples/pull/71#pullrequestreview-6106297086)
