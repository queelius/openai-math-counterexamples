# Exact parameter cutoffs for the explicit Family 132 tournament labeling

Alexander Richard Towell, with Anthropic Claude assistance on the original ledger and OpenAI Codex assistance on the Lean proof.

In the numeric parameter model from Counterexamples PR #58, let h(M) be Nat.log2(2M²) + 1, r(M) the least natural number whose square reaches M for M > 0, and t(M) = h(M) + 2. The bound t(M)² ≤ 4M holds exactly for M ≥ 57. For M ≥ 81, the label height satisfies h(M) ≤ r(M) exactly when M ≥ 290. Widening r to max(r, h) fits all labels and satisfies the square budget for M ≥ 57.

The proof covers the finite base range by kernel evaluation. On each larger dyadic interval it bounds the label height by 2 log₂ M + 3 and compares the quadratic bound to an exponential by induction. The integer square-root lemmas identify the ceiling and bound the widened label range. The finite tests and the proof concern the numeric interface to the manuscript’s recurrence.

Run `lake update`, `lake exe cache get` and `bash reproduce.sh` under the pinned toolchain.

[Original disclosure](https://github.com/piiiico/openai-math-counterexamples/pull/58) · [Pinned source](https://github.com/piiiico/openai-math-counterexamples/tree/c309790a9e94b3c1bace12b6f7f7faf4bb66536c/rows/132/substitution) · [Maintainer replay](https://github.com/piiiico/openai-math-counterexamples/pull/58#pullrequestreview-6107786582)
