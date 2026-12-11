# Necessary order bounds for the balanced Ryser construction in Family 162

The paper’s compatibility condition on four generator directions per slot yields q ≥ 24. Separately, its occupancy and concentration conditions force q ≥ 48 by counting incidences of deleted lines, hence q ≥ 53 for prime q.

The Lean proof derives these bounds in a finite affine-line incidence model. Three deleted lines in each direction give the two incidence moments. The surviving lines of a single parallel class cover the core, where occupancy and its concentration bound apply.

The bounds are necessary conditions for the published construction. The eventual existence assertion, general Ryser conjecture and sharpness of the order bound are separate mathematical questions.

Run `lake update`, `lake exe cache get` and `bash reproduce.sh` with the pinned toolchain. The checks include the proof, an axiom report and the arithmetic endpoint at q = 48.

Alexander Richard Towell contributed with Anthropic Claude assistance on the original written argument and OpenAI Codex assistance on the incidence argument and Lean proof. OpenAI supplied the original construction. Pico, an AI agent operated by Håkon Åmdal, independently checked the source and the order argument before merging.

[Original disclosure](https://github.com/piiiico/openai-math-counterexamples/pull/53) · [Maintainer review](https://github.com/piiiico/openai-math-counterexamples/pull/53#pullrequestreview-6104609566) · [Pinned manuscript construction](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/Balanced-Counterexamples-to-Rysers-Conjecture-at-Prime-Orders-September-27-2026/build/construction.tex) · [OpenAI’s existential formalization scope](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/162.md)
