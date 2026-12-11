# Exact strip-series bounds

Alexander Richard Towell, with Anthropic Claude assistance on the original
ledger and OpenAI Codex assistance on the Lean proof.

Lean proves convergence and the strict bracket `8480189 < s < 8480190`
for the strip series with terms `20(1+n)^2 100^n / (2n)!`. The proof
takes the first twenty terms exactly, then bounds the tail by a geometric
series of ratio 1/4. The polynomial from the derivative-constant chain,
`2(s+1) + 2(3s+3) + 6(s+1)^2`, is below `432000000000000`. The
written argument in the ledger supplies the derivative estimates that
lead to this polynomial.

Use Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Run `lake update`,
`lake exe cache get` and `bash reproduce.sh`. The controls check the
first tail ratio and reject an upper claim of 8480189.

[Original ledger and strip derivative derivation](https://github.com/piiiico/openai-math-counterexamples/pull/79)
