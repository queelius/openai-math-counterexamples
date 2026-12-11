# Family 053 residue sign in Lean

Alexander Richard Towell, with substantial Anthropic Claude assistance on
the original ledger and OpenAI Codex assistance on the Lean proof.

The theorem checks the exact binomial sums for the two finite residues and
the infinity term in Section 6 of the September 24 Pixton manuscript.
It proves the lower bound on the zero-pole residue and checks cancellation
at every positive chi. The infinity term vanishes exactly at chi at least
four. At chi one, two and three its values are minus 324, minus 48 and
minus 1. The normalized scalar is strictly negative for every positive chi
in the residue expression.

The proof covers the displayed coefficient formulas after the source's
change of variable. The original written ledger supplies that change and
the connection to the geometric scalar. The Chow and localization results
lie outside the Lean proof.
[Original contribution](https://github.com/piiiico/openai-math-counterexamples/pull/69)

Use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
bash reproduce.sh
```

The replay checks the exact theorem and the small boundary cases. It rejects
the false claim that the infinity residue vanishes at chi three. Set
`FAMILY053_LEAN_ENV` to reuse a Lake environment with these pins.

OpenAI supplied the manuscript, the scalar reduction and the nonvanishing
argument. The original audit is pinned to the manuscript sources listed
one directory up. The Lean supplement is MIT licensed.
