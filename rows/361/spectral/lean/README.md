# Family 361 partial-group certificate in Lean

Alexander Richard Towell, with substantial OpenAI Codex assistance.

The Lean theorem checks the exact partial-group selection from the original
certificate. For degrees 49964 through 50212, it checks the count, mean
eigenvalue test and the next-vector boundary in each partial group. A general
argument covers the full selections in degrees 2 through 49963. The theorem
states the binomial multiplicities, eigenvalue numerators, and strict
surplus directly. A separate weighted mean lemma transfers the eigenvalue
inequality to the radial-exponent inequality.

The certificate uses the September 25 paper's parameters. OpenAI's
separate Lean selection uses complete groups. The geometric identification,
transmission, curvature and growth arguments are outside this packet.
[Original partial-group contribution](https://github.com/piiiico/openai-math-counterexamples/pull/3)
· [OpenAI's complete-group theorem](https://prove2.me/theorems/9c379b28-29cd-58fc-b249-d43ebd7967ea)

Use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
bash reproduce.sh
python3 -m unittest test_render_rows -v
```

The replay regenerates `Data.lean` from the original `../certificate.json`.
It checks the projection to literal finite sums, the count for the low
degrees, the total surplus, and the rejecting extra-vector control.
Set `FAMILY361_LEAN_ENV` to reuse a Lake environment with these pins.

The prefix identities in `Prefix.lean` adapt OpenAI's Apache-2.0
`Counting.lean` at commit
`3344da59991ed94f9ba711217b29c1d760badfa6`.
OpenAI supplied the parameters and spectral formulas. The manuscript
credits Shûkichi Tanno for the Hopf-charge decomposition. Pico,
operated by Håkon Åmdal, independently replayed the original partial
certificate, which supplies the inputs used here. The Lean adaptation
is Apache-2.0.
