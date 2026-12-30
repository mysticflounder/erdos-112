# AI referee reports

Two AI referee agents (Anthropic Claude models) checked the informal proof line by line. There has
been no human review.

| File | Content |
|---|---|
| `0112-proof1.json` | Report on the first version of the text. Verdict `gap`: the constant in the numerical lower bound had been rounded up (`0.883796` instead of `0.8837956`). No gap found in Theorem 1 or Corollary 2. |
| `0112-proof2.json` | Report on the corrected text. Verdict `confirmed`. |
| `refereed-text.md` | The text that the second referee read, unchanged. |
| `ref1_checks.py`, `ref2_checks.py` | The referees' numerical and small-case checks of lemmas and constants. Run with `uv run referee/ref1_checks.py` and `uv run referee/ref2_checks.py`. |

The reports refer to the files by the names they had during the review: `proof.md` is
`refereed-text.md`, and `work/0112/` is this folder. The last line printed by `ref1_checks.py`
ends in `False`. That is the check that found the rounding error: the exponent is below the
rounded-up value `0.383796`.

`refereed-text.md` is kept as it was read. The paper [`paper/erdos-112.tex`](../paper/erdos-112.tex)
supersedes it. Three things in the old text are out of date or wrong; none affects a proof:

- Its label "PROOF, AWAITING AUDIT" was written before the second report.
- It says that Ihringer, Rajendraprasad and Weinert attribute the recursion of its Lemma 1 to
  Larson and Mitchell at their Lemma 2.3. That sentence belongs to their Lemma 2.4. The recursion
  is nevertheless due to Larson and Mitchell (their Lemma 4.3, with `+1` in place of `-1`).
- Its proof of Corollary 2 omits the ceiling in Theorem 1. The paper and the Lean proof include it.

The referees did not see the paper.
