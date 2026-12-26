# Erdős Problem #112: k(n,n) ≤ (8 − c)^n, an exponential improvement of the diagonal upper bound for directed Ramsey numbers

Problem page: https://www.erdosproblems.com/112

## The problem (as stated on the problem page)

Let $k=k(n,m)$ be minimal such that any directed graph on $k$ vertices must contain either an independent set of size $n$ or a transitive tournament of size $m$. Determine $k(n,m)$.

The problem is open. This repository does not determine $k(n,m)$; it improves an upper bound.

## Result

A directed graph has no loops and may contain both arcs of a pair. The transitive tournament is a subgraph, not necessarily induced.

**Theorem 1.** For every $\theta \in (0, 1/2]$ there is $s_0(\theta)$ such that for all integers $a, b \ge 1$ with $s = a+b \ge s_0(\theta)$ and $\min(a,b) \ge \theta s$,

$$k(a+1,b+1) \le \left\lceil e^{-\delta s}\, 2^b \binom{a+b}{a} \right\rceil, \qquad \delta = 2^{-110}\theta^{16}.$$

**Corollary 2.** There is an absolute constant $c > 0$ such that $k(n,n) \le (8-c)^n$ for all sufficiently large $n$.

Both use one published result without proving it: Lemma 3.1 (the "geometric lemma") of Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba, *Upper bounds for multicolour Ramsey numbers*, [arXiv:2410.17197v2](https://arxiv.org/abs/2410.17197v2).

[`proof.md`](proof.md) also contains a lower bound (Proposition 3): $k(n,n) \ge 2^{0.8837956\,n} > 1.845^n$ for all sufficiently large $n$. It transcribes Sawin's three-colour argument and uses his numerical estimate.

Status:

- Theorem 1 and Corollary 2: PROVEN, conditional on Lemma 3.1 of arXiv:2410.17197v2. The Lean proof has the same condition.
- Proposition 3: PROVEN. Its numerical bound is conditional on Lemma 2 of arXiv:2105.08850v3 (Sawin). It is not formalized.

PROVEN means that an AI referee confirmed the proof; it is not human peer review.

The constant $c$ is very small and $s_0(\theta)$ is not computed. The saving vanishes as $a/b \to 0$, so nothing new follows for tournaments ($n = 2$). The known bases on the diagonal are now about $1.845$ below and slightly less than $8$ above.

## What is new and earlier work

**Ours.** The exponential saving: the factor $e^{-\delta s}$ in Theorem 1 and the bound $(8-c)^n$ in Corollary 2. The method is an adaptation of the multicolour book algorithm of Balister et al. The relations "not adjacent", "out-neighbour" and "in-neighbour" take the place of three colours. The adaptation handles relations that are not symmetric and densities that differ between the relations, and it merges the out-chain and the in-chain into one transitive tournament, so that the comparison function is $2^b\binom{a+b}{a}$.

**Earlier upper bounds for k(n,m).**

- P. Erdős and R. Rado, *Partition relations and transitivity domains of binary relations*, J. London Math. Soc. 42 (1967), 624–633: $k(n,m) \le (2^{m-1}(n-1)^m+n-2)/(2n-3)$, as quoted on the problem page.
- J. Larson and W. Mitchell, *On a problem of Erdős and Rado*, Ann. Comb. 1 (1997), 245–252: a better dependence on $m$, and $k(n,3) \le n^2$, as quoted on the problem page.
- F. Ihringer, D. Rajendraprasad and T. Weinert, *New bounds on the Ramsey number r(I_m, L_n)*, [arXiv:1707.09556](https://arxiv.org/abs/1707.09556) (2017), Discrete Math. 344 (2021) 112268. Their Lemma 2.3, $k(n,m) \le 2k(n,m-1)+k(n-1,m)-1$, gives $k(a+1,b+1) \le 2^b\binom{a+b}{a}$, hence $k(n,n) \le 8^{n-1}$. This is the bound that Theorem 1 improves. Their Proposition 6.1 improves it on the diagonal, by a factor of about 3 at the values we computed (n = 6, 20, 60).
- Z. Hunter (on the problem page): $R(n,m) \le k(n,m) \le R(n,m,m)$, hence $k(n,m) \le 3^{n+2m}$, which is $27^n$ on the diagonal.

**Undirected multicolour bounds.** Through $k(n,n) \le R(n,n,n)$, a bound for three colours with base below 8 would give Corollary 2. We found none that is known to do so.

- Balister et al. (2024) prove $R_r(k) \le e^{-\delta k} r^{rk}$ with $\delta = \delta(r) > 0$. They do not state the value for $r=3$. Their lemmas assume $\delta \le 1/4$; if that is the $\delta$ of the theorem, the base is at least $27e^{-1/4} \approx 21$.
- [arXiv:2612.22375](https://arxiv.org/abs/2612.22375) (December 2026) states $R_3(k) \le 24.24^k$.
- [arXiv:2609.04596](https://arxiv.org/abs/2609.04596) (September 2026) states $R_r(k) \le r^{rk}\exp(-ck/(r\log_2(2r)))$ with an unspecified absolute $c$. This gives a base below 8 for $r=3$ only if $c > 9.43$, so its text does not settle the comparison.

**Lower bound (Proposition 3).** The argument is that of W. Sawin, *An improved lower bound for multicolor Ramsey numbers and the half-multiplicity Ramsey number problem*, [arXiv:2105.08850](https://arxiv.org/abs/2105.08850) (2021), with a random orientation in place of two random colours. We found no earlier statement of it for $k(n,m)$, but the idea is his. M. Campos and C. Pohoata, [arXiv:2601.15183](https://arxiv.org/abs/2601.15183) (2026), improve the estimate behind it by an amount they do not specify.

**Fixed m (Section 7 of `proof.md`).** This only combines two results of others: Theorem 5.6 of Ihringer, Rajendraprasad and Weinert, and Theorem 1.1 of D. Bradač, *Off-diagonal Ramsey numbers*, [arXiv:2605.28793](https://arxiv.org/abs/2605.28793) (2026).

**Limits of the search.** The search was made on 24–26 December 2026 and covered arXiv, GitHub, and the problem page with its forum thread. It found no earlier bound of the form $(8-c)^n$ for $k(n,n)$. The papers of Larson–Mitchell and Erdős–Rado were not read at source; we know them through the problem page, later papers and summaries. Some web pages and deposits about this problem were found or cited but not opened: the aiXiv page for the problem, a page on cyborgmathematics.com, the item LO-2026-0429 of luminaryoddities, and some Zenodo deposits. If you know of earlier work, please open an issue.

## Lean formalization

Theorem 1 and Corollary 2 are formalized in Lean 4 (v4.37.0) with mathlib v4.37.0, in [`Erdos112/Main.lean`](Erdos112/Main.lean):

- `Erdos112.erdos_112`: Corollary 2, the main theorem.
- `Erdos112.theorem_1`: Theorem 1.

```lean
theorem erdos_112 (hgeo : GeometricLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (k n n : ℝ) ≤ (8 - c) ^ n
```

**Both theorems are conditional on the hypothesis `GeometricLemma`.** It states Lemma 3.1 of arXiv:2410.17197v2, with $\beta = 3^{-4r}$ and $C = 4r^{3/2}$. That lemma is not in mathlib and is not proved here. Only the case $r = 3$ is used.

The proofs contain no `sorry`. Their axioms are `propext`, `Classical.choice` and `Quot.sound`. The output of `#print axioms` does not show the hypothesis `GeometricLemma`; the theorem statements do. Proposition 3 and Section 7 of `proof.md` are not formalized.

To build:

```bash
lake exe cache get    # download the mathlib build
lake build
```

**What to read.** [`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean) imports only mathlib and contains every definition and statement. A reader who trusts the check below needs no other Lean file. It also states `arrows_k`, which says that $k(n,m)$ is well defined and has no external hypothesis.

To check:

```bash
comparator/check-conformance.sh    # build and axiom audit
```

The full check is a run of [leanprover/comparator](https://github.com/leanprover/comparator). It verifies that `Challenge.lean` and `Solution.lean` state the same theorems, and it re-checks the proofs with the nanoda kernel and the Lean kernel. [`comparator/README.md`](comparator/README.md) gives the commands. A local run on macOS on 2026-12-26 ended with `Your solution is okay!`.

## Files

- [`proof.md`](proof.md): the informal proof.
- [`referee/`](referee/): the reports of the AI referees.
- `ref1_checks.py`, `ref2_checks.py`: the referees' numerical and small-case checks of the lemmas and constants.
- `circulant_search.c`, `witness_check.py`, `k34_check.py`: a search for circulant examples, a check of the examples found, and a SAT check of $k(3,4) = 21$ (EMPIRICALLY VERIFIED; no proof certificates were kept), a value announced by M. Faridun on the problem's forum on 2026-09-22. The proof does not use these programs. We do not claim the small values as new; others have matched or improved several of them (for example $30 \le k(6,3) \le 31$ and $k(7,3) \ge 39$).

The reports call this folder `work/0112/`.

## How the proof was produced and checked

- AI agents (Anthropic Claude models) wrote the proof on 2026-12-24, in an automated sweep of the Erdős problems in December 2026. AI agents also wrote the Lean formalization.
- Two AI referee agents checked the proof line by line:
  - [`referee/0112-proof1.json`](referee/0112-proof1.json), on the first version, has the verdict **gap**: the constant in the numerical lower bound of Proposition 3 had been rounded up. It found no gap in Theorem 1 or Corollary 2. The constant was corrected.
  - [`referee/0112-proof2.json`](referee/0112-proof2.json), on the corrected version, has the verdict **confirmed**.
- There has been no human peer review.

`proof.md` is the version that the second referee read. Two remarks in it are out of date or wrong, and neither affects the proof:

- Its label "PROOF, AWAITING AUDIT" was written before the second report.
- It says that Ihringer, Rajendraprasad and Weinert attribute the recursion of Lemma 1 to Larson and Mitchell. The second referee found that their attribution belongs to Lemma 2.4 and not to the recursion (Lemma 2.3).

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code, including all Lean code.
