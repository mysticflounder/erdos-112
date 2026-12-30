# Erdős Problem #112: an exponential improvement of the diagonal upper bound for directed Ramsey numbers

Paper: [`paper/erdos-112.pdf`](paper/erdos-112.pdf) (source [`paper/erdos-112.tex`](paper/erdos-112.tex)).
Version 1.0.0, December 29, 2026. Problem page: <https://www.erdosproblems.com/112>.

## The problem

Let $k=k(n,m)$ be minimal such that any directed graph on $k$ vertices must contain either an independent set of size $n$ or a transitive tournament of size $m$. Determine $k(n,m)$.

Digraphs have no loops and may contain both arcs of a pair. The transitive tournament is a subgraph, not necessarily induced. The problem is open. This repository does not determine $k(n,m)$; it improves an upper bound.

## What prior and concurrent work states

**Upper bounds for $k(n,m)$.**

- P. Erdős and R. Rado (J. London Math. Soc. 42, 1967, 624–633) asked for $k(n,m)$ and proved $k(n,m) \le (2^{m-1}(n-1)^m+n-2)/(2n-3)$.
- The recursion $k(a+1,b+1) \le 2k(a+1,b)+k(a,b+1) \pm 1$ is J. Larson and W. Mitchell (Ann. Comb. 1, 1997, 245–252), Lemma 4.3, with $+1$ and no printed proof, and F. Ihringer, D. Rajendraprasad and T. Weinert ([arXiv:1707.09556v3](https://arxiv.org/abs/1707.09556v3), Discrete Math. 344, 2021, 112268), Lemma 2.3, with $-1$. It gives $k(a+1,b+1) \le 2^b\binom{a+b}{a}$, hence $k(n,n) \le 8^{n-1}$. This is the bound that Theorem 1 below improves.
- Larson–Mitchell (Lemma 4.13) and Ihringer–Rajendraprasad–Weinert (Proposition 6.1) improve it on the diagonal by constant factors.
- For $m=3$ the order of magnitude is known: $k(n,3) = \Theta(n^2/\log n)$ (Ihringer–Rajendraprasad–Weinert, Theorem 1.2; the lower bound comes from J. H. Kim's theorem on $R(3,n)$). Explicit bounds: $k(n,3) \le n^2$ (Larson–Mitchell) and $k(n,3) \le n^2-n+3$ (Ihringer–Rajendraprasad–Weinert).
- Z. Hunter (on the problem page): $R(n,m) \le k(n,m) \le R(n,m,m)$.

**Undirected three-colour bounds.** Through $k(n,n) \le R(n,n,n)$, a three-colour bound with base below 8 would give a bound of the same kind as Corollary 2. We know of none.

- P. Balister et al. ([arXiv:2410.17197v2](https://arxiv.org/abs/2410.17197v2), J. Amer. Math. Soc. 39, 2026, 765–780), Theorem 5.1: $R_r(k) \le e^{-\delta k}r^{rk}$ with $\delta = 2^{-160}r^{-12}$. For $r=3$ the base is essentially 27.
- J. Kim and H. Liu ([arXiv:2612.22375v1](https://arxiv.org/abs/2612.22375v1), December 2026) state $R_3(k) \le 24.24^k$.
- S. Jo ([arXiv:2609.04596](https://arxiv.org/abs/2609.04596)) and G. Yang and Y. Mao ([arXiv:2608.01962](https://arxiv.org/abs/2608.01962)) do not specify their constants.
- Unrefereed preprints claim smaller bases. The smallest we found is $18.734\ldots$ (M. Fakhry, hexagon:2612.11438v1, December 29, 2026).

**Work from late 2026 on $k(n,3)$, constant factors and small values.** Y. Shmalo states $k(n,3) \le n^2-n+2$ for $n \ge 6$ ([doi:10.5281/zenodo.24729867](https://doi.org/10.5281/zenodo.24729867), December 1). T. S. Orden states $k(n,3) \le n^2-n+1$ for $n \ge 6$, given two finite statements obtained by computer search ([doi:10.5281/zenodo.25437083](https://doi.org/10.5281/zenodo.25437083), version of December 20). ToskElCalcetin gives [constant-factor improvements](https://erdosproblemaday.com/submission/wvwv4c) (December 26). T. Montero Canete states [$\limsup k(n,3)\ln n/n^2 \le 3.03291$](https://github.com/mocca95/erdos-112-bounds) (December 27). D. Kirtchakov determined $k(3,4)=21$ ([doi:10.5281/zenodo.21890619](https://doi.org/10.5281/zenodo.21890619), August 11). We have not refereed these works and do not depend on them.

**Fixed $m \ge 3$.** $k(n,m)$ is known up to powers of $\log n$, by Theorem 5.6 of Ihringer–Rajendraprasad–Weinert (above) and Theorem 1.1 of D. Bradač ([arXiv:2605.28793v3](https://arxiv.org/abs/2605.28793v3)). For $m=3$ the order is $n^2/\log n$ (above).

**Lower bounds.** Erdős and Moser (1964) proved $k(2,m) \ge 2^{(m-1)/2}$. A first-moment argument on a random oriented graph gives $k(n,n) \ge (1+o(1))\,3^{(n-1)/2}$.

## Results of this repository

**Theorem 1.** For every $\theta \in (0, 1/2]$ there is $s_0(\theta)$ such that for all integers $a, b \ge 1$ with $s = a+b \ge s_0(\theta)$ and $\min(a,b) \ge \theta s$,

$$k(a+1,b+1) \le \left\lceil e^{-\delta s}\, 2^b \binom{a+b}{a} \right\rceil, \qquad \delta = 2^{-110}\theta^{16}.$$

**Corollary 2.** There is an absolute constant $c > 0$ such that $k(n,n) \le (8-c)^n$ for all sufficiently large $n$.

**Proposition 3.** Let $c_{m,n}$ be the infimum, over finite graphs with no $K_n$, of the probability that $m$ independent uniform vertices span no edge. Then $k(n,m) \ge c_{m,n}^{-1/m}\,2^{(m-1)/2}$. With Sawin's estimate of $c_{n,n}$ this gives $k(n,n) \ge 2^{0.8837956\,n} > 1.845^n$ for all sufficiently large $n$.

| Statement | Status | In Lean |
|---|---|---|
| Theorem 1 | PROVEN, conditional on Lemma 3.1 of arXiv:2410.17197v2 | yes, with that lemma as a hypothesis |
| Corollary 2 | PROVEN, conditional on Lemma 3.1 of arXiv:2410.17197v2 | yes, with that lemma as a hypothesis |
| Proposition 3, general inequality | PROVEN | no |
| Proposition 3, numerical bound | PROVEN, conditional on Lemma 2 of arXiv:2105.08850v3 | no |

PROVEN means that the proof was confirmed by an AI referee. It is not human peer review.

In the paper these are Theorem 1.1, Corollary 1.2 and Proposition 1.3. The constant $c$ is very small (of order $2^{-122}$) and $s_0(\theta)$ is not computed. The saving vanishes as $a/b \to 0$, so nothing new follows for tournaments ($n = 2$).

**What is ours and what is not.**

- The exponential saving (Theorem 1, Corollary 2). The method adapts the multicolour book algorithm and uses the geometric lemma of Balister et al.; the relations "not adjacent", "out-neighbour" and "in-neighbour" take the place of three colours.
- Proposition 3 is the argument of W. Sawin (J. Combin. Theory Ser. A 188, 2022, 105579; [arXiv:2105.08850v3](https://arxiv.org/abs/2105.08850v3)) with a random orientation in place of two random colours. The idea is his. The case $n=2$ is the Erdős–Moser bound. M. Campos and C. Pohoata ([arXiv:2601.15183](https://arxiv.org/abs/2601.15183)) and, independently, Y. Attwa, A. López Vidal and P. Morris ([arXiv:2602.02155](https://arxiv.org/abs/2602.02155)) improved Sawin's multicolour estimate by unspecified amounts.
- The recursion, its consequence $8^{n-1}$, and the fixed-$m$ bounds are earlier work.

**Limits of the search.** The search (December 2026, last run on December 29) covered arXiv, GitHub, the problem page and its forum, several preprint servers and trackers, and citations of the Erdős–Rado, Larson–Mitchell and Ihringer–Rajendraprasad–Weinert papers. It found no earlier bound of the form $(8-c)^n$ for $k(n,n)$. It was not exhaustive: MathSciNet was not consulted, and the papers of Harary–Hell (1974) and Bermond (1974) were not read.

## Lean formalization

Lean 4 (v4.37.0) with mathlib v4.37.0, in [`Erdos112/Main.lean`](Erdos112/Main.lean):

- `Erdos112.erdos_112`: Corollary 2.
- `Erdos112.theorem_1`: Theorem 1.
- `Erdos112.arrows_k`: $k(n,m)$ is well defined (no hypothesis).

```lean
theorem erdos_112 (hgeo : GeometricLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (k n n : ℝ) ≤ (8 - c) ^ n
```

**Theorem 1 and Corollary 2 are conditional on the hypothesis `GeometricLemma`.** It states Lemma 3.1 of arXiv:2410.17197v2, with $\beta = 3^{-4r}$ and $C = 4r^{3/2}$; only $r = 3$ is used. The lemma is not in mathlib and is not proved here. G. Dahia has a [Lean formalization of it](https://github.com/gdahia/MulticolourRamsey) (commit `4b27456a`). We have not built it or connected it to this development.

There is no `sorry` in the project. The axioms are `propext`, `Classical.choice` and `Quot.sound`. `#print axioms` does not show hypotheses; the theorem statements do. Proposition 3 and the fixed-$m$ bounds are not formalized.

[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean) imports only mathlib and contains every definition and statement. To check what is claimed, read that file; it contains one `sorry` per theorem by design, and `Solution.lean` supplies the proofs.

## Build and verify

Requires [elan](https://github.com/leanprover/elan). From the root of the repository:

```bash
lake exe cache get                 # download the mathlib build
lake build Erdos112 Headline       # project and comparator files
comparator/check-conformance.sh    # build and axiom audit
```

`lake build Headline` reports `declaration uses 'sorry'` for `Challenge.lean` only.

The full check runs [leanprover/comparator](https://github.com/leanprover/comparator): it verifies that `Challenge.lean` and `Solution.lean` state the same theorems and re-checks the proofs with the nanoda kernel and the Lean kernel. The commands are in [`comparator/README.md`](comparator/README.md), and the [workflow](.github/workflows/comparator.yml) runs them on GitHub.

The paper builds with `latexmk -pdf erdos-112.tex` in `paper/`.

## How the work was produced and checked

- AI agents (Anthropic Claude models) wrote the proofs, the Lean formalization, the referee reports and the paper. The first informal proof dates from December 24, 2026.
- The Lean kernel and nanoda check Theorem 1 and Corollary 2, conditional on `GeometricLemma`.
- Two AI referee agents checked the informal proof line by line. The first found that the constant in the numerical bound of Proposition 3 had been rounded up; the second confirmed the corrected text. The referees did not see the paper, which was written from that text. See [`referee/`](referee/).
- A third AI agent checked the proofs as printed in the paper and the statements quoted from earlier work (not Harary–Hell, Bermond, Hoeffding or Kim at source). It found no gap in the proofs; no report file is kept.
- There has been no human review.

## Files

| Path | Content |
|---|---|
| `paper/` | The paper. |
| `Erdos112/`, `Erdos112.lean` | The Lean proof. |
| `comparator/` | Statements for independent checking, axiom audit, metadata. |
| `referee/` | Referee reports, the refereed text and the referees' check programs. |
| `small-cases/` | Programs for small values of $k(n,m)$. The theorems do not use them. |

## How to cite

DOI (all versions): [10.5281/zenodo.25779770](https://doi.org/10.5281/zenodo.25779770).

Adam McKenna, *An exponential improvement for directed Ramsey numbers near the diagonal*, version 1.0.0, December 29, 2026. <https://github.com/mysticflounder/erdos-112>, doi:10.5281/zenodo.25779770.

```bibtex
@misc{McKenna2026Erdos112,
  author       = {McKenna, Adam},
  title        = {An exponential improvement for directed Ramsey numbers near the diagonal},
  year         = {2026},
  note         = {Version 1.0.0},
  doi          = {10.5281/zenodo.25779770},
  howpublished = {\url{https://github.com/mysticflounder/erdos-112}}
}
```

[`CITATION.cff`](CITATION.cff) has the same data.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for the paper, text and data; MIT for code, including all Lean code.
