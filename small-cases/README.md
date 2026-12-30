# Small values (side computations)

The theorems of this repository do not use these programs. We do not claim any of these values as
new.

| File | Content |
|---|---|
| `circulant_search.c` | Search for circulant oriented graphs without an independent `n`-set and without `TT_m`. Usage: `cc -O2 -o circ circulant_search.c && ./circ N n m`. |
| `witness_check.py` | Exact check of eight circulant examples. Each gives a lower bound on `k(n,m)`. Run with `uv run small-cases/witness_check.py`. |
| `k34_check.py` | SAT case split for the upper bound `k(3,4) <= 21`. Run with `uv run small-cases/k34_check.py`; `validate` as argument tests the encoding on a known 20-vertex example. |

`k(3,4) = 21` is EMPIRICALLY VERIFIED here: the solver calls return UNSAT, and no proof
certificates are kept. The value was first made public by D. Kirtchakov
([doi:10.5281/zenodo.21890619](https://doi.org/10.5281/zenodo.21890619), 11 August 2026). X. Zeng
and M. Faridun gave separate proofs in September 2026.

The examples include `k(6,3) >= 29` and `k(7,3) >= 37`. Better bounds had already been stated
by others: `30 <= k(6,3)` by T. S. Orden
([doi:10.5281/zenodo.24580073](https://doi.org/10.5281/zenodo.24580073), 27 November 2026), and
`39 <= k(7,3)` (comment in [OEIS A403296](https://oeis.org/A403296), dated 15 December 2026).
