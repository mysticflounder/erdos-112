# Problem 112: an exponential improvement of the upper bound near the diagonal

Label: `PROOF, AWAITING AUDIT` (Theorem 1, Corollary 2, Proposition 3).

External results used:

- in Theorem 1 and Corollary 2, only the geometric lemma of Balister, Bollobás,
  Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba (Lemma 3.1 of
  arXiv:2410.17197v2), quoted as Lemma A below;
- in the numerical bound (L) of Proposition 3, Sawin's upper bound for
  `c_{n,n}` (Lemma 2 of arXiv:2105.08850v3). The general inequality of
  Proposition 3 is proved here;
- in Section 7, two published theorems. Nothing else depends on that section.

*Revised 2026-12-24 after a referee report.* The first version stated the lower
bound with the constant `0.883796`, which was rounded up and does not follow
from the argument. It is now `0.8837956`. Step (iv) of Theorem 4 now says why
(1)–(3) are available when they are used. Two smaller edits: `log(1+x) ≥ x/2` is
now stated on `[0,2]`, the range used in step (iv), and the proof of Lemma 1
takes any `N ≥ 1` in place of `K(a,b) - 1`. Theorem 1, Corollary 2 and the
general inequality of Proposition 3 are unchanged.

## 1. Statements

A *digraph* has no loops. It may contain both arcs of a pair. `TT_m` is the
transitive tournament on `m` vertices. A set is *independent* if there is no
arc between any two of its vertices. `k(n,m)` is the least `k` such that every
digraph on `k` vertices has an independent set of size `n` or a subgraph
`TT_m`.

It suffices to treat *oriented graphs* (at most one arc on each pair): delete
one arc from each pair that carries two. This does not change the independent
sets, and it creates no `TT_m`. So the maximum order of a digraph with no
independent `n`-set and no `TT_m` is attained by an oriented graph.

For integers `a, b ≥ 0` put

    L(a,b) = 2^b · C(a+b, a).

The classical recursion (Lemma 1 below) gives
`k(a+1, b+1) ≤ L(a,b)`. On the diagonal this is
`k(n,n) ≤ 2^(n-1) C(2n-2, n-1) ≤ 8^(n-1)`.

**Theorem 1.** For every `θ ∈ (0, 1/2]` there is `s_0(θ)` such that for all
integers `a, b ≥ 1` with `s = a+b ≥ s_0(θ)` and `min(a,b) ≥ θ s`,

    k(a+1, b+1) ≤ ⌈ e^(-δ s) · 2^b · C(a+b, a) ⌉,    δ = 2^(-110) θ^16.

**Corollary 2.** There is an absolute constant `c > 0` such that
`k(n,n) ≤ (8 - c)^n` for all sufficiently large `n`.

*Proof.* Take `a = b = n-1` and `θ = 1/2` in Theorem 1, and use
`2^b C(2b,b) ≤ 8^b`. ∎

**Proposition 3 (lower bound).** For integers `n, m ≥ 2` let `c_{m,n}` be the
infimum, over all finite graphs `G` with no `K_n`, of the probability that `m`
independent uniformly random vertices of `G` (repetitions allowed) span no edge
of `G`. Then

    k(n,m) ≥ c_{m,n}^(-1/m) · 2^((m-1)/2).

Together with Sawin's upper bound for `c_{n,n}` this gives, for all
sufficiently large `n`,

    k(n,n) ≥ 2^(0.8837956 n) > 1.845^n.                              (L)

The proof of Proposition 3 is in Section 6. It is a transcription of Sawin's
argument for three colours.

## 2. Notation and the classical bound

Let `D` be an oriented graph on the finite vertex set `V`. For `x ∈ V` put

- `N_1(x)`: the vertices other than `x` that are not adjacent to `x`;
- `N_2(x)`: the out-neighbours of `x`;
- `N_3(x)`: the in-neighbours of `x`.

For each `x` these three sets partition `V \ {x}`. The relation
"`y ∈ N_i(x)`" is symmetric for `i = 1` and not symmetric for `i = 2, 3`. No
symmetry is used below.

An *`i`-chain* is a sequence `x_1, …, x_t` of vertices with `x_v ∈ N_i(x_u)`
whenever `u < v`. Its terms are distinct, because `x ∉ N_i(x)`. A *type-`i`
book* `(T, M)` is an `i`-chain `T` together with a set `M ⊂ V` such that
`M ⊂ N_i(x)` for every `x ∈ T`.

For a set `M ⊂ V` let `α(M)` and `tt(M)` be the largest orders of an
independent set and of a transitive tournament in `D[M]`.

**Lemma 0 (merging).** Let `x_1, …, x_j` be vertices, let
`c_1, …, c_j ∈ {1,2,3}`, and let `M ⊂ V` be a set such that
`x_v ∈ N_{c_u}(x_u)` for all `u < v` and `M ⊂ N_{c_u}(x_u)` for all `u`. Let
`a'` be the number of `u` with `c_u = 1`, and let `b' = j - a'`. Then
`α(V) ≥ a' + α(M)` and `tt(V) ≥ b' + tt(M)`.

*Proof.* The terms with `c_u = 1` are pairwise non-adjacent, and they are not
adjacent to `M`. This gives the first inequality. For the second, let `P` be
the set of terms with `c_u = 2` and `Q` the set of terms with `c_u = 3`. Let
`R ⊂ M` be a transitive tournament of order `tt(M)`. Order `P ∪ R ∪ Q` as
follows: first `P` in increasing order of index, then `R` in its transitive
order, then `Q` in decreasing order of index. We check that every arc goes
forward. Within `P`: if `u < v`, then `x_v` is an out-neighbour of `x_u`.
Within `Q`: if `u < v`, then `x_v` is an in-neighbour of `x_u`, so the arc
goes from `x_v` to `x_u`, and `x_v` comes first. From `P` to `R` and from `R`
to `Q`: clear. From `x_u ∈ P` to `x_v ∈ Q`: if `u < v`, then `x_v` is an
out-neighbour of `x_u`; if `v < u`, then `x_u` is an in-neighbour of `x_v`. In
both cases the arc goes from `x_u` to `x_v`. ∎

**Lemma 1.** `k(a+1, b+1) ≤ L(a,b)` for all integers `a, b ≥ 0`.

The recursion in the proof is due to Larson and Mitchell, according to
Ihringer, Rajendraprasad and Weinert (arXiv:1707.09556v3, Lemma 2.3). We have
not seen the original paper, so we give a proof.

*Proof.* Put `K(a,b) = k(a+1,b+1)`. If `a = 0` or `b = 0`, then
`K(a,b) = 1 ≤ L(a,b)`. Let `a, b ≥ 1`, and let `D` be an oriented graph with
`α ≤ a`, `tt ≤ b` and `N ≥ 1` vertices. Take a vertex `x`. By Lemma 0
with `j = 1`, the set `N_1(x)` has `α ≤ a-1` and `tt ≤ b`, and `N_2(x)`,
`N_3(x)` have `α ≤ a` and `tt ≤ b-1`. So

    N ≤ 1 + (K(a-1,b) - 1) + 2(K(a,b-1) - 1),

and hence `K(a,b) ≤ K(a-1,b) + 2K(a,b-1)`. The function `L` satisfies
`L(a,b) = L(a-1,b) + 2L(a,b-1)` by Pascal's rule. Induct on `a+b`. ∎

**Lemma 2.** Let `0 < ρ < 1`, `p_1 = ρ`, `p_2 = p_3 = (1-ρ)/2`, and let
`A, B ≥ 0` be integers with `A + B ≥ 1`. Then

    L(A,B) ≤ p_1^(-A) p_2^(-B) · exp( -2 (A - ρ(A+B))² / (A+B) ).

If moreover `a, b ≥ 1`, `s = a+b` and `ρ = a/s`, then
`L(a,b) ≥ p_1^(-a) p_2^(-b) / (s+1)`.

*Proof.* We have `L(A,B) p_1^A p_2^B = C(A+B,A) ρ^A (1-ρ)^B`, the probability
that a binomial variable with parameters `A+B` and `ρ` equals `A`. Hoeffding's
inequality for a one-sided tail bounds it by the exponential factor. For the
second claim, `a = ρ s` is a mode of the binomial distribution with parameters
`s` and `ρ`, so its probability is at least `1/(s+1)`. ∎

## 3. The book theorem for three relations

**Lemma A (arXiv:2410.17197v2, Lemma 3.1, with `r = 3`).** Put `β = 3^(-12)`
and `C = 4·3^(3/2)`. Let `U, U'` be independent identically distributed random
variables with values in a finite set `X`, and let
`σ_1, σ_2, σ_3 : X → R^d` be arbitrary functions. There are `λ ≥ -1` and
`i ∈ {1,2,3}` such that, with probability at least `β e^(-C √(λ+1))`,

    ⟨σ_i(U), σ_i(U')⟩ ≥ λ   and   ⟨σ_j(U), σ_j(U')⟩ ≥ -1 for all j ≠ i.

The lemma concerns arbitrary vector-valued functions and does not mention
graphs or colourings.

**Theorem 4.** Let `D` be an oriented graph on `V`. Let
`X, Y_1, Y_2, Y_3 ⊂ V` be non-empty sets, let `p_1, p_2, p_3 ∈ (0,1]`, and let
`q = min(p_1,p_2,p_3)`. Assume

    |N_i(x) ∩ Y_i| ≥ p_i |Y_i|     for every x ∈ X and i ∈ {1,2,3}.

Let `μ ≥ 2^10 · 27`, let `t` be an integer with `t ≥ μ^5/q²`, and let
`m_1, m_2, m_3 > 0` be real. If

    |X| ≥ (μ²/q)^(3μt)   and   |Y_i| ≥ (e^κ / p_i)^t · m_i  (i = 1,2,3),
    where κ = 2^13 · 27 / μ²,

then for some `i` there is a type-`i` book `(T, M)` with `|T| = t` and
`|M| ≥ m_i`.

This is Theorem 2.1 of arXiv:2410.17197 with two changes: the relations need
not be symmetric, and the densities `p_i` may depend on `i`. The proof follows
that paper.

**Lemma 3.** Let `X, Y_1, Y_2, Y_3 ⊂ V` be non-empty, let

    π_i = min{ |N_i(x) ∩ Y_i| / |Y_i| : x ∈ X },

and assume `π_i > 0` for each `i`. Let `α_1, α_2, α_3 > 0`. There are a vertex
`x ∈ X`, an index `ℓ`, a number `λ ≥ -1`, a set `X' ⊂ X`, and sets
`Y_i' ⊂ N_i(x) ∩ Y_i` with `|Y_i'| = π_i |Y_i|`, such that

1. `|X'| ≥ β e^(-C √(λ+1)) |X|`;
2. `|N_i(y) ∩ Y_i'| ≥ (π_i - α_i) |Y_i'|` for all `y ∈ X'` and all `i`;
3. `|N_ℓ(y) ∩ Y_ℓ'| ≥ (π_ℓ + λ α_ℓ) |Y_ℓ'|` for all `y ∈ X'`.

*Proof.* The number `π_i |Y_i|` is a positive integer. For each `x ∈ X` choose
`S_i(x) ⊂ N_i(x) ∩ Y_i` with exactly `π_i |Y_i|` elements. Define
`σ_i(x) ∈ R^V`, supported on `Y_i`, by

    σ_i(x) = ( 1_{S_i(x)} - π_i 1_{Y_i} ) / sqrt( α_i π_i |Y_i| ).

Then

    ⟨σ_i(x), σ_i(y)⟩ = ( |S_i(x) ∩ S_i(y)| - π_i² |Y_i| ) / ( α_i π_i |Y_i| ),

so the inner product is at least `λ` exactly when
`|S_i(x) ∩ S_i(y)| ≥ (π_i + λ α_i) π_i |Y_i|`. Apply Lemma A with `U, U'`
uniform on `X`. For the resulting `λ` and `ℓ`, there is `x ∈ X` such that the
event has conditional probability at least `β e^(-C √(λ+1))` given `U = x`.
Let `X'` be the set of `y ∈ X` for which the event holds with
`(U,U') = (x,y)`, and put `Y_i' = S_i(x)`. Since
`N_i(y) ∩ Y_i' ⊃ S_i(y) ∩ S_i(x)`, the claims follow. ∎

**Proof of Theorem 4.** Set

    η = q/μ²,     λ_0 = ( μ log(1/η) / (8C) )².

*Numerical facts.* Here `64 C² = 27648`, `20.7 < C < 20.8`, and
`log(1/η) ≥ 2 log μ > 20.4`. Hence

- (N1) `η < 1/5` and `λ_0 > 10^6`.
- (N2) `λ_0/η = μ⁴ log²(μ²/q) / (27648 q)`. For `z ≥ 1` we have
  `log² z ≤ 3 √z`. So `log²(μ²/q) ≤ 3 μ/√q ≤ 3μ/q`, and therefore
  `λ_0/η ≤ μ^5/q² ≤ t`. In particular `λ_0 ≤ t`.

*Algorithm.* Start with `T_1 = T_2 = T_3 = ∅` and the given sets
`X, Y_1, Y_2, Y_3`. Write `X(s)`, `Y_i(s)` for the sets after `s` steps, and
`π_i(s) = min{ |N_i(x) ∩ Y_i(s)| / |Y_i(s)| : x ∈ X(s) }`. Repeat the
following step until `X = ∅` or some `|T_i| = t`. Apply Lemma 3 to the current
sets with

    α_i = α_i(s) = ( π_i(s) - p_i + η ) / t,

and let `x, ℓ, λ, X', Y_i'` be the result.

- *Ordinary step*, if `λ ≤ λ_0`. The sets `N_j(x) ∩ X'`, `j = 1,2,3`,
  partition `X' \ {x}`, so for some `j` the set `X'' = N_j(x) ∩ X'` has at
  least `(|X'| - 1)/3` elements. Replace `X` by `X''`, `Y_j` by `Y_j'`, and add
  `x` to `T_j` as its last term.
- *Boost step*, if `λ > λ_0`. Replace `X` by `X'` and `Y_ℓ` by `Y_ℓ'`.

All other sets stay the same. At every stage `X ⊂ N_i(u)` and
`Y_i ⊂ N_i(u)` for every `u ∈ T_i`. So `T_i` is an `i`-chain and
`(T_i, Y_i)` is a type-`i` book.

Let `B_i(s)` be the set of boost steps among the first `s` steps with
`ℓ = i`, and let `λ(j)` be the value of `λ` in step `j`.

*(i) Densities.* As long as the algorithm runs, for each `i`,

    π_i(s) - p_i + η ≥ (η/4) ∏_{j ∈ B_i(s)} (1 + λ(j)/t).            (1)

Indeed, the left side is at least `η` for `s = 0`. If `Y_i` does not change in
a step, then `π_i` does not decrease, because `X` only shrinks. If `Y_i`
changes in an ordinary step, then `π_i` decreases by at most `α_i`, so the
left side is multiplied by at least `1 - 1/t`. There are at most `t` such
steps. If `Y_i` changes in a boost step, then the left side is multiplied by
at least `1 + λ/t`. Finally `(1 - 1/t)^t ≥ 1/4` for `t ≥ 2`.

By (1), `π_i(s) ≥ p_i - 3η/4 > 0` and `α_i(s) > 0`. So Lemma 3 applies in every
step.

*(ii) Number of boost steps.* Since `π_i(s) ≤ 1`, (1) gives

    ∏_{j ∈ B_i(s)} (1 + λ(j)/t) ≤ 4(1+η)/η ≤ 5/η.                    (2)

Each factor is at least `1 + λ_0/t`, and `log(1+x) ≥ x/2` for `0 ≤ x ≤ 2`. So,
with `log(5/η) ≤ 2 log(1/η)`,

    |B_i(s)| ≤ (2t/λ_0) log(5/η) ≤ (4t/λ_0) log(1/η)
             = 2^12 · 27 · t / ( μ² log(1/η) ) ≤ t.                  (3)

*(iii) The sets `Y_i`.* The set `Y_i` changes in at most `t + |B_i(s)|` steps,
and each time its size is multiplied by `π_i ≥ p_i - 3η/4 ≥ p_i (1 - 3/(4μ²))`,
because `η ≤ p_i/μ²`. Now `1 - 3x/4 ≥ e^(-x)` for `0 ≤ x ≤ 1/2`, and
`|B_i(s)| ≤ t`. So

    |Y_i(s)| ≥ p_i^(t + |B_i(s)|) e^(-2t/μ²) |Y_i(0)|.

By (3), `p_i^{|B_i(s)|} ≥ η^{|B_i(s)|} ≥ exp(-2^12 · 27 t/μ²)`. Hence

    |Y_i(s)| ≥ exp( (2^13·27 - 2^12·27 - 2) t/μ² ) m_i ≥ m_i.

*(iv) The set `X`.* Put `ε_0 = (β/3) e^(-C √(λ_0+1))`. An ordinary step gives
`|X(s+1)| ≥ ε_0 |X(s)| - 1`. A boost step gives
`|X(s+1)| ≥ β e^(-C √(λ(s)+1)) |X(s)|`, and `β ≥ ε_0`. Let `B(s)` be the set of
all boost steps among the first `s` steps.

We show by induction that `X(s) ≠ ∅` after every step `s` that is carried out.
This holds for `s = 0`. Let `s ≥ 1` and `X(s-1) ≠ ∅`, so that (1), (2) and (3)
hold for `s-1`. If step `s` is a boost step, then `X(s)` is non-empty by Lemma 3,
item 1. If step `s` is an ordinary step, then `B_i(s) = B_i(s-1)` for each `i`.
Since (2) and (3) depend only on these sets, they hold for `s` as well. We now
use them to show that `X(s) ≠ ∅` in this case.

There are at most `3t` ordinary steps, and `|B(s)| ≤ 3t` by (3). All factors are
at most `1`, so

    |X(s)| ≥ ε_0^(6t) · exp( -C Σ_{j ∈ B(s)} √(λ(j)+1) ) · |X(0)| - 3t.   (4)

First, `log(1/ε_0) = 13 log 3 + C √(λ_0+1) ≤ 2C √λ_0 = μ log(1/η)/4` by (N1).
So `ε_0^(6t) ≥ η^(3μt/2) = (μ²/q)^(-3μt/2)`.

Second, we bound the sum. Let `j ∈ B_i(s)` and `λ = λ(j)`. By (2),
`λ ≤ 5t/η`. If `λ ≤ 2t`, then `log(1+λ/t) ≥ λ/(2t)`, so
`√λ ≤ (2t/√λ) log(1+λ/t) ≤ (2t/√λ_0) log(1+λ/t)`. If `λ > 2t`, then
`log(1+λ/t) ≥ 1`, and `√λ ≤ √(5t/η) ≤ (3t/√λ_0) log(1+λ/t)`, because
`t ≥ λ_0/η`. With (2),

    Σ_{j ∈ B_i(s)} √λ(j) ≤ (3t/√λ_0) log(5/η) ≤ (6t/√λ_0) log(1/η).

Sum over `i` and use `√(λ+1) ≤ (10/9) √λ` for `λ > λ_0`:

    C Σ_{j ∈ B(s)} √(λ(j)+1) ≤ 20 C t log(1/η)/√λ_0 = 160 C² t/μ
                             = 69120 t/μ ≤ 3t.

With `|X(0)| ≥ (μ²/q)^(3μt)`, (4) becomes

    |X(s)| ≥ (μ²/q)^(3μt/2) e^(-3t) - 3t > 0.

This completes the induction.

*(v) Conclusion.* The set `X` never becomes empty. There are at most `6t`
steps in total. So the algorithm stops because `|T_i| = t` for some `i`, and
then `(T_i, Y_i)` is a type-`i` book with `|Y_i| ≥ m_i`. ∎

## 4. A regular subset

Fix integers `a, b ≥ 1`, `s = a+b`, `ρ = a/s`, `p_1 = ρ`,
`p_2 = p_3 = (1-ρ)/2`, so `p_1 + p_2 + p_3 = 1`. Write
`P(A,B) = p_1^(-A) p_2^(-B)`.

**Lemma 4.** Let `0 < ε ≤ 1`, let `D` be an oriented graph on `V` with
`|V| = N ≥ 1`, `α(V) ≤ a` and `tt(V) ≤ b`. There are vertices `x_1, …, x_j`,
indices `c_1, …, c_j ∈ {1,2,3}` and a non-empty set `W ⊂ V` such that, with
`a'` the number of `u` with `c_u = 1` and `b' = j - a'`:

1. `x_v ∈ N_{c_u}(x_u)` for `u < v`, and `W ⊂ N_{c_u}(x_u)` for all `u`;
2. `|W| ≥ (1+ε/2)^j p_1^(a') p_2^(b') N`;
3. `|N_i(w) ∩ W| ≥ (p_i - ε)|W| - 1` for all `w ∈ W` and `i ∈ {1,2,3}`;
4. `(1+ε/2)^j N < P(a,b)`.

*Proof.* Put `W_0 = V`. Suppose `W_j` is defined, non-empty, and satisfies
1 and 2. If it satisfies 3, stop. Otherwise there are `w ∈ W_j` and `i` with
`|N_i(w) ∩ W_j| < (p_i - ε)|W_j| - 1`. Then

    Σ_{i' ≠ i} |N_{i'}(w) ∩ W_j| > (1 - p_i + ε)|W_j|
                                 = Σ_{i' ≠ i} (p_{i'} + ε/2)|W_j|.

So some `i' ≠ i` has
`|N_{i'}(w) ∩ W_j| > (p_{i'} + ε/2)|W_j| ≥ (1+ε/2) p_{i'} |W_j|`. Put
`x_{j+1} = w`, `c_{j+1} = i'` and `W_{j+1} = N_{i'}(w) ∩ W_j`. The new set is
non-empty and satisfies 1 and 2. It is strictly smaller, so the process stops.

For 4, let `W` be the final set. By Lemma 0, `D[W]` has `α ≤ a - a'` and
`tt ≤ b - b'`. Since `W ≠ ∅`, both numbers are at least `1`. So
`|W| < k(a-a'+1, b-b'+1) ≤ L(a-a', b-b') ≤ P(a-a', b-b')` by Lemmas 1 and 2.
Combine this with 2. ∎

## 5. Proof of Theorem 1

Let `θ ∈ (0,1/2]` and `min(a,b) ≥ θ s`. Then `θ ≤ ρ ≤ 1-θ` and
`min p_i ≥ θ/2`. Put

    τ = 2^(-50) θ^6,   ε = θ³τ/64,   μ = 2^11/(θ√τ) = 2^36/θ^4,
    δ = θ^4 τ²/1024 = 2^(-110) θ^16,   t = ⌈τ s⌉,   κ = 2^13·27/μ².

Suppose, for a contradiction, that `N ≥ e^(-δs) L(a,b)` is an integer and that
`D` is an oriented graph on `N` vertices with `α ≤ a` and `tt ≤ b`. In what
follows `s` is large in terms of `θ`. In particular `t ≤ 2τs` and
`log(s+1) ≤ δ s`.

Apply Lemma 4 with this `ε`. By item 4 and Lemma 2,

    (1+ε/2)^j N < P(a,b) ≤ (s+1) L(a,b) ≤ (s+1) e^(δs) N.

Since `log(1+ε/2) ≥ ε/4`, this gives

    j ≤ 4(δ s + log(s+1))/ε ≤ 8δ s/ε = θτ s/2 ≤ θ t/2.               (5)

(Here `8δ/ε = 8·64·θ^4τ²/(1024 θ³τ) = θτ/2`.)

*Hypotheses of Theorem 4.* Apply Theorem 4 with `X = Y_1 = Y_2 = Y_3 = W` and
with the densities `p_i' = p_i - 2ε`. Since `ε ≤ θ/16`, we have
`q = min p_i' ≥ θ/2 - θ/8 ≥ θ/4`.

- *Size of `W`.* By item 2 of Lemma 4, (5) and Lemma 2,
  `|W| ≥ (θ/2)^j N ≥ (θ/2)^(θt/2) e^(-δs) P(a,b)/(s+1)`. Let
  `h(ρ) = -ρ log ρ - (1-ρ) log(1-ρ)`. By concavity
  `h(ρ) ≥ 2 min(ρ,1-ρ) log 2 ≥ 2θ log 2`. So
  `log P(a,b) = s( h(ρ) + (1-ρ) log 2 ) ≥ 2θ s log 2`. Also
  `(θt/2) log(2/θ) ≤ θτ s log(2/θ) ≤ τ s`, since `θ log(2/θ) ≤ 2/e < 1`. Hence

      log |W| ≥ 2θ s log 2 - τ s - 2δ s ≥ θ s.                        (6)

- *Densities.* For large `s`, (6) gives `ε|W| ≥ 1`. Then item 3 of Lemma 4
  gives `|N_i(w) ∩ W| ≥ (p_i - 2ε)|W| = p_i'|W|` for all `w ∈ W` and all `i`.
- *The parameter `μ`.* `μ = 2^36/θ^4 ≥ 2^10·27`.
- *The parameter `t`.* `t ≥ τ s ≥ μ^5/q²` for large `s`.
- *Size of `X = W`.* We need `3μt log(μ²/q) ≤ log|W|`. We have
  `t ≤ 2τs`, `μτ = 2^11 √τ/θ = 2^(-14) θ²`, and
  `μ²/q ≤ 4μ²/θ = 2^74/θ^9`. So

      3μt log(μ²/q) ≤ 6·2^(-14) θ² ( 74 log 2 + 9 log(1/θ) ) s
                    ≤ 6·2^(-14) θ ( 26 + 4 ) s < θ s ≤ log|W|,

  where we used `θ ≤ 1/2` and `θ log(1/θ) ≤ 1/e`.

So, with `m_i = (p_i' e^(-κ))^t |W| > 0`, Theorem 4 gives a type-`i` book
`(T, M)` in `D[W]` with `|T| = t` and `|M| ≥ m_i`. Since `m_i > 0`, `M ≠ ∅`.

*End of the proof.* Apply Lemma 0 to the sequence `x_1, …, x_j` followed by
the terms of `T`, with index `i` for each term of `T`, and to the set `M`. Let
`A = a - a' - t`, `B = b - b'` if `i = 1`, and `A = a - a'`,
`B = b - b' - t` if `i ∈ {2,3}`. Then `D[M]` has `α ≤ A` and `tt ≤ B`. As
`M ≠ ∅`, we have `A, B ≥ 1`. By Lemmas 1 and 2,

    |M| < L(A,B) ≤ P(A,B) exp( -2(A - ρ(A+B))²/(A+B) ).

Recall `a = ρ s`.

- If `i = 1`: `A - ρ(A+B) = -(1-ρ)(a'+t) + ρ b' ≤ -θt + j ≤ -θt/2`.
- If `i ∈ {2,3}`: `A - ρ(A+B) = -(1-ρ)a' + ρ(b'+t) ≥ θt - j ≥ θt/2`.

Here we used (5). Since `A + B ≤ s`, in both cases

    |M| < P(A,B) e^(-θ²t²/(2s)) = p_i^t p_1^(a') p_2^(b') P(a,b) e^(-θ²t²/(2s)).

On the other hand, by item 2 of Lemma 4,

    |M| ≥ (p_i' e^(-κ))^t |W| ≥ (p_i' e^(-κ))^t p_1^(a') p_2^(b') N.

Therefore

    N < P(a,b) · exp( t κ + t log(p_i/p_i') - θ²t²/(2s) ).

Now `p_i/p_i' = 1/(1 - 2ε/p_i)` and `2ε/p_i ≤ 4ε/θ ≤ 1/2`, so
`log(p_i/p_i') ≤ 8ε/θ = θ²τ/8`. Also
`κ = 2^13·27·θ²τ/2^22 = 27 θ²τ/512 ≤ θ²τ/8`. And `t ≥ τ s`, so
`θ²t²/(2s) ≥ θ²τ t/2`. Hence the exponent is at most
`-θ²τ t/4 ≤ -θ²τ² s/4`. With `P(a,b) ≤ (s+1) L(a,b)` and
`L(a,b) ≤ e^(δs) N` we get

    1 < (s+1) e^(δ s - θ²τ² s/4) ≤ e^(2δ s - θ²τ² s/4).

But `2δ = θ^4τ²/512 < θ²τ²/4`. This is a contradiction.

So every oriented graph on `N` vertices, for every integer
`N ≥ e^(-δs) L(a,b)`, has an independent set of size `a+1` or a `TT_{b+1}`.
By the remark in Section 1 the same holds for digraphs. ∎

**Remark.** The constant `δ` is not optimised. The purpose is the existence of
an exponential saving for every fixed ratio `a/b`. The proof gives no saving
when `a/b → 0`: for `a = 1` the statement concerns tournaments, where Lemma 1
gives `k(2,m) ≤ m·2^(m-1)`, the elementary bound is `2^(m-1)`, and no bound of
the form `(2-c)^m` is known to us.

## 6. Proof of Proposition 3

Let `G` be a finite graph with no `K_n`, and let `c` be the probability that
`m` independent uniformly random vertices of `G` span no edge. Note that
`c > 0`, because all `m` vertices may coincide. Let `N ≥ 1` be an integer with
`N^m c 2^(-m(m-1)/2) < 1`. We construct an oriented graph `D` on
`{1, …, N}` with no independent `n`-set and no `TT_m`.

Let `f : {1,…,N} → V(G)` be uniformly random. If `f(i)f(j)` is an edge of `G`,
then `i` and `j` are not adjacent in `D`. Otherwise (this includes the case
`f(i) = f(j)`) put one of the two arcs between `i` and `j`, each with
probability `1/2`. All choices are independent.

An independent `n`-set of `D` is mapped by `f` to `n` pairwise adjacent
vertices of `G`. These are distinct, because `G` has no loops, and so they
form a `K_n`. This is impossible.

Let `S` be a set of `m` vertices. If `D[S]` is a transitive tournament, then
`f(S)` spans no edge of `G`, which has probability `c`. Given this, all
`m(m-1)/2` orientations are independent and uniform, and `m!` of the
`2^(m(m-1)/2)` tournaments on `S` are transitive. So the expected number of
transitive `m`-sets is at most

    C(N,m) · c · m! · 2^(-m(m-1)/2) ≤ N^m c 2^(-m(m-1)/2) < 1.

Hence some `D` has none, and `k(n,m) > N`. Since `N` was any positive integer
below `c^(-1/m) 2^((m-1)/2)`, we get `k(n,m) ≥ c^(-1/m) 2^((m-1)/2)`. Take the
supremum over `G`. ∎

*The numerical value.* Sawin (arXiv:2105.08850v3, Lemma 2; logarithms to base
2) proves, for every `p ∈ (0,1)`,

    c_{m,n} ≤ 2^( n(4m log(1-p) - n log p) log p / (8 log(1-p)) + m log m + O(n) ).

The implied constant depends on `p`. Put `u = -log p` and `v = -log(1-p)`. For
`m = n` the lemma gives

    c_{n,n}^(-1/n) ≥ 2^((g + o(1)) n),    g = u/2 - u²/(8v).

The expression `g` increases with `v`, and it increases with `u` as long as
`u < 2v`. Take `p = 0.454997`. Then

    1.136071 < u < 1.136072   and   0.8756639 < v < 0.8756640,

so `u < 2v`, and the two lower bounds give `g > 0.38379567 > 0.3837956`. By the
inequality just proved,

    k(n,n) ≥ 2^((n-1)/2) · c_{n,n}^(-1/n) ≥ 2^((1/2 + g + o(1)) n).

As `1/2 + g` exceeds `0.8837956` by a fixed positive amount, the right side is at
least `2^(0.8837956 n)` for all large `n`. Finally
`log 1.845 < 0.88363 < 0.8837956`. This proves (L). ∎

*Remarks.* (a) To nine decimals `g = 0.383795690`. Sawin's Corollary 3 prints this
number as `.383796`, which is rounded up. As a lower bound it must be rounded
down.

(b) Campos and Pohoata (arXiv:2601.15183v1, a preprint, Theorem 2) state that for
each `p ∈ (0.42, 0.5)` the exponent of `c_{n,n}` can be improved by some
`γ(p) > 0`. By Proposition 3 this would carry over to `k(n,n)`. They give no
value of `γ`, so we take no numerical bound from it, and (L) does not use it.

## 7. Fixed `m`

For completeness we record a consequence of two published theorems. For every
fixed `m ≥ 3` there are positive constants `c_m, C_m` with

    c_m n^(m-1)/(log n)^(2m-4) ≤ k(n,m) ≤ C_m n^(m-1)/(log n)^(m-2)   (n ≥ 2).

The upper bound is Theorem 5.6 of Ihringer, Rajendraprasad and Weinert
(arXiv:1707.09556v3). The lower bound follows from `R(m,n) ≤ k(n,m)` (orient a
graph with no `K_m` and no independent `n`-set arbitrarily) and Bradač's
theorem `R(m,n) ≥ c_m n^(m-1)/(log n)^(2m-4)` (arXiv:2605.28793v3,
Theorem 1.1).
