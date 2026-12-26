/-
Copyright (c) 2026 mysticflounder. Released under the MIT license; see the file LICENSE.
-/
import Mathlib

/-!
# Erdős problem 112, diagonal upper bound: comparator challenge module

This file imports **Mathlib only**. It restates every definition that the results need and states
the results with `sorry` in place of the proofs. A reader who wants to know what is claimed needs
only this file. `Solution.lean` restates the same definitions and theorems and proves them from the
project. The leanprover/comparator run checks that the two files state the same thing.

`theorem_1` and `erdos_112` take the hypothesis `GeometricLemma`, a published theorem that is not in
mathlib and is not proved here. `#print axioms` does not show hypotheses; the theorem statements do.
-/

open Finset Filter

namespace Headline

/-! ## Definitions -/

/-- `G` has an independent set of size `n`: `n` vertices with no arc between any two of them. -/
def HasIndependentSet {V : Type*} (G : Digraph V) (n : ℕ) : Prop :=
  ∃ S : Finset V, S.card = n ∧ (S : Set V).Pairwise fun u v => ¬ G.Adj u v

/-- `G` contains the transitive tournament `TT_m` as a (not necessarily induced) subgraph:
there are `m` distinct vertices `f 0, …, f (m-1)` with an arc from `f i` to `f j` for `i < j`. -/
def HasTransitiveTournament {V : Type*} (G : Digraph V) (m : ℕ) : Prop :=
  ∃ f : Fin m ↪ V, ∀ i j, i < j → G.Adj (f i) (f j)

/-- Every loopless digraph on `N` vertices has an independent set of size `n` or a `TT_m`.
Mathlib's `Digraph` allows loops, so looplessness is a hypothesis. Both arcs of a pair may be
present. -/
def Arrows (N n m : ℕ) : Prop :=
  ∀ G : Digraph (Fin N), (∀ v, ¬ G.Adj v v) →
    HasIndependentSet G n ∨ HasTransitiveTournament G m

/-- The directed Ramsey number `k(n,m)` of Erdős problem 112. The set is non-empty for all
`n, m` (theorem `arrows_k` below), so the infimum is a minimum and not the default value `0`. -/
noncomputable def k (n m : ℕ) : ℕ := sInf {N | Arrows N n m}

/-- **External hypothesis.** Lemma 3.1 of P. Balister, B. Bollobás, M. Campos, S. Griffiths,
E. Hurley, R. Morris, J. Sahasrabudhe and M. Tiba, *Upper bounds for multicolour Ramsey numbers*,
arXiv:2410.17197v2 (there `β = 3^(-4r)` and `C = 4 r^(3/2)`):

Let `U, U'` be i.i.d. random variables taking values in a finite set `X`, and let
`σ_1, …, σ_r : X → ℝ^d` be arbitrary functions. There are `λ ≥ -1` and `i ∈ [r]` such that
`P(⟨σ_i(U), σ_i(U')⟩ ≥ λ and ⟨σ_j(U), σ_j(U')⟩ ≥ -1 for all j ≠ i) ≥ β e^(-C √(λ+1))`.

The common distribution of `U` and `U'` is given by its weight function `w`, and the probability is
written as a sum over `X × X`. Only the case `r = 3` is used. -/
def GeometricLemma : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ (d : ℕ) (X : Type) [Fintype X] (w : X → ℝ),
    (∀ x, 0 ≤ w x) → ∑ x, w x = 1 →
    ∀ σ : Fin r → X → EuclideanSpace ℝ (Fin d),
      ∃ lam : ℝ, -1 ≤ lam ∧ ∃ i : Fin r,
        ((3 : ℝ) ^ (4 * r))⁻¹ * Real.exp (-(4 * (r : ℝ) ^ (3 / 2 : ℝ)) * √(lam + 1)) ≤
          open Classical in
          ∑ z : X × X with
              (lam ≤ inner ℝ (σ i z.1) (σ i z.2) ∧
                ∀ j, j ≠ i → -1 ≤ inner ℝ (σ j z.1) (σ j z.2)),
            w z.1 * w z.2

/-! ## Results -/

/-- `k(n,m)` is well defined: every loopless digraph on `k n m` vertices has an independent set of
size `n` or a `TT_m`. So the infimum in the definition of `k` is over a non-empty set, and the
upper bounds below are not a consequence of the convention `sInf ∅ = 0`. No external hypothesis. -/
theorem arrows_k (n m : ℕ) : Arrows (k n m) n m :=
  sorry

/-- **Theorem 1** (conditional on `GeometricLemma`). For `θ ∈ (0, 1/2]` and all `a, b ≥ 1` with
`a + b` large in terms of `θ` and `min(a,b) ≥ θ (a+b)`,
`k(a+1, b+1) ≤ ⌈exp(-δ (a+b)) · 2^b · C(a+b, a)⌉` with `δ = 2^(-110) θ^16`. -/
theorem theorem_1 (hgeo : GeometricLemma) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ∃ s₀ : ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → s₀ ≤ a + b → θ * (a + b) ≤ min (a : ℝ) b →
      k (a + 1) (b + 1) ≤
        ⌈Real.exp (-(θ ^ 16 / 2 ^ 110) * (a + b)) * (2 ^ b * ((a + b).choose a : ℝ))⌉₊ :=
  sorry

/-- **Diagonal upper bound** (conditional on `GeometricLemma`). There is an absolute constant
`c > 0` such that `k(n,n) ≤ (8 - c)^n` for all sufficiently large `n`. -/
theorem erdos_112 (hgeo : GeometricLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (k n n : ℝ) ≤ (8 - c) ^ n :=
  sorry

end Headline
