import Mathlib

/-!
# Erdős problem 112: an exponential improvement of the diagonal upper bound

`k(n,m)` is the least `k` such that every digraph on `k` vertices (no loops, both arcs of a pair
allowed) has an independent set of size `n` or a transitive tournament on `m` vertices as a
subgraph.

* `Erdos112.theorem_1`: for `θ ∈ (0, 1/2]` and all `a, b ≥ 1` with `s = a + b` sufficiently large in
  terms of `θ` and `min(a,b) ≥ θ s`,
  `k(a+1, b+1) ≤ ⌈exp(-δ s) · 2^b · C(a+b, a)⌉` with `δ = 2^(-110) θ^16`.
* `Erdos112.erdos_112` (the main theorem): there is an absolute constant `c > 0` with
  `k(n,n) ≤ (8 - c)^n` for all sufficiently large `n`.

**Both results are conditional** on one published theorem that is not in mathlib. It is the
explicit hypothesis `Erdos112.GeometricLemma`: Lemma 3.1 of Balister, Bollobás, Campos, Griffiths,
Hurley, Morris, Sahasrabudhe and Tiba, *Upper bounds for multicolour Ramsey numbers*,
arXiv:2410.17197v2.

The labels "Lemma 0", ..., "Theorem 4" and the section numbers in this file are those of the
refereed working text `referee/refereed-text.md`. The paper `paper/erdos-112.tex` has a table
matching its statements to the declarations here.
STATUS: every declaration below is proved; the only assumption is `GeometricLemma`.
-/

open Finset Filter

namespace Erdos112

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
`n, m` (`arrows_k` below), so the infimum is a minimum and not the default value `0`. -/
noncomputable def k (n m : ℕ) : ℕ := sInf {N | Arrows N n m}

/-- `L(a,b) = 2^b · C(a+b, a)`. -/
def L (a b : ℕ) : ℕ := 2 ^ b * (a + b).choose a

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

/-! ## The classical bound, and `k` is well defined -/

/-- An independent `n`-set inside `M`. -/
def IndepIn {V : Type*} (G : Digraph V) (M : Finset V) (n : ℕ) : Prop :=
  ∃ S ⊆ M, S.card = n ∧ (S : Set V).Pairwise fun u v => ¬ G.Adj u v

/-- A copy of `TT_m` inside `M`. -/
def TTIn {V : Type*} (G : Digraph V) (M : Finset V) (m : ℕ) : Prop :=
  ∃ f : Fin m ↪ V, (∀ i, f i ∈ M) ∧ ∀ i j, i < j → G.Adj (f i) (f j)

/-- Section 2, Lemma 1 (the classical recursion), inside a vertex set `M`. -/
theorem lemma_1 {V : Type*} (G : Digraph V) (hG : ∀ v, ¬ G.Adj v v) (a b : ℕ) (M : Finset V)
    (hM : L a b ≤ M.card) : IndepIn G M (a + 1) ∨ TTIn G M (b + 1) := by
  classical
  induction hs : a + b generalizing a b M with
  | zero =>
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by simp [L]) hM)
    exact Or.inl ⟨{x}, by simpa using hx, by simp, by simp⟩
  | succ s ih =>
    have hpos : 0 < M.card :=
      lt_of_lt_of_le (Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))) hM
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    rcases a with _ | a
    · exact Or.inl ⟨{x}, by simpa using hx, by simp, by simp⟩
    rcases b with _ | b
    · exact Or.inr ⟨⟨fun _ => x, fun i j _ => Subsingleton.elim (α := Fin 1) i j⟩, fun _ => hx,
        fun i j hij => absurd hij (by have := Subsingleton.elim (α := Fin 1) i j; simp [this])⟩
    have hrec : L (a + 1) (b + 1) = L a (b + 1) + 2 * L (a + 1) b := by
      simp only [L]
      rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by ring, Nat.choose_succ_succ,
        show a + (b + 1) = a + b + 1 by ring, show a + 1 + b = a + b + 1 by ring]
      ring
    let M₁ := M.filter fun y => y ≠ x ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x
    let M₂ := M.filter fun y => G.Adj x y
    let M₃ := M.filter fun y => G.Adj y x
    have hcov : M ⊆ insert x (M₁ ∪ (M₂ ∪ M₃)) := by
      intro y hy
      simp only [M₁, M₂, M₃, mem_insert, mem_union, mem_filter, hy, true_and]
      tauto
    have hcard : M.card ≤ M₁.card + (M₂.card + M₃.card) + 1 :=
      (card_le_card hcov).trans <| (card_insert_le _ _).trans <| by
        have h1 := card_union_le M₁ (M₂ ∪ M₃)
        have h2 := card_union_le M₂ M₃
        omega
    have h3 : L a (b + 1) ≤ M₁.card ∨ L (a + 1) b ≤ M₂.card ∨ L (a + 1) b ≤ M₃.card := by
      omega
    rcases h3 with h | h | h
    · rcases ih a (b + 1) M₁ h (by omega) with ⟨S, hS, hc, hp⟩ | ⟨f, hf, h'⟩
      · have hxS : x ∉ S := fun hh => (mem_filter.mp (hS hh)).2.1 rfl
        refine Or.inl ⟨insert x S, insert_subset hx (hS.trans (filter_subset _ _)),
          by rw [card_insert_of_notMem hxS, hc], ?_⟩
        rw [coe_insert, Set.pairwise_insert]
        exact ⟨hp, fun y hy _ => (mem_filter.mp (hS hy)).2.2⟩
      · exact Or.inr ⟨f, fun i => filter_subset _ _ (hf i), h'⟩
    · rcases ih (a + 1) b M₂ h (by omega) with ⟨S, hS, h'⟩ | ⟨f, hf, h'⟩
      · exact Or.inl ⟨S, hS.trans (filter_subset _ _), h'⟩
      · have hf' : ∀ i, G.Adj x (f i) := fun i => (mem_filter.mp (hf i)).2
        have hne : x ∉ Set.range f := by
          rintro ⟨i, hi⟩; exact hG x (by simpa [hi] using hf' i)
        refine Or.inr ⟨⟨Fin.cons x f, Fin.cons_injective_iff.mpr ⟨hne, f.injective⟩⟩, ?_, ?_⟩
        · intro i
          refine Fin.cases hx (fun i => filter_subset _ _ (hf i)) i
        · intro i j
          refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
          · simp
          · intro _; simpa using hf' j
          · simp
          · intro hij; simpa using h' i j (by simpa using hij)
    · rcases ih (a + 1) b M₃ h (by omega) with ⟨S, hS, h'⟩ | ⟨f, hf, h'⟩
      · exact Or.inl ⟨S, hS.trans (filter_subset _ _), h'⟩
      · have hf' : ∀ i, G.Adj (f i) x := fun i => (mem_filter.mp (hf i)).2
        have hne : x ∉ Set.range f := by
          rintro ⟨i, hi⟩; exact hG x (by simpa [hi] using hf' i)
        refine Or.inr ⟨⟨Fin.snoc (α := fun _ => V) f x,
          Fin.snoc_injective_iff.mpr ⟨f.injective, hne⟩⟩, ?_, ?_⟩
        · intro i
          refine Fin.lastCases (by simpa using hx)
            (fun i => by simpa using filter_subset _ _ (hf i)) i
        · intro i j
          refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
          · simp
          · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last _))
          · intro _; simpa using hf' i
          · intro hij; simpa using h' i j (by simpa using hij)

theorem arrows_L (a b : ℕ) : Arrows (L a b) (a + 1) (b + 1) := by
  intro G hG
  rcases lemma_1 G hG a b univ (by simp) with ⟨S, -, h⟩ | ⟨f, -, h⟩
  · exact Or.inl ⟨S, h⟩
  · exact Or.inr ⟨f, h⟩

/-- The set defining `k n m` is non-empty, so `k n m` has the defining property. -/
theorem arrows_k (n m : ℕ) : Arrows (k n m) n m := by
  refine Nat.sInf_mem (s := {N | Arrows N n m}) ?_
  rcases n with _ | a
  · exact ⟨0, fun G _ => Or.inl ⟨∅, by simp⟩⟩
  rcases m with _ | b
  · exact ⟨0, fun G _ => Or.inr ⟨⟨Fin.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩⟩
  exact ⟨_, arrows_L a b⟩

theorem k_le {N n m : ℕ} (h : Arrows N n m) : k n m ≤ N := Nat.sInf_le h

/-! ## The three relations -/

section Relations

variable {V : Type*}

/-- An oriented graph: at most one arc on each pair (so no loops). -/
def Oriented (G : Digraph V) : Prop := ∀ u v, G.Adj u v → ¬ G.Adj v u

/-- `Rel G i x y` is `y ∈ N_{i+1}(x)` in the notation of Section 2: for `i = 0, 1, 2` the vertex `y`
is respectively a non-neighbour (`≠ x`), an out-neighbour, an in-neighbour of `x`. -/
def Rel (G : Digraph V) (i : Fin 3) (x y : V) : Prop :=
  match i with
  | 0 => x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x
  | 1 => G.Adj x y
  | 2 => G.Adj y x

open Classical in
/-- `N_i(x) ∩ Y`. -/
noncomputable def nbr (G : Digraph V) (i : Fin 3) (x : V) (Y : Finset V) : Finset V :=
  Y.filter (Rel G i x)

/-- The number `a'` of indices equal to `1` in the text (here `0`). -/
def cntA {j : ℕ} (c : Fin j → Fin 3) : ℕ := (univ.filter fun u => c u = 0).card

/-- The number `b' = j - a'` of the remaining indices. -/
def cntB {j : ℕ} (c : Fin j → Fin 3) : ℕ := (univ.filter fun u => c u ≠ 0).card

/-- The densities `p_1 = ρ`, `p_2 = p_3 = (1-ρ)/2`. -/
noncomputable def dens (ρ : ℝ) : Fin 3 → ℝ := ![ρ, (1 - ρ) / 2, (1 - ρ) / 2]

end Relations

/-! ### Section 1 and Lemma 0: proofs -/

section
variable {V : Type*}

theorem arrows_of_oriented_aux {N n m : ℕ}
    (h : ∀ G : Digraph (Fin N), Oriented G → IndepIn G univ n ∨ TTIn G univ m) :
    Arrows N n m := by
  intro G hG
  let G' : Digraph (Fin N) := ⟨fun u v => G.Adj u v ∧ (¬ G.Adj v u ∨ u < v)⟩
  have hO : Oriented G' := by
    rintro u v ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases h2 with h2 | h2
    · exact h2 h3
    · rcases h4 with h4 | h4
      · exact h4 h1
      · exact lt_asymm h2 h4
  rcases h G' hO with ⟨S, -, hc, hS⟩ | ⟨f, -, hf⟩
  · refine Or.inl ⟨S, hc, fun u hu v hv huv hadj => ?_⟩
    have h1 := hS hu hv huv
    have h2 := hS hv hu huv.symm
    by_cases h3 : G.Adj v u
    · rcases lt_or_gt_of_ne huv with h4 | h4
      · exact h1 ⟨hadj, Or.inr h4⟩
      · exact h2 ⟨h3, Or.inr h4⟩
    · exact h1 ⟨hadj, Or.inl h3⟩
  · exact Or.inr ⟨f, fun i j hij => (hf i j hij).1⟩

theorem not_rel_self (G : Digraph V) (hG : Oriented G) (i : Fin 3) (x : V) : ¬ Rel G i x x := by
  fin_cases i
  · simp [Rel]
  · exact fun h => hG x x h h
  · exact fun h => hG x x h h

theorem IndepIn.mono {G : Digraph V} {M W : Finset V} (hMW : M ⊆ W) {n : ℕ}
    (h : IndepIn G M n) : IndepIn G W n := by
  obtain ⟨S, h1, h2⟩ := h; exact ⟨S, h1.trans hMW, h2⟩

theorem TTIn.mono {G : Digraph V} {M W : Finset V} (hMW : M ⊆ W) {n : ℕ}
    (h : TTIn G M n) : TTIn G W n := by
  obtain ⟨S, h1, h2⟩ := h; exact ⟨S, fun i => hMW (h1 i), h2⟩

theorem IndepIn.anti {G : Digraph V} {M : Finset V} {n n' : ℕ} (hn : n' ≤ n)
    (h : IndepIn G M n) : IndepIn G M n' := by
  obtain ⟨S, h1, h2, h3⟩ := h
  obtain ⟨S', hS', hc⟩ := exists_subset_card_eq (h2 ▸ hn : n' ≤ S.card)
  exact ⟨S', hS'.trans h1, hc, h3.mono (by exact_mod_cast hS')⟩

theorem TTIn.anti {G : Digraph V} {M : Finset V} {n n' : ℕ} (hn : n' ≤ n)
    (h : TTIn G M n) : TTIn G M n' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨(Fin.castLEEmb hn).trans f, fun i => h1 _, fun i j hij => h2 _ _ (by simpa using hij)⟩

/-- One step of the merging lemma, independent sets. -/
theorem merge_indep {G : Digraph V} {M W : Finset V} {x : V} (hx : x ∈ W) (hMW : M ⊆ W)
    (hM : ∀ y ∈ M, Rel G 0 x y) {n : ℕ} (h : IndepIn G M n) : IndepIn G W (n + 1) := by
  classical
  obtain ⟨S, hS, hc, hp⟩ := h
  have hxS : x ∉ S := fun hh => (hM _ (hS hh)).1 rfl
  refine ⟨insert x S, insert_subset hx (hS.trans hMW), by rw [card_insert_of_notMem hxS, hc], ?_⟩
  rw [coe_insert, Set.pairwise_insert]
  exact ⟨hp, fun y hy _ => (hM _ (hS hy)).2⟩

/-- One step of the merging lemma, transitive tournaments. -/
theorem merge_tt {G : Digraph V} (hG : Oriented G) {M W : Finset V} {x : V} (hx : x ∈ W)
    (hMW : M ⊆ W) {i : Fin 3} (hi : i ≠ 0)
    (hM : ∀ y ∈ M, Rel G i x y) {n : ℕ} (h : TTIn G M n) : TTIn G W (n + 1) := by
  obtain ⟨f, hf, h'⟩ := h
  have hne : x ∉ Set.range f := by
    rintro ⟨u, hu⟩; exact not_rel_self G hG i x (by simpa [hu] using hM _ (hf u))
  have hi' : i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2) i hi
  rcases hi' with rfl | rfl
  · have hf' : ∀ i, G.Adj x (f i) := fun i => hM _ (hf i)
    refine ⟨⟨Fin.cons x f, Fin.cons_injective_iff.mpr ⟨hne, f.injective⟩⟩, ?_, ?_⟩
    · intro i
      refine Fin.cases hx (fun i => hMW (hf i)) i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · intro _; simpa using hf' j
      · simp
      · intro hij; simpa using h' i j (by simpa using hij)
  · have hf' : ∀ i, G.Adj (f i) x := fun i => hM _ (hf i)
    refine ⟨⟨Fin.snoc (α := fun _ => V) f x,
      Fin.snoc_injective_iff.mpr ⟨f.injective, hne⟩⟩, ?_, ?_⟩
    · intro i
      refine Fin.lastCases (by simpa using hx) (fun i => by simpa using hMW (hf i)) i
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last _))
      · intro _; simpa using hf' i
      · intro hij; simpa using h' i j (by simpa using hij)

theorem cntA_succ {j : ℕ} (c : Fin (j + 1) → Fin 3) :
    cntA c = (if c 0 = 0 then 1 else 0) + cntA (fun u => c u.succ) := by
  unfold cntA; rw [Fin.card_filter_univ_succ]; split_ifs <;> simp [add_comm]

theorem cntB_succ {j : ℕ} (c : Fin (j + 1) → Fin 3) :
    cntB c = (if c 0 = 0 then 0 else 1) + cntB (fun u => c u.succ) := by
  unfold cntB; rw [Fin.card_filter_univ_succ]
  by_cases h : c 0 = 0 <;> simp [h, add_comm]

theorem cntA_add_cntB {j : ℕ} (c : Fin j → Fin 3) : cntA c + cntB c = j := by
  unfold cntA cntB; rw [card_filter_add_card_filter_not]; simp

theorem lemma_0_indep_aux (G : Digraph V) (_hG : Oriented G) {j : ℕ} (x : Fin j → V)
    (c : Fin j → Fin 3) (M W : Finset V) (hxW : ∀ u, x u ∈ W) (hMW : M ⊆ W)
    (hx : ∀ u v, u < v → Rel G (c u) (x u) (x v)) (hM : ∀ u, ∀ y ∈ M, Rel G (c u) (x u) y)
    {n : ℕ} (h : IndepIn G M n) : IndepIn G W (cntA c + n) := by
  classical
  induction j generalizing W with
  | zero => simpa [cntA] using h.mono hMW
  | succ j ih =>
    have h1 := ih (fun u => x u.succ) (fun u => c u.succ) (W.filter (Rel G (c 0) (x 0)))
      (fun u => mem_filter.mpr ⟨hxW _, hx _ _ (Fin.succ_pos u)⟩)
      (fun y hy => mem_filter.mpr ⟨hMW hy, hM _ _ hy⟩)
      (fun u v huv => hx _ _ (by simpa using huv)) (fun u => hM _)
    rw [cntA_succ]
    split_ifs with h0
    · rw [add_comm 1, add_right_comm]
      refine merge_indep (hxW 0) (filter_subset _ _) (fun y hy => ?_) h1
      rw [← h0]; exact (mem_filter.mp hy).2
    · rw [zero_add]; exact h1.mono (filter_subset _ _)

theorem lemma_0_tt_aux (G : Digraph V) (hG : Oriented G) {j : ℕ} (x : Fin j → V)
    (c : Fin j → Fin 3) (M W : Finset V) (hxW : ∀ u, x u ∈ W) (hMW : M ⊆ W)
    (hx : ∀ u v, u < v → Rel G (c u) (x u) (x v)) (hM : ∀ u, ∀ y ∈ M, Rel G (c u) (x u) y)
    {m : ℕ} (h : TTIn G M m) : TTIn G W (cntB c + m) := by
  classical
  induction j generalizing W with
  | zero => simpa [cntB] using h.mono hMW
  | succ j ih =>
    have h1 := ih (fun u => x u.succ) (fun u => c u.succ) (W.filter (Rel G (c 0) (x 0)))
      (fun u => mem_filter.mpr ⟨hxW _, hx _ _ (Fin.succ_pos u)⟩)
      (fun y hy => mem_filter.mpr ⟨hMW hy, hM _ _ hy⟩)
      (fun u v huv => hx _ _ (by simpa using huv)) (fun u => hM _)
    rw [cntB_succ]
    split_ifs with h0
    · rw [zero_add]; exact h1.mono (filter_subset _ _)
    · rw [add_comm 1, add_right_comm]
      exact merge_tt hG (hxW 0) (filter_subset _ _) h0 (fun y hy => (mem_filter.mp hy).2) h1

end

/-! ### Lemma 2: proofs -/

/-- Hoeffding's lemma for a Bernoulli variable. -/
theorem bernoulli_mgf {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (h : ℝ) :
    ρ * Real.exp h + (1 - ρ) ≤ Real.exp (ρ * h + h ^ 2 / 8) := by
  open MeasureTheory ProbabilityTheory in
  let μ : Measure ℝ := ENNReal.ofReal ρ • Measure.dirac 1 + ENNReal.ofReal (1 - ρ) • Measure.dirac 0
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = ρ * f 1 + (1 - ρ) * f 0 := by
    intro f
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac, ENNReal.toReal_ofReal h0.le, ENNReal.toReal_ofReal (by linarith)]
    · simp
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h0.le (by linarith)]; simp⟩
  have hb : ∀ᵐ x ∂μ, (fun x : ℝ => x) x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ae_add_measure_iff.mpr ⟨?_, ?_⟩ <;>
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]; simp
  have hs := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun x : ℝ => x) aemeasurable_id hb).mgf_le h
  rw [mgf, hint, hint] at hs
  norm_num at hs
  have e1 : Real.exp (h * (1 - ρ)) = Real.exp h * Real.exp (-(h * ρ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1] at hs
  calc ρ * Real.exp h + (1 - ρ)
      = (ρ * (Real.exp h * Real.exp (-(h * ρ))) + (1 - ρ) * Real.exp (-(h * ρ))) *
          Real.exp (h * ρ) := by
        have : Real.exp (-(h * ρ)) * Real.exp (h * ρ) = 1 := by rw [← Real.exp_add]; simp
        linear_combination (-(ρ * Real.exp h + (1 - ρ))) * this
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem L_mul (A B : ℕ) (ρ : ℝ) : (L A B : ℝ) * (ρ ^ A * ((1 - ρ) / 2) ^ B) =
    ((A + B).choose A : ℝ) * (ρ ^ A * (1 - ρ) ^ B) := by
  rw [L]; push_cast; rw [div_pow]; field_simp

theorem lemma_2_upper_aux {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (A B : ℕ) (hAB : 1 ≤ A + B) :
    (L A B : ℝ) * (ρ ^ A * ((1 - ρ) / 2) ^ B) ≤
      Real.exp (-2 * (A - ρ * (A + B)) ^ 2 / (A + B)) := by
  rw [L_mul]
  have hn : (0 : ℝ) < A + B := by exact_mod_cast hAB
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 4 * (A - ρ * (A + B)) / (A + B) := ⟨_, rfl⟩
  have h2 : (ρ * Real.exp h) ^ A * (1 - ρ) ^ B * ((A + B).choose A : ℝ) ≤
      (ρ * Real.exp h + (1 - ρ)) ^ (A + B) := by
    rw [add_pow]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun m => (ρ * Real.exp h) ^ m *
      (1 - ρ) ^ (A + B - m) * ((A + B).choose m : ℝ)) (fun m _ => ?_)
      (mem_range.mpr (by omega : A < A + B + 1)))
    · simp
    · have : 0 ≤ 1 - ρ := by linarith
      positivity
  have h3 := h2.trans (pow_le_pow_left₀ (by have := Real.exp_pos h; nlinarith)
    (bernoulli_mgf h0 h1 h) _)
  rw [← Real.exp_natCast_mul, mul_pow, ← Real.exp_natCast_mul] at h3
  have h4 : ((A + B).choose A : ℝ) * (ρ ^ A * (1 - ρ) ^ B) =
     (ρ ^ A * Real.exp (A * h) * (1 - ρ) ^ B * ((A + B).choose A : ℝ)) * Real.exp (-(A * h)) := by
    have : Real.exp (A * h) * Real.exp (-(A * h)) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-(((A + B).choose A : ℝ) * (ρ ^ A * (1 - ρ) ^ B))) * this
  rw [h4]
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add, hh]; congr 1; push_cast; field_simp; ring

theorem binom_mode (a b k : ℕ) (hk : k ≤ a + b) :
    (a + b).choose k * a ^ k * b ^ (a + b - k) ≤ (a + b).choose a * a ^ a * b ^ b := by
  have key : ∀ k, (a + b).choose (k + 1) * (k + 1) = (a + b).choose k * (a + b - k) :=
    fun k => Nat.choose_succ_right_eq _ _
  rcases le_total k a with h | h
  · have hstep : ∀ j, j < a → k ≤ j → (a + b).choose (j + 1) * a ^ (j + 1) * b ^ (a + b - (j + 1)) ≤
        (a + b).choose a * a ^ a * b ^ b → (a + b).choose j * a ^ j * b ^ (a + b - j) ≤
        (a + b).choose a * a ^ a * b ^ b := ?_
    · exact Nat.decreasingInduction' hstep h (by simp)
    intro j hj _ ih
    refine le_trans ?_ ih
    have h1 : (a + b).choose j * b ≤ (a + b).choose (j + 1) * a := by
      refine Nat.le_of_mul_le_mul_right (c := j + 1) ?_ (by omega)
      calc _ = (a + b).choose j * (b * (j + 1)) := by ring
        _ ≤ (a + b).choose j * ((a + b - j) * a) := by
            gcongr
            · omega
            · omega
        _ = _ := by rw [← mul_assoc, ← key]; ring
    rw [show a + b - j = (a + b - (j + 1)) + 1 by omega, pow_succ, pow_succ]
    calc _ = ((a + b).choose j * b) * (a ^ j * b ^ (a + b - (j + 1))) := by ring
      _ ≤ ((a + b).choose (j + 1) * a) * (a ^ j * b ^ (a + b - (j + 1))) := by gcongr
      _ = _ := by ring
  · induction k, h using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      refine le_trans ?_ (ih (by omega))
      have h1 : (a + b).choose (j + 1) * a ≤ (a + b).choose j * b := by
        refine Nat.le_of_mul_le_mul_right (c := j + 1) ?_ (by omega)
        calc _ = ((a + b).choose (j + 1) * (j + 1)) * a := by ring
          _ = (a + b).choose j * ((a + b - j) * a) := by rw [key]; ring
          _ ≤ (a + b).choose j * (b * (j + 1)) := by
            gcongr
            · omega
            · omega
          _ = _ := by ring
      rw [show a + b - j = (a + b - (j + 1)) + 1 by omega, pow_succ, pow_succ]
      calc _ = ((a + b).choose (j + 1) * a) * (a ^ j * b ^ (a + b - (j + 1))) := by ring
        _ ≤ ((a + b).choose j * b) * (a ^ j * b ^ (a + b - (j + 1))) := by gcongr
        _ = _ := by ring

theorem lemma_2_lower_aux (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {ρ : ℝ} (hρ : ρ = a / (a + b)) :
    1 ≤ ((a : ℝ) + b + 1) * ((L a b : ℝ) * (ρ ^ a * ((1 - ρ) / 2) ^ b)) := by
  have hs : (0 : ℝ) < a + b := by exact_mod_cast (by omega : 0 < a + b)
  have h1 : 1 - ρ = b / (a + b) := by rw [hρ]; field_simp; ring
  have h2 : (a + b) ^ (a + b) ≤ (a + b + 1) * ((a + b).choose a * a ^ a * b ^ b) := by
    rw [add_pow]
    refine (sum_le_card_nsmul _ _ ((a + b).choose a * a ^ a * b ^ b) fun k hk => ?_).trans
      (by simp)
    refine le_trans (le_of_eq (by push_cast; ring)) (binom_mode a b k (by simpa [Nat.lt_succ_iff] using hk))
  have h3 : ((a : ℝ) + b) ^ (a + b) ≤ (a + b + 1) * ((a + b).choose a * a ^ a * b ^ b) := by
    exact_mod_cast h2
  rw [L_mul, h1, hρ, div_pow, div_pow]
  rw [show ((a : ℝ) + b + 1) * (((a + b).choose a : ℝ) * ((a : ℝ) ^ a / (a + b) ^ a *
    ((b : ℝ) ^ b / (a + b) ^ b))) =
    ((a + b + 1) * ((a + b).choose a * a ^ a * b ^ b)) / ((a : ℝ) + b) ^ (a + b) by
      rw [pow_add]; field_simp]
  exact (one_le_div (by positivity)).mpr h3

/-! ### Lemma 4: proofs -/

section
variable {V : Type*}

theorem card_nbr_sum (G : Digraph V) (W : Finset V) (w : V) :
    W.card ≤ (nbr G 0 w W).card + (nbr G 1 w W).card + (nbr G 2 w W).card + 1 := by
  classical
  have hcov : W ⊆ insert w ((nbr G 0 w W ∪ nbr G 1 w W) ∪ nbr G 2 w W) := by
    intro y hy
    simp only [nbr, mem_insert, mem_union, mem_filter, hy, true_and, Rel]
    by_cases h : y = w
    · exact Or.inl h
    · have := Ne.symm h; tauto
  refine (card_le_card hcov).trans ((card_insert_le _ _).trans ?_)
  have h1 := card_union_le (nbr G 0 w W ∪ nbr G 1 w W) (nbr G 2 w W)
  have h2 := card_union_le (nbr G 0 w W) (nbr G 1 w W)
  omega

theorem dens_nonneg {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (i : Fin 3) : 0 < dens ρ i ∧ dens ρ i ≤ 1 := by
  fin_cases i <;> simp [dens] <;> constructor <;> linarith

theorem dens_step (ρ : ℝ) {j : ℕ} (c : Fin j → Fin 3) (i : Fin 3) :
    ρ ^ cntA (Fin.cons i c : Fin (j + 1) → Fin 3) *
      ((1 - ρ) / 2) ^ cntB (Fin.cons i c : Fin (j + 1) → Fin 3) =
    dens ρ i * (ρ ^ cntA c * ((1 - ρ) / 2) ^ cntB c) := by
  rw [cntA_succ, cntB_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, pow_add]
  fin_cases i <;> simp [dens] <;> ring

theorem lemma_4_greedy (G : Digraph V) (hG : Oriented G) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {ε : ℝ} (hε0 : 0 < ε) (n : ℕ) (W₀ : Finset V) (hn : W₀.card = n)
    (hne : W₀.Nonempty) :
    ∃ (j : ℕ) (x : Fin j → V) (c : Fin j → Fin 3) (W : Finset V), W.Nonempty ∧ W ⊆ W₀ ∧
      (∀ u, x u ∈ W₀) ∧
      (∀ u v, u < v → Rel G (c u) (x u) (x v)) ∧ (∀ u, ∀ y ∈ W, Rel G (c u) (x u) y) ∧
      (1 + ε / 2) ^ j * (ρ ^ cntA c * ((1 - ρ) / 2) ^ cntB c) * W₀.card ≤ W.card ∧
      (∀ w ∈ W, ∀ i, (dens ρ i - ε) * W.card - 1 ≤ (nbr G i w W).card) := by
  classical
  induction n using Nat.strong_induction_on generalizing W₀ with
  | _ n ih =>
  by_cases hreg : ∀ w ∈ W₀, ∀ i, (dens ρ i - ε) * W₀.card - 1 ≤ (nbr G i w W₀).card
  · exact ⟨0, Fin.elim0, Fin.elim0, W₀, hne, Subset.rfl, fun u => u.elim0, fun u => u.elim0,
      fun u => u.elim0, by simp [cntA, cntB], hreg⟩
  push Not at hreg
  obtain ⟨w, hw, i, hi⟩ := hreg
  have hpos : (0 : ℝ) < W₀.card := by exact_mod_cast hne.card_pos
  obtain ⟨i', hi'⟩ : ∃ i', (dens ρ i' + ε / 2) * W₀.card < (nbr G i' w W₀).card := by
    by_contra hcon
    push Not at hcon
    have hs : (W₀.card : ℝ) ≤
      (nbr G 0 w W₀).card + (nbr G 1 w W₀).card + (nbr G 2 w W₀).card + 1 := by
      exact_mod_cast card_nbr_sum G W₀ w
    have c0 := hcon 0
    have c1 := hcon 1
    have c2 := hcon 2
    have : dens ρ 0 + dens ρ 1 + dens ρ 2 = 1 := by simp [dens]; ring
    have h3 : (dens ρ 0 + dens ρ 1 + dens ρ 2) * (W₀.card : ℝ) = W₀.card := by rw [this, one_mul]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> nlinarith
  obtain ⟨hd0, hd1⟩ := dens_nonneg h0 h1 i'
  have hsub : nbr G i' w W₀ ⊆ W₀ := filter_subset _ _
  have hwn : w ∉ nbr G i' w W₀ := fun h => not_rel_self G hG i' w (mem_filter.mp h).2
  have hlt : (nbr G i' w W₀).card < n := by
    rw [← hn]; exact card_lt_card ⟨hsub, fun h => hwn (h hw)⟩
  have hne' : (nbr G i' w W₀).Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < (nbr G i' w W₀).card := lt_of_le_of_lt (by positivity) hi'
    exact_mod_cast this
  obtain ⟨j, x, c, W, hW, hWs, hx, hxx, hxW, hcard, hr⟩ := ih _ hlt _ rfl hne'
  refine ⟨j + 1, Fin.cons w x, Fin.cons i' c, W, hW, hWs.trans hsub, ?_, ?_, ?_, ?_, hr⟩
  · intro u; refine Fin.cases (by simpa using hw) (fun u => by simpa using hsub (hx u)) u
  · intro u v
    refine Fin.cases ?_ (fun u => ?_) u <;> refine Fin.cases ?_ (fun v => ?_) v
    · simp
    · intro _; simpa using (mem_filter.mp (hx v)).2
    · simp
    · intro huv; simpa using hxx u v (by simpa using huv)
  · intro u y hy
    refine Fin.cases ?_ (fun u => ?_) u
    · simpa using (mem_filter.mp (hWs hy)).2
    · simpa using hxW u y hy
  · rw [dens_step]
    refine le_trans ?_ hcard
    have hg : 0 ≤ (1 + ε / 2) ^ j * (ρ ^ cntA c * ((1 - ρ) / 2) ^ cntB c) := by
      have : 0 < 1 - ρ := by linarith
      positivity
    have h5 : (1 + ε / 2) * dens ρ i' * W₀.card ≤ (nbr G i' w W₀).card := by
      refine le_trans ?_ hi'.le
      gcongr
      nlinarith
    calc _ = ((1 + ε / 2) ^ j * (ρ ^ cntA c * ((1 - ρ) / 2) ^ cntB c)) *
        ((1 + ε / 2) * dens ρ i' * W₀.card) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hg

theorem indepIn_one {G : Digraph V} {M : Finset V} (h : M.Nonempty) : IndepIn G M 1 := by
  obtain ⟨x, hx⟩ := h; exact ⟨{x}, by simpa using hx, by simp, by simp⟩

theorem ttIn_one {G : Digraph V} {M : Finset V} (h : M.Nonempty) : TTIn G M 1 := by
  obtain ⟨x, hx⟩ := h
  exact ⟨⟨fun _ => x, fun i j _ => Subsingleton.elim i j⟩, fun _ => hx,
    fun i j hij => absurd hij (by simp [Subsingleton.elim i j])⟩

/-- Passing from `W` to the pages `M` of a mixed chain in `W` lowers the two parameters. -/
theorem residual (G : Digraph V) (hG : Oriented G) {j : ℕ} (x : Fin j → V)
    (c : Fin j → Fin 3) (M W : Finset V) (hxW : ∀ u, x u ∈ W) (hMW : M ⊆ W)
    (hx : ∀ u v, u < v → Rel G (c u) (x u) (x v)) (hM : ∀ u, ∀ y ∈ M, Rel G (c u) (x u) y)
    (hne : M.Nonempty) {a b : ℕ}
    (ha : ¬ IndepIn G W (a + 1)) (hb : ¬ TTIn G W (b + 1)) :
    ∃ A B, a = cntA c + A ∧ b = cntB c + B ∧ 1 ≤ A ∧ 1 ≤ B ∧
      ¬ IndepIn G M (A + 1) ∧ ¬ TTIn G M (B + 1) := by
  have h1 : cntA c + 1 ≤ a := by
    by_contra h
    exact ha ((lemma_0_indep_aux G hG x c M W hxW hMW hx hM (indepIn_one hne)).anti (by omega))
  have h2 : cntB c + 1 ≤ b := by
    by_contra h
    exact hb ((lemma_0_tt_aux G hG x c M W hxW hMW hx hM (ttIn_one hne)).anti (by omega))
  refine ⟨a - cntA c, b - cntB c, by omega, by omega, by omega, by omega, fun h => ha ?_,
    fun h => hb ?_⟩
  · exact (lemma_0_indep_aux G hG x c M W hxW hMW hx hM h).anti (by omega)
  · exact (lemma_0_tt_aux G hG x c M W hxW hMW hx hM h).anti (by omega)

theorem card_lt_L (G : Digraph V) (hG : Oriented G) {M : Finset V} {A B : ℕ}
    (ha : ¬ IndepIn G M (A + 1)) (hb : ¬ TTIn G M (B + 1)) : M.card < L A B := by
  by_contra h
  exact (lemma_1 G (fun v hv => hG v v hv hv) A B M (not_lt.mp h)).elim ha hb

theorem lemma_4_aux [Fintype V] [Nonempty V] (G : Digraph V) (hG : Oriented G)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {ρ : ℝ} (hρ : ρ = a / (a + b))
    {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    (hα : ¬ IndepIn G univ (a + 1)) (htt : ¬ TTIn G univ (b + 1)) :
    ∃ (j : ℕ) (x : Fin j → V) (c : Fin j → Fin 3) (W : Finset V), W.Nonempty ∧
      (∀ u v, u < v → Rel G (c u) (x u) (x v)) ∧ (∀ u, ∀ y ∈ W, Rel G (c u) (x u) y) ∧
      (1 + ε / 2) ^ j * (ρ ^ cntA c * ((1 - ρ) / 2) ^ cntB c) * Fintype.card V ≤ W.card ∧
      (∀ w ∈ W, ∀ i, (dens ρ i - ε) * W.card - 1 ≤ (nbr G i w W).card) ∧
      (1 + ε / 2) ^ j * Fintype.card V * (ρ ^ a * ((1 - ρ) / 2) ^ b) < 1 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h0 : 0 < ρ := by rw [hρ]; positivity
  have h1 : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
  have h2 : 0 < (1 - ρ) / 2 := by linarith
  obtain ⟨j, x, c, W, hW, -, -, hxx, hxW, hcard, hr⟩ :=
    lemma_4_greedy G hG h0 h1 hε0 _ univ rfl univ_nonempty
  rw [card_univ] at hcard
  refine ⟨j, x, c, W, hW, hxx, hxW, hcard, hr, ?_⟩
  obtain ⟨A, B, hA, hB, hA1, hB1, h3, h4⟩ :=
    residual G hG x c W univ (fun _ => mem_univ _) (subset_univ _) hxx hxW hW hα htt
  have h5 : (W.card : ℝ) < L A B := by exact_mod_cast card_lt_L G hG h3 h4
  have h6 := lemma_2_upper_aux h0 h1 A B (by omega)
  have h7 : Real.exp (-2 * (A - ρ * (A + B)) ^ 2 / (A + B)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (A - ρ * (A + B))]) (by positivity)
  calc _ = ((1 + ε / 2) ^ j * (ρ ^ cntA c * ((1 - ρ) / 2) ^ cntB c) * Fintype.card V) *
        (ρ ^ A * ((1 - ρ) / 2) ^ B) := by
        nth_rewrite 1 [hA, hB]; rw [pow_add, pow_add]; ring
    _ ≤ W.card * (ρ ^ A * ((1 - ρ) / 2) ^ B) := by gcongr
    _ < L A B * (ρ ^ A * ((1 - ρ) / 2) ^ B) := by gcongr
    _ ≤ 1 := h6.trans h7

end

/-! ### Lemma 3: proofs -/

section
variable {V : Type*}

theorem inner_calc [Fintype V] [DecidableEq V] (Y S S' : Finset V) (hS : S ⊆ Y) (hS' : S' ⊆ Y)
    (d : ℕ) (hd : 0 < d) (hSc : S.card = d) (hSc' : S'.card = d) (hY : Y.Nonempty)
    {α : ℝ} (hα : 0 < α) :
    ∑ v : V, (((if v ∈ S then (1 : ℝ) else 0) - d / Y.card * (if v ∈ Y then 1 else 0)) / √(α * d)) *
      (((if v ∈ S' then (1 : ℝ) else 0) - d / Y.card * (if v ∈ Y then 1 else 0)) / √(α * d)) =
    ((S ∩ S').card - (d : ℝ) / Y.card * d) / (α * d) := by
  have hy : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : √(α * d) * √(α * d) = α * d := Real.mul_self_sqrt (by positivity)
  have h1 : ∀ v : V, (((if v ∈ S then (1 : ℝ) else 0) - d / Y.card * (if v ∈ Y then 1 else 0)) /
      √(α * d)) * (((if v ∈ S' then (1 : ℝ) else 0) - d / Y.card * (if v ∈ Y then 1 else 0)) /
      √(α * d)) = ((if v ∈ S ∩ S' then (1 : ℝ) else 0) - d / Y.card * (if v ∈ S then 1 else 0)
       - d / Y.card * (if v ∈ S' then 1 else 0) + (d / Y.card) ^ 2 * (if v ∈ Y then 1 else 0)) /
       (α * d) := by
    intro v
    rw [div_mul_div_comm, hsq]
    congr 1
    by_cases a1 : v ∈ S <;> by_cases a2 : v ∈ S'
    · simp [a1, a2, hS a1]; ring
    · simp [a1, a2, hS a1]; ring
    · simp [a1, a2, hS' a2]; ring
    · by_cases a3 : v ∈ Y <;> simp [a1, a2, a3]; ring
  simp_rw [h1]
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum]
  simp only [sum_boole, filter_mem_eq_inter, univ_inter, hSc, hSc']
  congr 1; field_simp; ring

theorem lemma_3_aux (hgeo : GeometricLemma) [Fintype V] (G : Digraph V)
    (X : Finset V) (Y : Fin 3 → Finset V) (hX : X.Nonempty) (hY : ∀ i, (Y i).Nonempty)
    (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (hdeg : ∀ i, ∀ x ∈ X, d i ≤ (nbr G i x (Y i)).card)
    (α : Fin 3 → ℝ) (hα : ∀ i, 0 < α i) :
    ∃ x ∈ X, ∃ (l : Fin 3) (lam : ℝ) (X' : Finset V) (Y' : Fin 3 → Finset V),
      -1 ≤ lam ∧ X' ⊆ X ∧ (∀ i, Y' i ⊆ nbr G i x (Y i) ∧ (Y' i).card = d i) ∧
      ((3 : ℝ) ^ 12)⁻¹ * Real.exp (-(4 * (3 : ℝ) ^ (3 / 2 : ℝ)) * √(lam + 1)) * X.card
        ≤ X'.card ∧
      (∀ y ∈ X', ∀ i, ((d i : ℝ) / (Y i).card - α i) * d i ≤ (nbr G i y (Y' i)).card) ∧
      (∀ y ∈ X', ((d l : ℝ) / (Y l).card + lam * α l) * d l ≤ (nbr G l y (Y' l)).card) := by
  classical
  have hS : ∀ i, ∀ x : X, ∃ S ⊆ nbr G i x (Y i), S.card = d i :=
    fun i x => exists_subset_card_eq (hdeg i x x.2)
  choose S hS hSc using hS
  have hSY : ∀ i x, S i x ⊆ Y i := fun i x => (hS i x).trans (filter_subset _ _)
  let e : X ≃ Fin X.card := X.equivFin
  let f : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hn : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  let σ : Fin 3 → Fin X.card → EuclideanSpace ℝ (Fin (Fintype.card V)) := fun i u =>
    WithLp.toLp 2 fun v => ((if f.symm v ∈ S i (e.symm u) then (1 : ℝ) else 0) -
      d i / (Y i).card * (if f.symm v ∈ Y i then 1 else 0)) / √(α i * d i)
  have hinner : ∀ i u u', inner ℝ (σ i u) (σ i u') =
      ((S i (e.symm u) ∩ S i (e.symm u')).card - (d i : ℝ) / (Y i).card * d i) / (α i * d i) := by
    intro i u u'
    rw [← inner_calc (Y i) _ _ (hSY i _) (hSY i _) (d i) (hd i) (hSc i _) (hSc i _) (hY i) (hα i),
      PiLp.inner_apply, ← f.symm.sum_comp]
    refine sum_congr rfl fun v _ => ?_
    simp [σ, mul_comm]
  have hkey : ∀ i u u' (r : ℝ), r ≤ inner ℝ (σ i u) (σ i u') →
      ((d i : ℝ) / (Y i).card + r * α i) * d i ≤
        (nbr G i (e.symm u' : V) (S i (e.symm u))).card := by
    intro i u u' r h
    have hd' : (0 : ℝ) < d i := by exact_mod_cast hd i
    rw [hinner, le_div_iff₀ (mul_pos (hα i) hd')] at h
    have h2 : (S i (e.symm u) ∩ S i (e.symm u')).card ≤
        (nbr G i (e.symm u' : V) (S i (e.symm u))).card := by
      refine card_le_card fun v hv => ?_
      rw [mem_inter] at hv
      exact mem_filter.mpr ⟨hv.1, (mem_filter.mp (hS i _ hv.2)).2⟩
    have h3 : ((S i (e.symm u) ∩ S i (e.symm u')).card : ℝ) ≤
        (nbr G i (e.symm u' : V) (S i (e.symm u))).card := by exact_mod_cast h2
    linarith
  obtain ⟨lam, hlam, l, hl⟩ := hgeo 3 (by norm_num) (Fintype.card V) (Fin X.card)
    (fun _ => (X.card : ℝ)⁻¹) (fun _ => by positivity) (by simp [hn.ne']) σ
  let E : Fin X.card → Fin X.card → Prop := fun u u' => lam ≤ inner ℝ (σ l u) (σ l u') ∧
    ∀ j, j ≠ l → -1 ≤ inner ℝ (σ j u) (σ j u')
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((3 : ℝ) ^ 12)⁻¹ *
    Real.exp (-(4 * (3 : ℝ) ^ (3 / 2 : ℝ)) * √(lam + 1)) := ⟨_, rfl⟩
  have hl' : B ≤ ∑ u, ((univ.filter (E u)).card : ℝ) * ((X.card : ℝ)⁻¹ * (X.card : ℝ)⁻¹) := by
    rw [hB]
    refine le_trans (by norm_num) (hl.trans (le_of_eq ?_))
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  obtain ⟨u, hu⟩ : ∃ u, B * X.card ≤ (univ.filter (E u)).card := by
    by_contra hcon
    push Not at hcon
    have : Nonempty (Fin X.card) := ⟨⟨0, hX.card_pos⟩⟩
    have := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin X.card))) univ_nonempty
      fun u _ => mul_lt_mul_of_pos_right (hcon u)
        (by positivity : 0 < (X.card : ℝ)⁻¹ * (X.card : ℝ)⁻¹)
    refine absurd (hl'.trans_lt this) (not_lt.mpr (le_of_eq ?_))
    simp; field_simp
  refine ⟨e.symm u, (e.symm u).2, l, lam,
    (univ.filter (E u)).map (e.symm.toEmbedding.trans (Function.Embedding.subtype _)),
    fun i => S i (e.symm u), hlam, ?_, fun i => ⟨hS i _, hSc i _⟩, ?_, ?_, ?_⟩
  · intro y hy
    simp only [Finset.mem_map] at hy
    obtain ⟨v, _, rfl⟩ := hy
    exact (e.symm v).2
  · rw [card_map, ← hB]; exact hu
  · intro y hy i
    simp only [Finset.mem_map, mem_filter, mem_univ, true_and] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    have : -1 ≤ inner ℝ (σ i u) (σ i v) := by
      by_cases h : i = l
      · subst h; exact hlam.trans hv.1
      · exact hv.2 i h
    have := hkey i u v _ this
    simpa [sub_eq_add_neg] using this
  · intro y hy
    simp only [Finset.mem_map, mem_filter, mem_univ, true_and] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact hkey l u v _ hv.1

end

/-! ### The numerical facts in the proof of Theorem 4: proofs -/

/-- The constants in the proof of Theorem 4: `le` is `log (1/η)`, `r` is `√λ₀`. -/
structure Cst (p : Fin 3 → ℝ) (μ η le r C ε c : ℝ) (t : ℕ) : Prop where
  η0 : 0 < η
  η1 : η ≤ 1 / 4
  ηp : ∀ i, η * μ ^ 2 ≤ p i
  p1 : ∀ i, p i ≤ 1
  le1 : 1 ≤ le
  exple : Real.exp (-le) = η
  μ1 : 27648 ≤ μ
  t1 : 27648 ≤ (t : ℝ)
  C0 : 20 ≤ C
  C2 : C ^ 2 = 432
  r1 : 100 ≤ r
  Cr : 8 * C * r = μ * le
  rt : r ^ 2 ≤ t
  rη : 4 * r ^ 2 ≤ 9 * t * η
  hε : ε = ((3 : ℝ) ^ 12)⁻¹ * Real.exp (-C * √(r ^ 2 + 1)) / 3
  hc : c = C * (10 / 3) * t / r

namespace Cst
variable {p : Fin 3 → ℝ} {μ η le r C ε c : ℝ} {t : ℕ}

theorem loss (h : Cst p μ η le r C ε c t) {k : ℕ} (hk : k ≤ t) :
    1 / 4 ≤ (1 - 1 / (t : ℝ)) ^ k := by
  have ht := h.t1
  have h1 : 1 / (t : ℝ) ≤ 1 / 27648 := one_div_le_one_div_of_le (by norm_num) ht
  have h0 : 0 < 1 / (t : ℝ) := by positivity
  have h2 : 0 < 1 - 1 / (t : ℝ) := by linarith
  refine le_trans ?_ (pow_le_pow_of_le_one h2.le (by linarith) hk)
  rw [← Real.exp_log h2, ← Real.exp_natCast_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]
  refine Real.exp_le_exp.mpr ?_
  have h3 := Real.one_sub_inv_le_log_of_pos h2
  have h4 : (t : ℝ) * (1 - (1 - 1 / (t : ℝ))⁻¹) = -(t / (t - 1)) := by
    have : (t : ℝ) - 1 ≠ 0 := by linarith
    have h5 : (t : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have h5 : (t : ℝ) / (t - 1) ≤ 1.1 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ t)
  have h7 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  rw [h7]; linarith

theorem log_ge {x : ℝ} (h0 : 0 ≤ x) : 2 * x / (x + 2) ≤ Real.log (1 + x) :=
  Real.le_log_one_add_of_nonneg h0

theorem log_ge_half {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) : x / 2 ≤ Real.log (1 + x) := by
  refine le_trans ?_ (log_ge h0)
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith

theorem sqrt_boost (h : Cst p μ η le r C ε c t) {lam : ℝ} (h1 : r ^ 2 < lam)
    (h2 : lam * η ≤ 4 * t) : C * √(lam + 1) ≤ c * Real.log (1 + lam / t) := by
  have ht : (0 : ℝ) < t := by linarith [h.t1]
  have hr : 0 < r := by linarith [h.r1]
  have hC : 0 < C := by linarith [h.C0]
  have hr2 : 10000 ≤ r ^ 2 := by nlinarith [h.r1]
  have hlam : 0 < lam := by linarith
  have hs : √(lam + 1) ≤ 10 / 9 * √lam := by
    rw [show (10 / 9 : ℝ) * √lam = √((10 / 9) ^ 2 * lam) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have key : √lam * r ≤ 3 * t * Real.log (1 + lam / t) := by
    have hsl : √lam * √lam = lam := Real.mul_self_sqrt hlam.le
    have hsr : r ≤ √lam := Real.le_sqrt_of_sq_le h1.le
    rcases le_total (lam / t) 2 with h3 | h3
    · have h4 := log_ge_half (by positivity) h3
      have h5 : lam / 2 ≤ t * Real.log (1 + lam / t) := by
        calc lam / 2 = t * (lam / t / 2) := by field_simp
          _ ≤ _ := by gcongr
      nlinarith [Real.sqrt_nonneg lam]
    · have h4 : 1 ≤ Real.log (1 + lam / t) := by
        refine le_trans ?_ (log_ge (by positivity))
        rw [le_div_iff₀ (by linarith)]; linarith
      have h5 : √lam * r ≤ 3 * t := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, Real.sq_sqrt hlam.le]
        have h6 : (lam * η) * (4 * r ^ 2) ≤ (4 * t) * (9 * t * η) :=
          mul_le_mul h2 h.rη (by positivity) (by positivity)
        have h7 : (lam * r ^ 2) * (4 * η) ≤ (3 * t) ^ 2 * (4 * η) := by nlinarith
        exact le_of_mul_le_mul_right h7 (by linarith [h.η0])
      nlinarith
  rw [h.hc]
  calc C * √(lam + 1) ≤ C * (10 / 9 * √lam) := by gcongr
    _ = C * (10 / 9) / r * (√lam * r) := by field_simp
    _ ≤ C * (10 / 9) / r * (3 * t * Real.log (1 + lam / t)) := by gcongr
    _ = _ := by ring

theorem ε_pos (h : Cst p μ η le r C ε c t) : 0 < ε := by rw [h.hε]; positivity

theorem ε_ge (h : Cst p μ η le r C ε c t) : Real.exp (-(μ * le / 4)) ≤ ε := by
  have hr := h.r1
  have hC := h.C0
  have h3 : Real.exp (-26) ≤ ((3 : ℝ) ^ 12)⁻¹ / 3 := by
    have : (3 : ℝ) ^ 12 * 3 ≤ Real.exp 26 := by
      have := Real.add_one_le_exp (2 : ℝ)
      have h5 : Real.exp 26 = Real.exp 2 ^ 13 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h5]
      calc (3 : ℝ) ^ 12 * 3 = 3 ^ 13 := by norm_num
        _ ≤ _ := by gcongr; linarith
    rw [Real.exp_neg, div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (by positivity) this
  have h1 : √(r ^ 2 + 1) ≤ r + 1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h2 := h.Cr
  calc Real.exp (-(μ * le / 4)) ≤ Real.exp (-26) * Real.exp (-C * √(r ^ 2 + 1)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have : C * √(r ^ 2 + 1) ≤ C * (r + 1) := by gcongr
        nlinarith
    _ ≤ (((3 : ℝ) ^ 12)⁻¹ / 3) * Real.exp (-C * √(r ^ 2 + 1)) := by gcongr
    _ = ε := by rw [h.hε]; ring

theorem X_pos (h : Cst p μ η le r C ε c t) {K B : ℕ} {S N : ℝ} (hK : K ≤ 3 * t) (hB : B ≤ 3 * t)
    (hS : S ≤ 6 * le) (hN : Real.exp (3 * μ * t * le) ≤ N) :
    0 < ε ^ (K + B) * Real.exp (-(c * S)) * N - K := by
  have ht := h.t1
  have hle := h.le1
  have hμ := h.μ1
  have hr := h.r1
  have hC := h.C0
  have h1 : Real.exp (-(3 / 2 * μ * t * le)) ≤ ε ^ (K + B) := by
    calc Real.exp (-(3 / 2 * μ * t * le)) = Real.exp (-(μ * le / 4)) ^ (6 * t) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (-(μ * le / 4)) ^ (K + B) :=
          pow_le_pow_of_le_one (Real.exp_pos _).le
            (Real.exp_le_one_iff.mpr (by nlinarith)) (by omega)
      _ ≤ _ := by gcongr; exact h.ε_ge
  have h2 : Real.exp (-(5 / 2 * t)) ≤ Real.exp (-(c * S)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hc0 : 0 ≤ c := by rw [h.hc]; positivity
    refine (mul_le_mul_of_nonneg_left hS hc0).trans ?_
    rw [h.hc, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have h3 : 20 * C * le ≤ 5 / 2 * r := by
      refine le_of_mul_le_mul_left (a := 8 * C) ?_ (by linarith)
      have := h.C2
      calc 8 * C * (20 * C * le) = 160 * C ^ 2 * le := by ring
        _ = 69120 * le := by rw [h.C2]; ring
        _ ≤ 5 / 2 * (μ * le) := by nlinarith
        _ = _ := by rw [← h.Cr]; ring
    nlinarith
  have h4 : (3 * t : ℝ) < Real.exp (3 / 2 * μ * t * le - 5 / 2 * t) := by
    refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
    have h5 : 27648 * t ≤ μ * t * le := by
      calc (27648 : ℝ) * t ≤ μ * t := by gcongr
        _ ≤ μ * t * le := le_mul_of_one_le_right (by positivity) hle
    nlinarith
  have h5 : Real.exp (3 / 2 * μ * t * le - 5 / 2 * t) ≤ ε ^ (K + B) * Real.exp (-(c * S)) * N := by
    calc _ = Real.exp (-(3 / 2 * μ * t * le)) * Real.exp (-(5 / 2 * t)) *
          Real.exp (3 * μ * t * le) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        have := h.ε_pos
        gcongr
  have h6 : (K : ℝ) ≤ 3 * t := by exact_mod_cast hK
  linarith

theorem p_sub (h : Cst p μ η le r C ε c t) (i : Fin 3) :
    0 < p i ∧ p i * Real.exp (-(1 / μ ^ 2)) ≤ p i - 3 * η / 4 := by
  have hμ := h.μ1
  have hμ2 : 0 < μ ^ 2 := by positivity
  have h1 := h.ηp i
  have h0 : 0 < p i := lt_of_lt_of_le (mul_pos h.η0 hμ2) h1
  refine ⟨h0, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / μ ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 / 4 := by
    rw [hx]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h2 : η ≤ p i * x := by rw [hx, mul_one_div, le_div_iff₀ hμ2]; exact h1
  have h3 : Real.exp (-x) ≤ 1 - 3 / 4 * x := by
    have h4 := Real.add_one_le_exp x
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ h4
    rw [inv_le_comm₀ (by linarith) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  rw [← hx]; nlinarith

theorem Y_ok (h : Cst p μ η le r C ε c t) (i : Fin 3) {b : ℕ} (hb : b ≤ t)
    (hbl : b * le ≤ 110592 * t / μ ^ 2) {m N : ℝ} (hm : 0 < m)
    (hN : (Real.exp (2 ^ 13 * 27 / μ ^ 2) / p i) ^ t * m ≤ N) :
    m ≤ (p i - 3 * η / 4) ^ (t + b) * N := by
  obtain ⟨hp0, hp⟩ := h.p_sub i
  have hμ := h.μ1
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hηp : η ≤ p i := le_trans (le_mul_of_one_le_right h.η0.le (by nlinarith)) (h.ηp i)
  have h1 : Real.exp (-(110592 * t / μ ^ 2)) ≤ p i ^ b := by
    calc _ ≤ Real.exp (-(b * le)) := Real.exp_le_exp.mpr (neg_le_neg hbl)
      _ = η ^ b := by rw [← h.exple, ← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ _ := by gcongr; exact h.η0.le
  have h2 : Real.exp (-(2 * t / μ ^ 2)) ≤ Real.exp (-(1 / μ ^ 2)) ^ (t + b) := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have : ((t + b : ℕ) : ℝ) ≤ 2 * t := by exact_mod_cast (by omega : t + b ≤ 2 * t)
    rw [show (2 * t / μ ^ 2 : ℝ) = 2 * t * (1 / μ ^ 2) by ring, mul_neg]
    refine neg_le_neg (mul_le_mul_of_nonneg_right this (by positivity))
  have h3 : p i ^ t * (Real.exp (-(110592 * t / μ ^ 2)) * Real.exp (-(2 * t / μ ^ 2))) ≤
      (p i - 3 * η / 4) ^ (t + b) := by
    calc _ ≤ p i ^ t * (p i ^ b * Real.exp (-(1 / μ ^ 2)) ^ (t + b)) := by gcongr
      _ = (p i * Real.exp (-(1 / μ ^ 2))) ^ (t + b) := by rw [mul_pow, pow_add]; ring
      _ ≤ _ := by gcongr
  have h4 : 1 ≤ Real.exp (2 ^ 13 * 27 / μ ^ 2) ^ t *
      (Real.exp (-(110592 * t / μ ^ 2)) * Real.exp (-(2 * t / μ ^ 2))) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.one_le_exp ?_
    rw [show (t : ℝ) * (2 ^ 13 * 27 / μ ^ 2) + (-(110592 * t / μ ^ 2) + -(2 * t / μ ^ 2)) =
      110590 * t / μ ^ 2 by ring]
    positivity
  have h5 : 0 ≤ p i - 3 * η / 4 := le_trans (by positivity) hp
  calc m ≤ (Real.exp (2 ^ 13 * 27 / μ ^ 2) ^ t *
      (Real.exp (-(110592 * t / μ ^ 2)) * Real.exp (-(2 * t / μ ^ 2)))) * m :=
        le_mul_of_one_le_left hm.le h4
    _ = p i ^ t * (Real.exp (-(110592 * t / μ ^ 2)) * Real.exp (-(2 * t / μ ^ 2))) *
        ((Real.exp (2 ^ 13 * 27 / μ ^ 2) / p i) ^ t * m) := by
        rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul h3 hN (by positivity) (by positivity)

/-- Bounds on the number of boost steps. -/
theorem b_le (h : Cst p μ η le r C ε c t) {b : ℕ} {w : ℝ}
    (hb : b * Real.log (1 + r ^ 2 / t) ≤ w) (hw : w ≤ 2 * le) :
    b ≤ t ∧ b * le ≤ 110592 * t / μ ^ 2 := by
  have ht : (0 : ℝ) < t := by linarith [h.t1]
  have hr : 0 < r := by linarith [h.r1]
  have hμ := h.μ1
  have hle := h.le1
  have hμ2 : 0 < μ ^ 2 := by positivity
  have h1 := log_ge_half (x := r ^ 2 / t) (by positivity)
    ((div_le_one ht).mpr h.rt |>.trans (by norm_num))
  have h2 : (b : ℝ) * (r ^ 2 / t / 2) ≤ 2 * le :=
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans hb).trans hw
  have h3 : (b : ℝ) * r ^ 2 ≤ 4 * t * le := by
    rw [show (b : ℝ) * (r ^ 2 / t / 2) = b * r ^ 2 / (2 * t) by field_simp,
      div_le_iff₀ (by positivity)] at h2
    linarith
  have h4 : μ ^ 2 * le ^ 2 = 27648 * r ^ 2 := by
    rw [← mul_pow, ← h.Cr, mul_pow, mul_pow, h.C2]; ring
  have h5 : (b : ℝ) * le ≤ 110592 * t / μ ^ 2 := by
    rw [le_div_iff₀ hμ2]
    refine le_of_mul_le_mul_right (a := le) ?_ (by linarith)
    calc (b : ℝ) * le * μ ^ 2 * le = b * (μ ^ 2 * le ^ 2) := by ring
      _ = 27648 * (b * r ^ 2) := by rw [h4]; ring
      _ ≤ 27648 * (4 * t * le) := by gcongr
      _ = _ := by ring
  refine ⟨?_, h5⟩
  have h6 : (b : ℝ) ≤ t := by
    calc (b : ℝ) ≤ b * le := le_mul_of_one_le_right (by positivity) hle
      _ ≤ _ := h5
      _ ≤ t := by 
        rw [div_le_iff₀ hμ2]
        have : (110592 : ℝ) ≤ μ ^ 2 := by nlinarith
        nlinarith
  exact_mod_cast h6

end Cst

theorem cst_exists {p : Fin 3 → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    {q : ℝ} (hq : q = min (p 0) (min (p 1) (p 2)))
    {μ : ℝ} (hμ : 2 ^ 10 * 27 ≤ μ) {t : ℕ} (ht : μ ^ 5 / q ^ 2 ≤ t) :
    ∃ η le r ε c, Cst p μ η le r (4 * (3 : ℝ) ^ (3 / 2 : ℝ)) ε c t ∧
      le = Real.log (μ ^ 2 / q) := by
  have hμ' : (27648 : ℝ) ≤ μ := by linarith
  have hq0 : 0 < q := by rw [hq]; exact lt_min (hp0 0) (lt_min (hp0 1) (hp0 2))
  have hqp : ∀ i, q ≤ p i := by
    intro i; rw [hq]; fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hq1 : q ≤ 1 := (hqp 0).trans (hp1 0)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 4 * (3 : ℝ) ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  have hC2 : C ^ 2 = 432 := by
    rw [hC, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hC0 : 0 < C := by rw [hC]; positivity
  have hC20 : 20 ≤ C := by nlinarith
  have hC21 : C ≤ 21 := by nlinarith
  obtain ⟨z, hz⟩ : ∃ z, z = μ ^ 2 / q := ⟨_, rfl⟩
  have hzμ : μ ^ 2 ≤ z := by rw [hz, le_div_iff₀ hq0]; nlinarith [sq_nonneg μ]
  have hz4 : 4 ≤ z := le_trans (by nlinarith) hzμ
  have hz0 : 0 < z := by linarith
  have hle : 1 ≤ Real.log z := by
    have h4 : Real.log 4 ≤ Real.log z := Real.log_le_log (by norm_num) hz4
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  obtain ⟨r, hr⟩ : ∃ r, r = μ * Real.log z / (8 * C) := ⟨_, rfl⟩
  have hCr : 8 * C * r = μ * Real.log z := by rw [hr]; field_simp
  have hr1 : 100 ≤ r := by
    rw [hr, le_div_iff₀ (by positivity)]; nlinarith
  have hlog : Real.log z ^ 2 ≤ 16 * (μ / q) := by
    have h1 : Real.log z ≤ 4 * √√z := by
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hz0))
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hz0.le] at h2
      linarith
    have h3 : √z ≤ μ / q := by
      refine Real.sqrt_le_left (by positivity) |>.mpr ?_
      rw [hz, div_pow]
      gcongr
      nlinarith
    calc Real.log z ^ 2 ≤ (4 * √√z) ^ 2 := by gcongr
      _ = 16 * √z := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; norm_num
      _ ≤ _ := by gcongr
  have h4 : μ ^ 2 * Real.log z ^ 2 = 27648 * r ^ 2 := by
    rw [← mul_pow, ← hCr, mul_pow, mul_pow, hC2]; ring
  have hrz : r ^ 2 * z ≤ t := by
    refine le_trans ?_ ht
    have h5 : 27648 * (r ^ 2 * z) ≤ 16 * (μ ^ 5 / q ^ 2) := by
      calc _ = μ ^ 2 * Real.log z ^ 2 * z := by rw [h4]; ring
        _ ≤ μ ^ 2 * (16 * (μ / q)) * z := by gcongr
        _ = _ := by rw [hz]; field_simp
    have : 0 ≤ μ ^ 5 / q ^ 2 := by positivity
    linarith
  have hr2 : 0 < r ^ 2 := by positivity
  refine ⟨z⁻¹, Real.log z, r, _, _, ⟨by positivity, ?_, ?_, hp1, hle, ?_, hμ', ?_, hC ▸ hC20,
    hC ▸ hC2, hr1, hC ▸ hCr, ?_, ?_, rfl, rfl⟩, by rw [hz]⟩
  · rw [inv_le_comm₀ hz0 (by norm_num)]; linarith
  · intro i; refine le_trans (le_of_eq ?_) (hqp i)
    rw [hz]; field_simp
  · rw [Real.exp_neg, Real.exp_log hz0]
  · refine le_trans hμ' (le_trans ?_ hrz)
    have : μ ≤ μ ^ 2 := by nlinarith
    nlinarith
  · nlinarith
  · have : 4 * r ^ 2 ≤ 9 * (r ^ 2 * z) * z⁻¹ := by field_simp; norm_num
    exact this.trans (by gcongr)

/-! ### Theorem 4: proofs -/

section
variable {V : Type*}

/-- The state of the algorithm in the proof of Theorem 4. `T i` is the `i`-chain, `d i / |Y i|` is a
lower bound for the density `π_i`, `b i` counts the boost steps with `ℓ = i`, and `w i` is the sum
of `log (1 + λ/t)` over them. -/
structure St (G : Digraph V) (X₀ : Finset V) (Y₀ : Fin 3 → Finset V) (p : Fin 3 → ℝ)
    (η r ε c : ℝ) (t : ℕ) (X : Finset V) (Y : Fin 3 → Finset V) (T : Fin 3 → List V)
    (d b : Fin 3 → ℕ) (w : Fin 3 → ℝ) : Prop where
  X_ne : X.Nonempty
  X_sub : X ⊆ X₀
  Y_sub : ∀ i, Y i ⊆ Y₀ i
  T_len : ∀ i, (T i).length ≤ t
  T_mem : ∀ i, ∀ u ∈ T i, u ∈ X₀
  T_pw : ∀ i, (T i).Pairwise (Rel G i)
  T_X : ∀ i, ∀ u ∈ T i, ∀ y ∈ X, Rel G i u y
  T_Y : ∀ i, ∀ u ∈ T i, ∀ y ∈ Y i, Rel G i u y
  d_pos : ∀ i, 0 < d i
  d_le : ∀ i, ∀ x ∈ X, d i ≤ (nbr G i x (Y i)).card
  dens : ∀ i, η * (1 - 1 / (t : ℝ)) ^ (T i).length * Real.exp (w i) ≤
    (d i : ℝ) / (Y i).card - p i + η
  boost : ∀ i, b i * Real.log (1 + r ^ 2 / t) ≤ w i
  Y_card : ∀ i, (p i - 3 * η / 4) ^ ((T i).length + b i) * (Y₀ i).card ≤ (Y i).card
  X_card : ε ^ (∑ i, (T i).length + ∑ i, b i) * Real.exp (-(c * ∑ i, w i)) * X₀.card -
    (∑ i, (T i).length : ℕ) ≤ X.card

variable {G : Digraph V} {X₀ : Finset V} {Y₀ : Fin 3 → Finset V} {p : Fin 3 → ℝ}
  {μ η le r C ε c : ℝ} {t : ℕ} {X : Finset V} {Y : Fin 3 → Finset V} {T : Fin 3 → List V}
  {d b : Fin 3 → ℕ} {w : Fin 3 → ℝ}

theorem St.bounds (h : Cst p μ η le r C ε c t) (s : St G X₀ Y₀ p η r ε c t X Y T d b w)
    (i : Fin 3) :
    (0 : ℝ) < (Y i).card ∧ (d i : ℝ) / (Y i).card ≤ 1 ∧
    η / 4 ≤ (d i : ℝ) / (Y i).card - p i + η ∧ w i ≤ 2 * le ∧
    b i ≤ t ∧ b i * le ≤ 110592 * t / μ ^ 2 := by
  classical
  obtain ⟨x, hx⟩ := s.X_ne
  have h1 : d i ≤ (Y i).card := (s.d_le i x hx).trans (card_filter_le _ _)
  have h0 : (0 : ℝ) < (Y i).card := by exact_mod_cast (s.d_pos i).trans_le h1
  have h2 : (d i : ℝ) / (Y i).card ≤ 1 := by rw [div_le_one h0]; exact_mod_cast h1
  have ht : (0 : ℝ) < t := by linarith [h.t1]
  have hw0 : 0 ≤ w i := le_trans (mul_nonneg (by positivity)
    (Real.log_nonneg (by have : 0 ≤ r ^ 2 / t := by positivity
                         linarith))) (s.boost i)
  have h3 : η / 4 * Real.exp (w i) ≤ (d i : ℝ) / (Y i).card - p i + η := by
    refine le_trans ?_ (s.dens i)
    have := h.loss (s.T_len i)
    have := h.η0
    gcongr
    nlinarith
  have h4 : η / 4 ≤ (d i : ℝ) / (Y i).card - p i + η :=
    le_trans (le_mul_of_one_le_right (by linarith [h.η0]) (Real.one_le_exp hw0)) h3
  have hηp : η ≤ p i :=
    le_trans (le_mul_of_one_le_right h.η0.le (by nlinarith [h.μ1])) (h.ηp i)
  have h5 : w i ≤ 2 * le := by
    rw [← Real.exp_le_exp]
    have h6 : η / 4 * Real.exp (w i) ≤ 1 := by linarith
    have h7 : η * Real.exp le = 1 := by rw [← h.exple, ← Real.exp_add]; simp
    have h8 : Real.exp (2 * le) = Real.exp le * Real.exp le := by rw [← Real.exp_add]; ring_nf
    have h9 : 4 ≤ Real.exp le := by
      have := h.η1
      have := Real.exp_pos le
      nlinarith
    rw [h8]
    refine le_of_mul_le_mul_left (a := η / 4) (h6.trans ?_) (by linarith [h.η0])
    calc (1 : ℝ) ≤ Real.exp le / 4 := by linarith
      _ = (η * Real.exp le) * (Real.exp le / 4) := by rw [h7, one_mul]
      _ = _ := by ring
  exact ⟨h0, h2, h4, h5, h.b_le (s.boost i) h5⟩

theorem sum_upd {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (j : Fin 3) (a : M) :
    ∑ i, Function.update f j (f j + a) i = ∑ i, f i + a := by
  rw [sum_update_of_mem (mem_univ j), ← add_sum_erase univ f (mem_univ j), sdiff_singleton_eq_erase]
  abel

theorem sum_len (T : Fin 3 → List V) (j : Fin 3) (x : V) :
    ∑ i, (Function.update T j (T j ++ [x]) i).length = ∑ i, (T i).length + 1 := by
  rw [← sum_upd (fun i => (T i).length) j 1]
  refine sum_congr rfl fun i _ => ?_
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

theorem St.step [Fintype V] (hgeo : GeometricLemma)
    (h : Cst p μ η le r (4 * (3 : ℝ) ^ (3 / 2 : ℝ)) ε c t)
    (hX₀ : Real.exp (3 * μ * t * le) ≤ X₀.card)
    (s : St G X₀ Y₀ p η r ε c t X Y T d b w) (hT : ∀ i, (T i).length < t) :
    ∃ X' Y' T' d' b' w', St G X₀ Y₀ p η r ε c t X' Y' T' d' b' w' ∧
      ∑ i, (T' i).length + ∑ i, b' i = ∑ i, (T i).length + ∑ i, b i + 1 := by
  classical
  have ht : (0 : ℝ) < t := by linarith [h.t1]
  have hη := h.η0
  have hB := s.bounds h
  obtain ⟨π, hπ⟩ : ∃ π : Fin 3 → ℝ, ∀ i, π i = (d i : ℝ) / (Y i).card := ⟨_, fun _ => rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin 3 → ℝ, ∀ i, α i = (π i - p i + η) / t := ⟨_, fun _ => rfl⟩
  have hD : ∀ i, η / 4 ≤ π i - p i + η := fun i => by rw [hπ]; exact (hB i).2.2.1
  have hαt : ∀ i, α i * t = π i - p i + η := fun i => by rw [hα]; field_simp
  have hα0 : ∀ i, 0 < α i := fun i => by rw [hα]; exact div_pos (by linarith [hD i]) ht
  have hYne : ∀ i, (Y i).Nonempty := fun i => card_pos.mp (by exact_mod_cast (hB i).1)
  have hd0 : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast s.d_pos i
  obtain ⟨x, hx, l, lam, X', Y', hlam, hX'X, hY', hX'c, hall, hl⟩ :=
    lemma_3_aux hgeo G X Y s.X_ne hYne d s.d_pos s.d_le α hα0
  simp only [← hπ] at hall hl
  have hε := h.ε_pos
  have hC := h.C0
  have hYnew : ∀ i, (p i - 3 * η / 4) ^ ((T i).length + b i + 1) * (Y₀ i).card ≤ (Y' i).card := by
    intro i
    rw [(hY' i).2, pow_succ]
    have h1 : (d i : ℝ) = π i * (Y i).card := by
      rw [hπ, div_mul_cancel₀]; exact (hB i).1.ne'
    have h2 := (h.p_sub i)
    have h3 : 0 ≤ p i - 3 * η / 4 := le_trans (mul_pos h2.1 (Real.exp_pos _)).le h2.2
    calc _ = (p i - 3 * η / 4) * ((p i - 3 * η / 4) ^ ((T i).length + b i) * (Y₀ i).card) := by
          ring
      _ ≤ π i * (Y i).card := mul_le_mul (by linarith [hD i]) (s.Y_card i) (by positivity)
          (by linarith [hD i])
      _ = _ := h1.symm
  by_cases hc : lam ≤ r ^ 2
  · -- ordinary step
    have hpart := card_nbr_sum G X' x
    obtain ⟨j, hj⟩ : ∃ j, X'.card ≤ 3 * (nbr G j x X').card + 1 := by
      by_contra hcon
      push Not at hcon
      have := hcon 0; have := hcon 1; have := hcon 2
      omega
    obtain ⟨X'', hX''⟩ : ∃ X'', X'' = nbr G j x X' := ⟨_, rfl⟩
    rw [← hX''] at hj
    have hX''X' : X'' ⊆ X' := by rw [hX'']; exact filter_subset _ _
    have hX''X := hX''X'.trans hX'X
    have hXrel : ∀ y ∈ X'', Rel G j x y := by
      intro y hy; rw [hX''] at hy; exact (mem_filter.mp hy).2
    have hc1 : ε * X.card - 1 ≤ X''.card := by
      have h1 : 3 * ε * X.card ≤ X'.card := by
        refine le_trans ?_ hX'c
        rw [h.hε]
        have : Real.exp (-(4 * (3 : ℝ) ^ (3 / 2 : ℝ)) * √(r ^ 2 + 1)) ≤
            Real.exp (-(4 * (3 : ℝ) ^ (3 / 2 : ℝ)) * √(lam + 1)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_mul, neg_mul]
          refine neg_le_neg ?_
          gcongr
        calc _ = ((3 : ℝ) ^ 12)⁻¹ * Real.exp (-(4 * (3 : ℝ) ^ (3 / 2 : ℝ)) * √(r ^ 2 + 1)) *
              X.card := by ring
          _ ≤ _ := by gcongr
      have h2 : (X'.card : ℝ) ≤ 3 * X''.card + 1 := by exact_mod_cast hj
      linarith
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(c * ∑ i, w i)) * X₀.card := ⟨_, rfl⟩
    have hε1 : ε ≤ 1 := by
      rw [h.hε, div_le_one (by norm_num)]
      have h1 : Real.exp (-(4 * (3 : ℝ) ^ (3 / 2 : ℝ)) * √(r ^ 2 + 1)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul]
        exact neg_nonpos.mpr (by positivity)
      have h2 : ((3 : ℝ) ^ 12)⁻¹ ≤ 1 := by norm_num
      have := mul_le_mul h2 h1 (Real.exp_pos _).le zero_le_one
      linarith
    have hc2 : ε ^ (∑ i, (T i).length + 1 + ∑ i, b i) * Real.exp (-(c * ∑ i, w i)) * X₀.card -
        (∑ i, (T i).length + 1 : ℕ) ≤ X''.card := by
      refine le_trans ?_ hc1
      have h1 := mul_le_mul_of_nonneg_left s.X_card hε.le
      have h2 : ε * (∑ i, (T i).length : ℕ) ≤ (∑ i, (T i).length : ℕ) :=
        mul_le_of_le_one_left (by positivity) hε1
      rw [show ∑ i, (T i).length + 1 + ∑ i, b i = ∑ i, (T i).length + ∑ i, b i + 1 by ring,
        pow_succ]
      push_cast at h1 h2 ⊢
      linarith
    have hne : X''.Nonempty := by
      rw [← card_pos]
      have h1 := h.X_pos (K := ∑ i, (T i).length + 1) (B := ∑ i, b i) (S := ∑ i, w i)
        (by simp only [Fin.sum_univ_three]; have := hT 0; have := hT 1; have := hT 2; omega)
        (by simp only [Fin.sum_univ_three]
            have := (hB 0).2.2.2.2.1; have := (hB 1).2.2.2.2.1; have := (hB 2).2.2.2.2.1; omega)
        (by simp only [Fin.sum_univ_three]
            have := (hB 0).2.2.2.1; have := (hB 1).2.2.2.1; have := (hB 2).2.2.2.1; linarith)
        hX₀
      exact_mod_cast h1.trans_le hc2
    have hdj : η * (1 - 1 / (t : ℝ)) ^ ((T j).length + 1) * Real.exp (w j) ≤
        (π j - α j) - p j + η := by
      have h1 := s.dens j
      rw [← hπ] at h1
      have h2 : (0 : ℝ) ≤ 1 - 1 / t := by
        rw [sub_nonneg, div_le_one ht]; linarith [h.t1]
      calc _ = (η * (1 - 1 / (t : ℝ)) ^ (T j).length * Real.exp (w j)) * (1 - 1 / t) := by ring
        _ ≤ (π j - p j + η) * (1 - 1 / t) := by gcongr
        _ = _ := by rw [hα]; ring
    have hpos : 0 < π j - α j := by
      have h1 := h.loss (hT j : (T j).length + 1 ≤ t)
      have hw0 : 0 ≤ w j := le_trans (mul_nonneg (by positivity)
        (Real.log_nonneg (by have : 0 ≤ r ^ 2 / t := by positivity
                             linarith))) (s.boost j)
      have h2 : η * (1 / 4) * 1 ≤
          η * (1 - 1 / (t : ℝ)) ^ ((T j).length + 1) * Real.exp (w j) := by
        gcongr
        exact Real.one_le_exp hw0
      have h3 := h.ηp j
      have h4 : η ≤ η * μ ^ 2 := le_mul_of_one_le_right hη.le (by nlinarith [h.μ1])
      linarith
    refine ⟨X'', Function.update Y j (Y' j), Function.update T j (T j ++ [x]),
      Function.update d j ⌈(π j - α j) * d j⌉₊, b, w,
      ⟨hne, hX''X.trans s.X_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, s.boost, ?_, ?_⟩, ?_⟩
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simpa using ((hY' i).1.trans (filter_subset _ _)).trans (s.Y_sub i)
      · simpa [hij] using s.Y_sub i
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simpa using hT i
      · simpa [hij] using s.T_len i
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simp only [Function.update_self, List.mem_append, List.mem_singleton]
        rintro u (hu | rfl)
        · exact s.T_mem i u hu
        · exact s.X_sub hx
      · simpa [hij] using s.T_mem i
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simp only [Function.update_self, List.pairwise_append, List.pairwise_singleton,
          List.mem_singleton]
        exact ⟨s.T_pw i, trivial, fun u hu y hy => hy ▸ s.T_X i u hu x hx⟩
      · simpa [hij] using s.T_pw i
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simp only [Function.update_self, List.mem_append, List.mem_singleton]
        rintro u (hu | rfl) y hy
        · exact s.T_X i u hu y (hX''X hy)
        · exact hXrel y hy
      · simp only [Function.update_of_ne hij]
        exact fun u hu y hy => s.T_X i u hu y (hX''X hy)
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simp only [Function.update_self, List.mem_append, List.mem_singleton]
        rintro u (hu | rfl) y hy
        · exact s.T_Y i u hu y (mem_filter.mp ((hY' i).1 hy)).1
        · exact (mem_filter.mp ((hY' i).1 hy)).2
      · simpa [hij] using s.T_Y i
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simpa using mul_pos hpos (hd0 i)
      · simpa [hij] using s.d_pos i
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simp only [Function.update_self]
        exact fun y hy => Nat.ceil_le.mpr (hall y (hX''X' hy) i)
      · simp only [Function.update_of_ne hij]
        exact fun y hy => s.d_le i y (hX''X hy)
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simp only [Function.update_self, List.length_append, List.length_singleton, (hY' i).2]
        refine hdj.trans ?_
        have : π i - α i ≤ (⌈(π i - α i) * d i⌉₊ : ℝ) / d i := by
          rw [le_div_iff₀ (hd0 i)]; exact Nat.le_ceil _
        linarith
      · simpa [hij] using s.dens i
    · intro i
      rcases eq_or_ne i j with rfl | hij
      · simp only [Function.update_self, List.length_append, List.length_singleton]
        rw [add_right_comm]; exact hYnew i
      · simpa [hij] using s.Y_card i
    · rw [sum_len]; exact hc2
    · rw [sum_len]; ring
  · -- boost step
    push Not at hc
    have hlam0 : 0 < lam := lt_of_le_of_lt (sq_nonneg r) hc
    have hne : X'.Nonempty := by
      rw [← card_pos]
      have h1 : (0 : ℝ) < X.card := by exact_mod_cast s.X_ne.card_pos
      have h2 : (0 : ℝ) < X'.card := lt_of_lt_of_le (by positivity) hX'c
      exact_mod_cast h2
    have hlη : lam * η ≤ 4 * t := by
      obtain ⟨y, hy⟩ := hne
      have h1 := hl y hy
      have h2 : ((nbr G l y (Y' l)).card : ℝ) ≤ d l := by
        rw [← (hY' l).2]; exact_mod_cast card_filter_le _ _
      have h3 : π l + lam * α l ≤ 1 := by
        refine le_of_mul_le_mul_right (a := (d l : ℝ)) ?_ (hd0 l); linarith
      have h4 : 0 ≤ π l := by rw [hπ]; positivity
      have h5 : lam * (α l * t) ≤ 1 * t := by
        rw [← mul_assoc]; gcongr; linarith
      rw [hαt] at h5
      have := mul_le_mul_of_nonneg_left (hD l) hlam0.le
      linarith
    have hsb := h.sqrt_boost hc hlη
    obtain ⟨Lg, hLg⟩ : ∃ Lg, Lg = Real.log (1 + lam / t) := ⟨_, rfl⟩
    rw [← hLg] at hsb
    have hLe : Real.exp Lg = 1 + lam / t := by rw [hLg]; exact Real.exp_log (by positivity)
    have hLr : Real.log (1 + r ^ 2 / t) ≤ Lg := by
      rw [hLg]
      have : 0 ≤ r ^ 2 / t := by positivity
      refine Real.log_le_log (by linarith) ?_
      gcongr
    refine ⟨X', Function.update Y l (Y' l), T,
      Function.update d l ⌈(π l + lam * α l) * d l⌉₊, Function.update b l (b l + 1),
      Function.update w l (w l + Lg),
      ⟨hne, hX'X.trans s.X_sub, ?_, s.T_len, s.T_mem, s.T_pw,
        fun i u hu y hy => s.T_X i u hu y (hX'X hy), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      rcases eq_or_ne i l with rfl | hij
      · simpa using ((hY' i).1.trans (filter_subset _ _)).trans (s.Y_sub i)
      · simpa [hij] using s.Y_sub i
    · intro i
      rcases eq_or_ne i l with rfl | hij
      · simp only [Function.update_self]
        exact fun u hu y hy => s.T_Y i u hu y (mem_filter.mp ((hY' i).1 hy)).1
      · simpa [hij] using s.T_Y i
    · intro i
      rcases eq_or_ne i l with rfl | hij
      · have h4 : 0 ≤ π i := by rw [hπ]; positivity
        simpa using mul_pos (add_pos_of_nonneg_of_pos h4 (mul_pos hlam0 (hα0 i))) (hd0 i)
      · simpa [hij] using s.d_pos i
    · intro i
      rcases eq_or_ne i l with rfl | hij
      · simp only [Function.update_self]
        exact fun y hy => Nat.ceil_le.mpr (hl y hy)
      · simp only [Function.update_of_ne hij]
        exact fun y hy => s.d_le i y (hX'X hy)
    · intro i
      rcases eq_or_ne i l with rfl | hij
      · simp only [Function.update_self, (hY' i).2]
        have h1 := s.dens i
        rw [← hπ] at h1
        have h2 : π i + lam * α i ≤ (⌈(π i + lam * α i) * d i⌉₊ : ℝ) / d i := by
          rw [le_div_iff₀ (hd0 i)]; exact Nat.le_ceil _
        calc _ = (η * (1 - 1 / (t : ℝ)) ^ (T i).length * Real.exp (w i)) * (1 + lam / t) := by
              rw [Real.exp_add, hLe]; ring
          _ ≤ (π i - p i + η) * (1 + lam / t) := by gcongr
          _ = (π i + lam * α i) - p i + η := by rw [hα]; ring
          _ ≤ _ := by linarith
      · simpa [hij] using s.dens i
    · intro i
      rcases eq_or_ne i l with rfl | hij
      · simp only [Function.update_self]
        have := s.boost i
        push_cast; linarith
      · simpa [hij] using s.boost i
    · intro i
      rcases eq_or_ne i l with rfl | hij
      · simp only [Function.update_self]
        rw [← add_assoc]; exact hYnew i
      · simpa [hij] using s.Y_card i
    · rw [sum_upd, sum_upd]
      obtain ⟨F, hF⟩ : ∃ F, F = ((3 : ℝ) ^ 12)⁻¹ *
        Real.exp (-(4 * (3 : ℝ) ^ (3 / 2 : ℝ)) * √(lam + 1)) := ⟨_, rfl⟩
      rw [← hF] at hX'c
      have hF0 : 0 < F := by rw [hF]; positivity
      have hF1 : F ≤ 1 := by
        rw [hF]
        refine (mul_le_mul (by norm_num : ((3 : ℝ) ^ 12)⁻¹ ≤ 1) ?_ (Real.exp_pos _).le
          zero_le_one).trans (one_mul 1).le
        rw [Real.exp_le_one_iff, neg_mul]
        exact neg_nonpos.mpr (by positivity)
      have hF2 : ε * Real.exp (-(c * Lg)) ≤ F := by
        have h1 : ε ≤ ((3 : ℝ) ^ 12)⁻¹ := by
          rw [h.hε, div_le_iff₀ (by norm_num)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine le_trans (Real.exp_le_one_iff.mpr ?_) (by norm_num : (1 : ℝ) ≤ 3)
          rw [neg_mul]; exact neg_nonpos.mpr (by positivity)
        rw [hF]
        refine mul_le_mul h1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        linarith
      have h1 := mul_le_mul_of_nonneg_left s.X_card hF0.le
      have h2 : F * (∑ i, (T i).length : ℕ) ≤ (∑ i, (T i).length : ℕ) :=
        mul_le_of_le_one_left (by positivity) hF1
      have h3 : ε ^ (∑ i, (T i).length + (∑ i, b i + 1)) * Real.exp (-(c * (∑ i, w i + Lg))) *
          X₀.card ≤ F * (ε ^ (∑ i, (T i).length + ∑ i, b i) * Real.exp (-(c * ∑ i, w i)) *
          X₀.card) := by
        calc _ = (ε * Real.exp (-(c * Lg))) * (ε ^ (∑ i, (T i).length + ∑ i, b i) *
              Real.exp (-(c * ∑ i, w i)) * X₀.card) := by
              rw [← add_assoc, pow_succ, mul_add, neg_add, Real.exp_add]; ring
          _ ≤ _ := by gcongr
      linarith
    · rw [sum_upd]; ring

theorem theorem_4_aux (hgeo : GeometricLemma) [Fintype V] (G : Digraph V) (_hG : Oriented G)
    (X : Finset V) (Y : Fin 3 → Finset V) (hX : X.Nonempty) (hY : ∀ i, (Y i).Nonempty)
    (p : Fin 3 → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (q : ℝ) (hq : q = min (p 0) (min (p 1) (p 2)))
    (hdeg : ∀ x ∈ X, ∀ i, p i * (Y i).card ≤ (nbr G i x (Y i)).card)
    (μ : ℝ) (hμ : 2 ^ 10 * 27 ≤ μ) (t : ℕ) (ht : μ ^ 5 / q ^ 2 ≤ t)
    (m : Fin 3 → ℝ) (hm : ∀ i, 0 < m i)
    (hXcard : (μ ^ 2 / q) ^ (3 * μ * t) ≤ (X.card : ℝ))
    (hYcard : ∀ i, (Real.exp (2 ^ 13 * 27 / μ ^ 2) / p i) ^ t * m i ≤ (Y i).card) :
    ∃ (i : Fin 3) (x : Fin t → V) (M : Finset V),
      (∀ u, x u ∈ X) ∧ M ⊆ Y i ∧ (∀ u v, u < v → Rel G i (x u) (x v)) ∧
      (∀ u, ∀ y ∈ M, Rel G i (x u) y) ∧ m i ≤ M.card := by
  obtain ⟨η, le, r, ε, c, h, hle⟩ := cst_exists hp0 hp1 hq hμ ht
  have hq0 : 0 < q := by rw [hq]; exact lt_min (hp0 0) (lt_min (hp0 1) (hp0 2))
  have hX₀ : Real.exp (3 * μ * t * le) ≤ X.card := by
    refine le_trans (le_of_eq ?_) hXcard
    have : 0 < μ := by linarith
    rw [Real.rpow_def_of_pos (by positivity), hle, mul_comm]
  by_contra hcon
  have main : ∀ n : ℕ, ∃ X' Y' T d b w, St G X Y p η r ε c t X' Y' T d b w ∧
      ∑ i, (T i).length + ∑ i, b i = n := by
    intro n
    induction n with
    | zero =>
      have hYc : ∀ i, (0 : ℝ) < (Y i).card := fun i => by exact_mod_cast (hY i).card_pos
      refine ⟨X, Y, fun _ => [], fun i => ⌈p i * (Y i).card⌉₊, 0, 0,
        ⟨hX, Subset.rfl, fun _ => Subset.rfl, by simp, by simp, by simp, by simp, by simp,
          fun i => by simpa using mul_pos (hp0 i) (hYc i),
          fun i x hx => Nat.ceil_le.mpr (hdeg x hx i), fun i => ?_, by simp, by simp, by simp⟩,
        by simp⟩
      have : p i ≤ (⌈p i * (Y i).card⌉₊ : ℝ) / (Y i).card := by
        rw [le_div_iff₀ (hYc i)]; exact Nat.le_ceil _
      simpa using this
    | succ n ih =>
      obtain ⟨X', Y', T, d, b, w, s, hn⟩ := ih
      by_cases hT : ∀ i, (T i).length < t
      · obtain ⟨X₂, Y₂, T₂, d₂, b₂, w₂, s₂, h₂⟩ := s.step hgeo h hX₀ hT
        exact ⟨X₂, Y₂, T₂, d₂, b₂, w₂, s₂, by rw [h₂, hn]⟩
      · push Not at hT
        obtain ⟨i, hi⟩ := hT
        have hi : (T i).length = t := le_antisymm (s.T_len i) hi
        refine absurd ⟨i, fun u => (T i).get (u.cast hi.symm), Y' i, fun u => ?_, s.Y_sub i,
          fun u v huv => ?_, fun u y hy => ?_, ?_⟩ hcon
        · exact s.T_mem i _ (List.get_mem _ _)
        · exact List.pairwise_iff_get.mp (s.T_pw i) _ _ (by simpa using huv)
        · exact s.T_Y i _ (List.get_mem _ _) y hy
        · have h1 := s.Y_card i
          rw [hi] at h1
          exact (h.Y_ok i (s.bounds h i).2.2.2.2.1 (s.bounds h i).2.2.2.2.2 (hm i)
            (hYcard i)).trans h1
  obtain ⟨X', Y', T, d, b, w, s, hn⟩ := main (6 * t + 1)
  have h1 := fun i => s.T_len i
  have h2 := fun i => (s.bounds h i).2.2.2.2.1
  simp only [Fin.sum_univ_three] at hn
  have := h1 0; have := h1 1; have := h1 2
  have := h2 0; have := h2 1; have := h2 2
  omega

end

/-! ### Section 5: proofs -/

section
variable {V : Type*}

theorem dens_const (ρ : ℝ) (i : Fin 3) (t : ℕ) :
    ρ ^ cntA (fun _ : Fin t => i) * ((1 - ρ) / 2) ^ cntB (fun _ : Fin t => i) = dens ρ i ^ t := by
  fin_cases i <;> simp [cntA, cntB, dens]

theorem cntA_const_zero (t : ℕ) : cntA (fun _ : Fin t => (0 : Fin 3)) = t := by simp [cntA]

theorem cntA_const_ne {i : Fin 3} (hi : i ≠ 0) (t : ℕ) : cntA (fun _ : Fin t => i) = 0 := by
  simp [cntA, hi]

theorem mu_sq {θ : ℝ} (hθ : 0 < θ) :
    (2 ^ 36 / θ ^ 4) ^ 2 / (θ / 4) = 2 ^ 74 * (1 / θ) ^ 9 := by
  have h : (2 : ℝ) ^ 74 = (2 ^ 36) ^ 2 * 4 := by norm_num
  rw [h]; field_simp

theorem size_X {θ τ μ s q : ℝ} {t : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hτ : τ = θ ^ 6 / 2 ^ 50) (hμ : μ = 2 ^ 36 / θ ^ 4) (hs0 : 0 < s) (hτ0 : 0 < τ) (hμ0 : 0 < μ)
    (hq0 : 0 < q) (hqθ : θ / 4 ≤ q) (ht2 : (t : ℝ) ≤ 2 * (τ * s)) (ht0 : (0 : ℝ) < t) :
    Real.log (μ ^ 2 / q) * (3 * μ * t) ≤ θ * s / 2 := by
  have h2 : Real.log (μ ^ 2 / q) ≤ 74 * Real.log 2 + 9 * (1 / θ) := by
    calc Real.log (μ ^ 2 / q) ≤ Real.log (μ ^ 2 / (θ / 4)) := by gcongr
      _ = Real.log (2 ^ 74 * (1 / θ) ^ 9) := by rw [hμ, mu_sq hθ0]
      _ = 74 * Real.log 2 + 9 * Real.log (1 / θ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          norm_num
      _ ≤ _ := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / θ)
          linarith
  have h3 : μ * τ = θ ^ 2 / 2 ^ 14 := by rw [hμ, hτ]; field_simp
  have h5 : 0 ≤ 74 * Real.log 2 + 9 * (1 / θ) := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have h7 : 3 * μ * t ≤ 6 * (θ ^ 2 / 2 ^ 14) * s := by
    rw [← h3]
    calc 3 * μ * t ≤ 3 * μ * (2 * (τ * s)) := by gcongr
      _ = _ := by ring
  calc _ ≤ (74 * Real.log 2 + 9 * (1 / θ)) * (3 * μ * t) := by gcongr
    _ ≤ (74 * Real.log 2 + 9 * (1 / θ)) * (6 * (θ ^ 2 / 2 ^ 14) * s) := by gcongr
    _ = (74 * Real.log 2 * θ + 9) * (6 / 2 ^ 14) * (θ * s) := by field_simp
    _ ≤ (1 / 2) * (θ * s) := by
        gcongr
        have := Real.log_two_lt_d9
        have h8 : Real.log 2 * θ ≤ 1 * (1 / 2) := by gcongr; linarith
        linarith
    _ = _ := by ring

theorem dev_neg {θ ρ s t j A a' : ℝ} (hθ0 : 0 < θ) (hρ1 : θ ≤ 1 - ρ)
    (ht0 : 0 ≤ t) (hj0 : 0 ≤ j) (ha' : 0 ≤ a') (hjt : j ≤ θ * t / 2)
    (hA : ρ * s = a' + (t + A)) : (θ * t / 2) ^ 2 ≤ (A - ρ * (s - j - t)) ^ 2 := by
  have h12 : A - ρ * (s - j - t) = -((1 - ρ) * t + a' - ρ * j) := by linarith
  have hρt : θ * t ≤ (1 - ρ) * t := by gcongr
  have hρj : ρ * j ≤ 1 * j := by gcongr; linarith
  rw [h12, neg_sq]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem dev_pos {θ ρ s t j A a' : ℝ} (hθ0 : 0 < θ) (hρ0 : θ ≤ ρ)
    (ht0 : 0 ≤ t) (hj0 : 0 ≤ j) (ha' : a' ≤ j) (hjt : j ≤ θ * t / 2)
    (hA : ρ * s = a' + (0 + A)) : (θ * t / 2) ^ 2 ≤ (A - ρ * (s - j - t)) ^ 2 := by
  have h12 : A - ρ * (s - j - t) = ρ * t + ρ * j - a' := by linarith
  have hρt : θ * t ≤ ρ * t := by gcongr
  have hρj : 0 ≤ ρ * j := mul_nonneg (by linarith) hj0
  rw [h12]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem final_num {θ τ ε δ κ s : ℝ} {t : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hτ : τ = θ ^ 6 / 2 ^ 50) (hε : ε = θ ^ 3 * τ / 64) (hδ : δ = θ ^ 16 / 2 ^ 110)
    (hτ0 : 0 < τ) (hs0 : 0 < s) (ht0 : (0 : ℝ) < t) (ht1 : τ * s ≤ t)
    (hκ : κ ≤ θ ^ 2 * τ / 8)
    (hfin : -(2 * δ * s) + t * (-(8 * ε / θ) + -κ) < -(θ ^ 2 * t ^ 2 / (2 * s))) : False := by
  have e1 : 8 * ε / θ = θ ^ 2 * τ / 8 := by rw [hε]; field_simp; norm_num
  have e2 : θ ^ 2 * τ * t / 2 ≤ θ ^ 2 * t ^ 2 / (2 * s) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : θ ^ 2 * t * (τ * s) ≤ θ ^ 2 * t * t := by gcongr
    linarith
  have e3 : t * κ ≤ t * (θ ^ 2 * τ / 8) := by gcongr
  have e4 : 2 * δ * s ≤ θ ^ 2 * τ * t / 512 := by
    have h11 : 2 * δ = θ ^ 4 * τ ^ 2 / 512 := by rw [hδ, hτ]; ring
    have h12 : θ ^ 4 ≤ θ ^ 2 := pow_le_pow_of_le_one hθ0.le (by linarith) (by norm_num)
    rw [h11]
    calc _ = θ ^ 4 * τ * (τ * s) / 512 := by ring
      _ ≤ _ := by gcongr
  have e5 : 0 < θ ^ 2 * τ * t := by positivity
  rw [e1] at hfin
  linarith

theorem kappa_eq {θ τ μ : ℝ} (hθ0 : 0 < θ) (hτ : τ = θ ^ 6 / 2 ^ 50) (hμ : μ = 2 ^ 36 / θ ^ 4) :
    2 ^ 13 * 27 / μ ^ 2 = θ ^ 2 * τ * (27 / 512) := by
  rw [hμ, hτ]; field_simp; norm_num

theorem dens_loss {θ ε D : ℝ} (hθ0 : 0 < θ) (hε0 : 0 < ε) (hε1 : ε ≤ θ / 16) (h12 : θ / 2 ≤ D) :
    D * Real.exp (-(8 * ε / θ)) ≤ D - 2 * ε := by
  obtain ⟨z, hz⟩ : ∃ z, z = 4 * ε / θ := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : z ≤ 1 / 2 := by rw [hz, div_le_iff₀ hθ0]; linarith
  have hz2 : z * θ = 4 * ε := by rw [hz]; field_simp
  have h11 : Real.exp (-(8 * ε / θ)) ≤ 1 - z := by
    rw [show 8 * ε / θ = 2 * z by rw [hz]; ring, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ (Real.add_one_le_exp (2 * z))
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have h13 : 0 < D := by linarith
  calc _ ≤ D * (1 - z) := by gcongr
    _ ≤ _ := by nlinarith

theorem fin_chain {n Q w D P κ r W M Lr E₀ E₁ z : ℝ} {t : ℕ} (hn : 0 < n) (hw : 0 < w)
    (hr : 0 < r) (hD : 0 < D) (hW : 0 < W) (h1 : E₀ ≤ n * Q) (h2 : Q = w * D ^ t * r)
    (h3 : D * Real.exp (-z) ≤ P) (h4 : w * n ≤ W) (h5 : (P * Real.exp (-κ)) ^ t * W ≤ M)
    (h6 : M < Lr) (h7 : Lr * r ≤ E₁) : E₀ * Real.exp (t * (-z + -κ)) < E₁ := by
  have hP : 0 < P := lt_of_lt_of_le (by positivity) h3
  calc _ ≤ n * Q * Real.exp (t * (-z + -κ)) := by gcongr
    _ = (D * Real.exp (-z) * Real.exp (-κ)) ^ t * (w * n) * r := by
        rw [Real.exp_natCast_mul, Real.exp_add, h2]; ring
    _ ≤ (P * Real.exp (-κ)) ^ t * W * r := by gcongr
    _ ≤ M * r := by gcongr
    _ < Lr * r := by gcongr
    _ ≤ _ := h7

/-- Section 5 for a fixed graph. The hypotheses `hs1`, …, `hs4` are the conditions "`s` large". -/
theorem section_5_core (hgeo : GeometricLemma) [Fintype V] [Nonempty V] (G : Digraph V)
    (hG : Oriented G) {θ τ ε μ δ s : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hτ : τ = θ ^ 6 / 2 ^ 50) (hε : ε = θ ^ 3 * τ / 64) (hμ : μ = 2 ^ 36 / θ ^ 4)
    (hδ : δ = θ ^ 16 / 2 ^ 110) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : s = a + b)
    (hθa : θ * s ≤ a) (hθb : θ * s ≤ b)
    (hs1 : s + 1 ≤ Real.exp (δ * s)) (hs2 : 1 ≤ ε * Real.exp (θ * s / 2))
    (hs3 : μ ^ 5 / (θ / 4) ^ 2 ≤ τ * s) (hs4 : 1 ≤ τ * s)
    (hN : Real.exp (-δ * s) * L a b ≤ Fintype.card V)
    (hα : ¬ IndepIn G univ (a + 1)) (htt : ¬ TTIn G univ (b + 1)) : False := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hs0 : 0 < s := by rw [hs]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = a / (a + b) := ⟨_, rfl⟩
  have hρs : ρ * s = a := by rw [hρ, hs]; field_simp
  have hρs' : (1 - ρ) * s = b := by rw [sub_mul, hρs, hs]; ring
  have hρ0 : θ ≤ ρ := le_of_mul_le_mul_right (by rw [hρs]; exact hθa) hs0
  have hρ1 : θ ≤ 1 - ρ := le_of_mul_le_mul_right (by rw [hρs']; exact hθb) hs0
  have h0 : 0 < ρ := by linarith
  have h1 : ρ < 1 := by linarith
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hτ1 : τ ≤ θ / 1000 := by
    rw [hτ]
    have : θ ^ 6 ≤ θ := pow_le_of_le_one hθ0.le (by linarith) (by norm_num)
    linarith
  have hε1 : ε ≤ θ / 16 := by
    have h2 : θ ^ 3 ≤ 1 := pow_le_one₀ hθ0.le (by linarith)
    have : θ ^ 3 * τ ≤ 1 * τ := by gcongr
    rw [hε]; linarith
  have hδτ : 8 * δ = ε * (θ * τ / 2) := by rw [hδ, hε, hτ]; ring
  have hδ1 : δ ≤ θ / 1000 := by
    have : ε * (θ * τ / 2) ≤ 1 * (1 * τ / 2) := by gcongr <;> linarith
    linarith
  obtain ⟨j, x, c, W, hW, hxx, hxW, hWc, hreg, h4⟩ :=
    lemma_4_aux G hG a b ha hb hρ hε0 (by linarith) hα htt
  obtain ⟨pb, hpb⟩ : ∃ pb : ℝ, pb = (1 - ρ) / 2 := ⟨_, rfl⟩
  have hpb0 : θ / 2 ≤ pb := by rw [hpb]; linarith
  have hpbp : 0 < pb := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card V := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hlow := lemma_2_lower_aux a b ha hb hρ
  rw [← hpb, ← hs] at hlow
  rw [← hpb] at hWc h4
  rw [← hn] at hN hWc h4
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ρ ^ a * pb ^ b := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  rw [← hQ] at hlow h4
  have hnQ : Real.exp (-(2 * δ * s)) ≤ n * Q := by
    have h2 : 1 ≤ Real.exp (δ * s) * (L a b * Q) := hlow.trans (by gcongr)
    calc Real.exp (-(2 * δ * s)) = Real.exp (-(2 * δ * s)) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-(2 * δ * s)) * (Real.exp (δ * s) * (L a b * Q)) := by gcongr
      _ = (Real.exp (-δ * s) * L a b) * Q := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr
  -- (5)
  have hj : (j : ℝ) ≤ θ * τ * s / 2 := by
    have h2 : Real.exp (ε / 4) ≤ 1 + ε / 2 := by
      rw [← Real.exp_log (by linarith : 0 < 1 + ε / 2)]
      refine Real.exp_le_exp.mpr ?_
      have := Cst.log_ge_half (x := ε / 2) (by linarith) (by linarith)
      linarith
    have h3 : Real.exp (j * (ε / 4) - 2 * δ * s) < Real.exp 0 := by
      rw [Real.exp_zero]
      refine lt_of_le_of_lt ?_ h4
      calc _ = Real.exp (ε / 4) ^ j * Real.exp (-(2 * δ * s)) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
        _ ≤ (1 + ε / 2) ^ j * (n * Q) := by gcongr
        _ = _ := by ring
    have h5 := Real.exp_lt_exp.mp h3
    refine le_of_mul_le_mul_left (a := ε) ?_ hε0
    have : ε * (θ * τ * s / 2) = 8 * δ * s := by rw [hδτ]; ring
    linarith
  have hWc' : ρ ^ cntA c * pb ^ cntB c * n ≤ W.card := by
    refine le_trans ?_ hWc
    have : 1 ≤ (1 + ε / 2) ^ j := one_le_pow₀ (by linarith)
    calc _ = 1 * (ρ ^ cntA c * pb ^ cntB c) * n := by ring
      _ ≤ _ := by gcongr
  -- (6)
  have h6 : Real.exp (θ * s / 2) ≤ W.card := by
    refine le_trans ?_ hWc'
    have h2 : Real.exp (-(τ * s)) ≤ ρ ^ cntA c * pb ^ cntB c := by
      have h3 : (θ / 2) ^ j ≤ ρ ^ cntA c * pb ^ cntB c := by
        nth_rewrite 1 [← cntA_add_cntB c]
        rw [pow_add]; gcongr; linarith
      refine le_trans ?_ h3
      rw [← Real.exp_log (by positivity : 0 < θ / 2), ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have h5 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 / θ)
      have h7 : Real.log (θ / 2) = - Real.log (2 / θ) := by rw [← Real.log_inv, inv_div]
      rw [h7, mul_neg]
      refine neg_le_neg ?_
      calc (j : ℝ) * Real.log (2 / θ) ≤ j * (2 / θ) := by gcongr; linarith
        _ ≤ θ * τ * s / 2 * (2 / θ) := by gcongr
        _ = _ := by field_simp
    have h3 : Q ≤ Real.exp (-(θ * s * Real.log 2)) := by
      calc Q ≤ 1 * (1 / 2) ^ b := by
            rw [hQ]
            exact mul_le_mul (pow_le_one₀ h0.le h1.le)
              (pow_le_pow_left₀ hpbp.le (by rw [hpb]; linarith) b) (by positivity) zero_le_one
        _ = Real.exp (-(b * Real.log 2)) := by
            rw [one_mul, one_div, inv_pow, Real.exp_neg, Real.exp_natCast_mul,
              Real.exp_log (by norm_num)]
        _ ≤ _ := by
            refine Real.exp_le_exp.mpr (neg_le_neg ?_)
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
            gcongr
    have h5 : Real.exp (θ * s * Real.log 2 - 2 * δ * s) ≤ n := by
      have h7 : Real.exp (-(2 * δ * s)) ≤ n * Real.exp (-(θ * s * Real.log 2)) :=
        hnQ.trans (by gcongr)
      calc _ = Real.exp (-(2 * δ * s)) * Real.exp (θ * s * Real.log 2) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ n * Real.exp (-(θ * s * Real.log 2)) * Real.exp (θ * s * Real.log 2) := by gcongr
        _ = n := by rw [mul_assoc, ← Real.exp_add]; simp
    calc _ ≤ Real.exp (-(τ * s)) * Real.exp (θ * s * Real.log 2 - 2 * δ * s) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have h7 := Real.log_two_gt_d9
          have h8 : θ * s * 0.69 ≤ θ * s * Real.log 2 := by gcongr; linarith
          have h9 : τ * s ≤ θ / 1000 * s := by gcongr
          have h10 : δ * s ≤ θ / 1000 * s := by gcongr
          have : 0 < θ * s := by positivity
          linarith
      _ ≤ _ := by gcongr
  have hWpos : (0 : ℝ) < W.card := lt_of_lt_of_le (Real.exp_pos _) h6
  have hεW : 1 ≤ ε * W.card := hs2.trans (by gcongr)
  -- the densities
  have hdθ : ∀ i, θ / 2 ≤ dens ρ i := by
    intro i; fin_cases i <;> simp [dens] <;> linarith
  have hd1 : ∀ i, dens ρ i ≤ 1 := fun i => (dens_nonneg h0 h1 i).2
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ, ∀ i, p i = dens ρ i - 2 * ε := ⟨_, fun _ => rfl⟩
  have hpθ : ∀ i, θ / 4 ≤ p i := fun i => by rw [hp]; linarith [hdθ i]
  have hp0 : ∀ i, 0 < p i := fun i => by linarith [hpθ i]
  obtain ⟨q, hq⟩ : ∃ q, q = min (p 0) (min (p 1) (p 2)) := ⟨_, rfl⟩
  have hqθ : θ / 4 ≤ q := by rw [hq]; exact le_min (hpθ 0) (le_min (hpθ 1) (hpθ 2))
  have hq0 : 0 < q := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈τ * s⌉₊ := ⟨_, rfl⟩
  have ht1 : τ * s ≤ t := by rw [ht]; exact Nat.le_ceil _
  have ht2 : (t : ℝ) ≤ 2 * (τ * s) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ τ * s)
    rw [ht]; linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hκ : 2 ^ 13 * 27 / μ ^ 2 ≤ θ ^ 2 * τ / 8 := by
    rw [kappa_eq hθ0 hτ hμ]
    have : 0 < θ ^ 2 * τ := by positivity
    linarith
  obtain ⟨κ, hκ'⟩ : ∃ κ, κ = 2 ^ 13 * 27 / μ ^ 2 := ⟨_, rfl⟩
  have hXc : (μ ^ 2 / q) ^ (3 * μ * t) ≤ (W.card : ℝ) := by
    refine le_trans ?_ h6
    rw [Real.rpow_def_of_pos (by positivity)]
    refine Real.exp_le_exp.mpr ?_
    exact size_X hθ0 hθ1 hτ hμ hs0 hτ0 hμ0 hq0 hqθ ht2 ht0
  obtain ⟨i, y, M, hyW, hMW, hyy, hyM, hMc⟩ := theorem_4_aux hgeo G hG W (fun _ => W) hW
    (fun _ => hW) p hp0 (fun i => by rw [hp]; linarith [hd1 i]) q hq
    (fun w hw i => by
      refine le_trans ?_ (hreg w hw i)
      rw [hp]; linarith)
    μ (by
      rw [hμ, le_div_iff₀ (by positivity)]
      have : θ ^ 4 ≤ 1 := pow_le_one₀ hθ0.le (by linarith)
      linarith) t
    (by refine le_trans ?_ (hs3.trans ht1); gcongr)
    (fun i => (p i * Real.exp (-κ)) ^ t * W.card)
    (fun i => by have := hp0 i; positivity) hXc
    (fun i => by
      have := hp0 i
      refine le_of_eq ?_
      rw [← mul_assoc, ← mul_pow, ← hκ']
      have : Real.exp κ / p i * (p i * Real.exp (-κ)) = 1 := by
        rw [Real.exp_neg]; field_simp
      rw [this, one_pow, one_mul])
  have hMne : M.Nonempty := by
    rw [← card_pos]
    have := hp0 i
    have h2 : (0 : ℝ) < M.card := lt_of_lt_of_le (by positivity) hMc
    exact_mod_cast h2
  obtain ⟨A₁, B₁, hA₁, hB₁, -, -, h7, h8⟩ :=
    residual G hG x c W univ (fun _ => mem_univ _) (subset_univ _) hxx hxW hW hα htt
  obtain ⟨A, B, hA, hB, hA0, hB0, h9, h10⟩ :=
    residual G hG y (fun _ => i) M W hyW hMW hyy hyM hMne h7 h8
  have hML : (M.card : ℝ) < L A B := by exact_mod_cast card_lt_L G hG h9 h10
  have hup := lemma_2_upper_aux h0 h1 A B (by omega)
  rw [← hpb] at hup
  have hcc : (cntA c : ℝ) + cntB c = j := by exact_mod_cast cntA_add_cntB c
  have hct : (cntA (fun _ : Fin t => i) : ℝ) + cntB (fun _ : Fin t => i) = t := by
    exact_mod_cast cntA_add_cntB (fun _ : Fin t => i)
  have hAr : (a : ℝ) = cntA c + (cntA (fun _ : Fin t => i) + A) := by
    exact_mod_cast (hA ▸ hA₁)
  have hBr : (b : ℝ) = cntB c + (cntB (fun _ : Fin t => i) + B) := by
    exact_mod_cast (hB ▸ hB₁)
  have hAB0 : (0 : ℝ) < A + B := by
    have : (1 : ℝ) ≤ A := by exact_mod_cast hA0
    positivity
  have hABs : (A : ℝ) + B = s - j - t := by rw [hs]; linarith
  have hjt : (j : ℝ) ≤ θ * t / 2 := by
    refine hj.trans ?_
    rw [mul_assoc]; gcongr
  have hcA : (0 : ℝ) ≤ cntA c := by positivity
  have hcB : (0 : ℝ) ≤ cntB c := by positivity
  have hD : (θ * t / 2) ^ 2 ≤ (A - ρ * (A + B)) ^ 2 := by
    rw [hABs]
    by_cases hi : i = 0
    · subst hi
      rw [cntA_const_zero] at hAr
      exact dev_neg hθ0 hρ1 ht0.le (by positivity) hcA hjt (by rw [hρs]; linarith)
    · rw [cntA_const_ne hi] at hAr
      push_cast at hAr
      exact dev_pos (a' := cntA c) hθ0 hρ0 ht0.le (by positivity) (by linarith) hjt (by rw [hρs]; linarith)
  have hexp : Real.exp (-2 * (A - ρ * (A + B)) ^ 2 / (A + B)) ≤
      Real.exp (-(θ ^ 2 * t ^ 2 / (2 * s))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_mul, neg_div]
    refine neg_le_neg ?_
    have h11 : (A : ℝ) + B ≤ s := by
      have : (0 : ℝ) ≤ j := by positivity
      linarith
    calc θ ^ 2 * t ^ 2 / (2 * s) = 2 * (θ * t / 2) ^ 2 / s := by field_simp
      _ ≤ _ := by gcongr
  have hpi : dens ρ i * Real.exp (-(8 * ε / θ)) ≤ p i := by
    rw [hp]; exact dens_loss hθ0 hε0 hε1 (hdθ i)
  have hQs : Q = (ρ ^ cntA c * pb ^ cntB c) * dens ρ i ^ t * (ρ ^ A * pb ^ B) := by
    have h11 : a = cntA c + (cntA (fun _ : Fin t => i) + A) := hA ▸ hA₁
    have h12 : b = cntB c + (cntB (fun _ : Fin t => i) + B) := hB ▸ hB₁
    rw [hQ, ← dens_const, ← hpb]
    nth_rewrite 1 [h11, h12]
    simp only [pow_add]; ring
  have hdi : 0 < dens ρ i := by linarith [hdθ i]
  have hpi0 := hp0 i
  have hfin : Real.exp (-(2 * δ * s)) * Real.exp (t * (-(8 * ε / θ) + -κ)) <
      Real.exp (-(θ ^ 2 * t ^ 2 / (2 * s))) := by
    exact fin_chain hn0 (by positivity) (by positivity) hdi hWpos hnQ hQs hpi hWc' hMc hML
      (hup.trans hexp)
  rw [← Real.exp_add, Real.exp_lt_exp] at hfin
  exact final_num hθ0 hθ1 hτ hε hδ hτ0 hs0 ht0 ht1 (hκ' ▸ hκ) hfin

theorem section_5_aux (hgeo : GeometricLemma) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ∃ s₀ : ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → s₀ ≤ a + b → θ * (a + b) ≤ min (a : ℝ) b →
      ∀ N : ℕ, Real.exp (-(θ ^ 16 / 2 ^ 110) * (a + b)) * L a b ≤ N →
        ∀ G : Digraph (Fin N), Oriented G →
          IndepIn G univ (a + 1) ∨ TTIn G univ (b + 1) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = θ ^ 6 / 2 ^ 50 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = θ ^ 3 * τ / 64 := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 2 ^ 36 / θ ^ 4 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = θ ^ 16 / 2 ^ 110 := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have ev : ∀ x : ℝ, ∀ᶠ n : ℕ in atTop, x ≤ n := fun x =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp ((ev (2 / δ ^ 2)).and ((ev (2 / (θ * ε))).and
    ((ev (μ ^ 5 / (θ / 4) ^ 2 / τ)).and (ev (1 / τ)))))
  refine ⟨s₀, fun a b ha hb hs hm N hN G hG => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hs₀ (a + b) hs
  obtain ⟨s, hs'⟩ : ∃ s : ℝ, s = a + b := ⟨_, rfl⟩
  push_cast at g1 g2 g3 g4
  rw [← hs'] at g1 g2 g3 g4 hm hN
  rw [← hδ] at hN
  have hsp : 0 < s := by
    rw [hs']; exact_mod_cast (by omega : 0 < a + b)
  have hN0 : 0 < N := by
    have hL : (0 : ℝ) < L a b := by
      exact_mod_cast Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))
    have : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
    exact_mod_cast this
  have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  by_contra hcon
  push Not at hcon
  refine section_5_core hgeo G hG hθ0 hθ1 hτ hε hμ hδ a b ha hb hs'
    (hm.trans (min_le_left _ _)) (hm.trans (min_le_right _ _)) ?_ ?_ ?_ ?_ (by simpa using hN)
    hcon.1 hcon.2
  · refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ δ * s))
    rw [div_le_iff₀ (by positivity)] at g1
    have h1 : 2 * s ≤ (δ * s) ^ 2 := by
      calc 2 * s ≤ s * δ ^ 2 * s := by gcongr
        _ = _ := by ring
    have : 0 ≤ δ * s := by positivity
    linarith
  · rw [div_le_iff₀ (by positivity)] at g2
    have h1 := Real.add_one_le_exp (θ * s / 2)
    calc (1 : ℝ) ≤ ε * (θ * s / 2) := by linarith
      _ ≤ _ := by gcongr; linarith
  · rw [div_le_iff₀ hτ0] at g3; linarith
  · rw [div_le_iff₀ hτ0] at g4; linarith

end

/-! ## The statements of the informal proof -/

section Statements

variable {V : Type*}

/-- Section 1: it suffices to treat oriented graphs. -/
theorem arrows_of_oriented {N n m : ℕ}
    (h : ∀ G : Digraph (Fin N), Oriented G → IndepIn G univ n ∨ TTIn G univ m) :
    Arrows N n m :=
  arrows_of_oriented_aux h

/-- Section 2, Lemma 0 (merging), independent sets. -/
theorem lemma_0_indep (G : Digraph V) (hG : Oriented G) {j : ℕ} (x : Fin j → V)
    (c : Fin j → Fin 3) (M W : Finset V) (hxW : ∀ u, x u ∈ W) (hMW : M ⊆ W)
    (hx : ∀ u v, u < v → Rel G (c u) (x u) (x v)) (hM : ∀ u, ∀ y ∈ M, Rel G (c u) (x u) y)
    {n : ℕ} (h : IndepIn G M n) : IndepIn G W (cntA c + n) :=
  lemma_0_indep_aux G hG x c M W hxW hMW hx hM h

/-- Section 2, Lemma 0 (merging), transitive tournaments. -/
theorem lemma_0_tt (G : Digraph V) (hG : Oriented G) {j : ℕ} (x : Fin j → V)
    (c : Fin j → Fin 3) (M W : Finset V) (hxW : ∀ u, x u ∈ W) (hMW : M ⊆ W)
    (hx : ∀ u v, u < v → Rel G (c u) (x u) (x v)) (hM : ∀ u, ∀ y ∈ M, Rel G (c u) (x u) y)
    {m : ℕ} (h : TTIn G M m) : TTIn G W (cntB c + m) :=
  lemma_0_tt_aux G hG x c M W hxW hMW hx hM h

/-- Section 2, Lemma 2, upper bound (Hoeffding). -/
theorem lemma_2_upper {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (A B : ℕ) (hAB : 1 ≤ A + B) :
    (L A B : ℝ) * (ρ ^ A * ((1 - ρ) / 2) ^ B) ≤
      Real.exp (-2 * (A - ρ * (A + B)) ^ 2 / (A + B)) :=
  lemma_2_upper_aux h0 h1 A B hAB

/-- Section 2, Lemma 2, lower bound (the mode of the binomial distribution). -/
theorem lemma_2_lower (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {ρ : ℝ} (hρ : ρ = a / (a + b)) :
    1 ≤ ((a : ℝ) + b + 1) * ((L a b : ℝ) * (ρ ^ a * ((1 - ρ) / 2) ^ b)) :=
  lemma_2_lower_aux a b ha hb hρ

/-- Section 3, Lemma 3. Here `d i = π_i |Y_i|`, `β = 3^(-12)` and `C = 4 · 3^(3/2)`. -/
theorem lemma_3 (hgeo : GeometricLemma) [Fintype V] (G : Digraph V)
    (X : Finset V) (Y : Fin 3 → Finset V) (hX : X.Nonempty) (hY : ∀ i, (Y i).Nonempty)
    (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (hdeg : ∀ i, ∀ x ∈ X, d i ≤ (nbr G i x (Y i)).card)
    (α : Fin 3 → ℝ) (hα : ∀ i, 0 < α i) :
    ∃ x ∈ X, ∃ (l : Fin 3) (lam : ℝ) (X' : Finset V) (Y' : Fin 3 → Finset V),
      -1 ≤ lam ∧ X' ⊆ X ∧ (∀ i, Y' i ⊆ nbr G i x (Y i) ∧ (Y' i).card = d i) ∧
      ((3 : ℝ) ^ 12)⁻¹ * Real.exp (-(4 * (3 : ℝ) ^ (3 / 2 : ℝ)) * √(lam + 1)) * X.card
        ≤ X'.card ∧
      (∀ y ∈ X', ∀ i, ((d i : ℝ) / (Y i).card - α i) * d i ≤ (nbr G i y (Y' i)).card) ∧
      (∀ y ∈ X', ((d l : ℝ) / (Y l).card + lam * α l) * d l ≤ (nbr G l y (Y' l)).card) :=
  lemma_3_aux hgeo G X Y hX hY d hd hdeg α hα

/-- Section 3, Theorem 4 (the book theorem for three relations). The chain lies in `X` and the
pages lie in `Y_i`, as the algorithm gives; Section 5 uses this. -/
theorem theorem_4 (hgeo : GeometricLemma) [Fintype V] (G : Digraph V) (hG : Oriented G)
    (X : Finset V) (Y : Fin 3 → Finset V) (hX : X.Nonempty) (hY : ∀ i, (Y i).Nonempty)
    (p : Fin 3 → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (q : ℝ) (hq : q = min (p 0) (min (p 1) (p 2)))
    (hdeg : ∀ x ∈ X, ∀ i, p i * (Y i).card ≤ (nbr G i x (Y i)).card)
    (μ : ℝ) (hμ : 2 ^ 10 * 27 ≤ μ) (t : ℕ) (ht : μ ^ 5 / q ^ 2 ≤ t)
    (m : Fin 3 → ℝ) (hm : ∀ i, 0 < m i)
    (hXcard : (μ ^ 2 / q) ^ (3 * μ * t) ≤ (X.card : ℝ))
    (hYcard : ∀ i, (Real.exp (2 ^ 13 * 27 / μ ^ 2) / p i) ^ t * m i ≤ (Y i).card) :
    ∃ (i : Fin 3) (x : Fin t → V) (M : Finset V),
      (∀ u, x u ∈ X) ∧ M ⊆ Y i ∧ (∀ u v, u < v → Rel G i (x u) (x v)) ∧
      (∀ u, ∀ y ∈ M, Rel G i (x u) y) ∧ m i ≤ M.card :=
  theorem_4_aux hgeo G hG X Y hX hY p hp0 hp1 q hq hdeg μ hμ t ht m hm hXcard hYcard

/-- Section 4, Lemma 4 (a regular subset). -/
theorem lemma_4 [Fintype V] [Nonempty V] (G : Digraph V) (hG : Oriented G)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {ρ : ℝ} (hρ : ρ = a / (a + b))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hα : ¬ IndepIn G univ (a + 1)) (htt : ¬ TTIn G univ (b + 1)) :
    ∃ (j : ℕ) (x : Fin j → V) (c : Fin j → Fin 3) (W : Finset V), W.Nonempty ∧
      (∀ u v, u < v → Rel G (c u) (x u) (x v)) ∧ (∀ u, ∀ y ∈ W, Rel G (c u) (x u) y) ∧
      (1 + ε / 2) ^ j * (ρ ^ cntA c * ((1 - ρ) / 2) ^ cntB c) * Fintype.card V ≤ W.card ∧
      (∀ w ∈ W, ∀ i, (dens ρ i - ε) * W.card - 1 ≤ (nbr G i w W).card) ∧
      (1 + ε / 2) ^ j * Fintype.card V * (ρ ^ a * ((1 - ρ) / 2) ^ b) < 1 :=
  lemma_4_aux G hG a b ha hb hρ hε0 hε1 hα htt

end Statements

/-! ## Theorem 1 and the main theorem -/

/-- Section 5: the statement proved there, for every integer `N ≥ e^(-δ s) L(a,b)` and every
oriented graph on `N` vertices. -/
theorem section_5 (hgeo : GeometricLemma) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ∃ s₀ : ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → s₀ ≤ a + b → θ * (a + b) ≤ min (a : ℝ) b →
      ∀ N : ℕ, Real.exp (-(θ ^ 16 / 2 ^ 110) * (a + b)) * L a b ≤ N →
        ∀ G : Digraph (Fin N), Oriented G →
          IndepIn G univ (a + 1) ∨ TTIn G univ (b + 1) :=
  section_5_aux hgeo θ hθ0 hθ1

/-- **Theorem 1** (conditional on `GeometricLemma`). For every `θ ∈ (0, 1/2]` there is `s₀(θ)` such
that for all integers `a, b ≥ 1` with `s = a + b ≥ s₀(θ)` and `min(a,b) ≥ θ s`,
`k(a+1, b+1) ≤ ⌈e^(-δ s) · 2^b · C(a+b, a)⌉`, where `δ = 2^(-110) θ^16`. -/
theorem theorem_1 (hgeo : GeometricLemma) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ∃ s₀ : ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → s₀ ≤ a + b → θ * (a + b) ≤ min (a : ℝ) b →
      k (a + 1) (b + 1) ≤
        ⌈Real.exp (-(θ ^ 16 / 2 ^ 110) * (a + b)) * (2 ^ b * ((a + b).choose a : ℝ))⌉₊ := by
  obtain ⟨s₀, h⟩ := section_5 hgeo θ hθ0 hθ1
  refine ⟨s₀, fun a b ha hb hs hm => k_le (arrows_of_oriented (h a b ha hb hs hm _ ?_))⟩
  have hL : (L a b : ℝ) = 2 ^ b * ((a + b).choose a : ℝ) := by
    rw [L, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hL]
  exact Nat.le_ceil _

/-- **Erdős problem 112, diagonal upper bound** (Corollary 2, conditional on `GeometricLemma`).
There is an absolute constant `c > 0` such that `k(n,n) ≤ (8 - c)^n` for all sufficiently
large `n`. -/
theorem erdos_112 (hgeo : GeometricLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (k n n : ℝ) ≤ (8 - c) ^ n := by
  obtain ⟨s₀, h⟩ := theorem_1 hgeo (1 / 2) (by norm_num) le_rfl
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (1 / 2 : ℝ) ^ 16 / 2 ^ 110 := ⟨_, rfl⟩
  rw [← hδ] at h
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 / 4 := by rw [hδ]; norm_num
  have he1 : Real.exp (-(2 * δ)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have he2 : 1 / 2 ≤ Real.exp (-(2 * δ)) := by
    have := Real.add_one_le_exp (-(2 * δ)); linarith
  refine ⟨8 - 8 * Real.exp (-(2 * δ)), by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (s₀ + 2)] with n hn
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  have hk := h b b (by omega) (by omega) (by omega) (by rw [min_self]; linarith)
  have hC : (2 : ℝ) ^ b * ((b + b).choose b : ℝ) ≤ 8 ^ b := by
    have h1 : (b + b).choose b ≤ 4 ^ b := by
      have := Nat.choose_le_two_pow (b + b) b
      rwa [show 2 ^ (b + b) = 4 ^ b by rw [← two_mul, pow_mul]; norm_num] at this
    calc (2 : ℝ) ^ b * ((b + b).choose b : ℝ) ≤ 2 ^ b * 4 ^ b := by
          gcongr; exact_mod_cast h1
      _ = 8 ^ b := by rw [← mul_pow]; norm_num
  set r : ℝ := 8 * Real.exp (-(2 * δ)) with hr
  have hr2 : 2 ≤ r := by linarith
  have hrb : 1 ≤ r ^ b := one_le_pow₀ (by linarith)
  have hexp : Real.exp (-δ * (b + b)) * (2 ^ b * ((b + b).choose b : ℝ)) ≤ r ^ b := by
    calc _ ≤ Real.exp (-δ * (b + b)) * 8 ^ b := by gcongr
      _ = r ^ b := by
        rw [hr, mul_pow, ← Real.exp_natCast_mul, mul_comm]; congr 2; ring
  have hceil := (Nat.ceil_lt_add_one
    (show 0 ≤ Real.exp (-δ * (b + b)) * (2 ^ b * ((b + b).choose b : ℝ)) by positivity)).le
  calc (k (b + 1) (b + 1) : ℝ) ≤ _ := Nat.cast_le.mpr hk
    _ ≤ r ^ b + 1 := by linarith
    _ ≤ r ^ b * r := by nlinarith
    _ = (8 - (8 - r)) ^ (b + 1) := by rw [pow_succ]; congr 1 <;> ring

end Erdos112
