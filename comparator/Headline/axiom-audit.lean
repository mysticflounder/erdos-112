import Headline.Solution

/-
One `#print axioms` line for each theorem in config.json. Every report must be a subset of
{propext, Classical.choice, Quot.sound}. The hypothesis `GeometricLemma` of `erdos_112` and
`theorem_1` is not an axiom, so it does not appear in this output.

Run: lake env lean comparator/Headline/axiom-audit.lean
-/

#print axioms Headline.erdos_112
#print axioms Headline.theorem_1
#print axioms Headline.arrows_k
