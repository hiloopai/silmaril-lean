module

public import Silmaril.Logic.Lem.ToHOL.Thms
public import Silmaril.Logic.Lem.Recursion.Lowering.Thms

/-! # Recursive clause equations in the induced HOL sequent institution -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL.Recursive

open Core Recursion

variable {n k : Nat} {F : Fragment} {S : Signature n k}

/-- Each clause gets its own layout. The induced family uses one interpretation
for the whole group and all the other assumptions. -/
def equations (g : Group F S) : Set (family.Assertion (target F S)) :=
  {e | ∃ (i : Fin k) (c : Clause F S (S.dom i) (S.cod i)),
    c ∈ (g.rules i).clauses ∧ e = equation (c.lhs i) c.body.lower}

/-- Include an old assertion through the recursive symbols and the extra
copy of the primitives used in the generated tests and patterns. -/
def old (S : Signature n k) (p : Sentence F) : family.Assertion (target F S) :=
  sentence ((p.map Hom.left).map Hom.left)

theorem holds_old (N : Interpretation (target F S)) (p : Sentence F) :
    family.holds N (old S p) ↔ p.holds ((N.reduct Hom.left).reduct Hom.left) := by
  rw [old, sat_iff, Sentence.holds_map, Sentence.holds_map]

end Silmaril.Logic.Lem.ToHOL.Recursive
