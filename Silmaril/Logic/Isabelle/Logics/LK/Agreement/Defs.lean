module

public import Silmaril.Logic.Isabelle.Logics.LK.Defs

/-! # The closed propositional fragment of native first-order natural deduction -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK.Agreement

open Institution.Examples
abbrev Sentence := UFOL.Sentence LK0.signature

def atom (i : ℕ) : Sentence := .rel i Fin.elim0

/-- The closed Boolean basis of UFOL. Arities other than zero, equations and
quantifiers are outside this particular proof comparison. -/
inductive Propositional : Sentence → Prop where
  | atom (i) : Propositional (atom i)
  | tt : Propositional .tt
  | not {p} : Propositional p → Propositional (.not p)
  | and {p q} : Propositional p → Propositional q → Propositional (.and p q)

abbrev ND := Consequence.FirstOrder.ND.treeDerives LK0.signature

def translated (g : List Sentence) (p : Sentence) : Judgment :=
  LK0.Native.judgment ⟨0, g, p⟩

end Silmaril.Logic.Isabelle.Logics.LK.Agreement
