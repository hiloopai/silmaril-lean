module

public import Mathlib.Basic.Rel
public import Silmaril.Elf.Corpus.SqliteLeaves.Defs

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling

/-- A proposed source IR body and named contract for the rounding function.
Both are compared against one target function object. -/
structure RoundupSource where
  expr : RoundupExpr
  request : RuleRequest

/-- The complete decoded body projects to the proposed register expression. -/
def bodyMatch : SetRel RoundupSource FunctionObject :=
  {p | liftRoundup p.2 = some p.1.expr}

/-- The existing checker accepts the proposed contract for this function object.
This also enforces its ABI, relocation and approved byte-template checks. -/
def contractMatch : SetRel RoundupSource FunctionObject :=
  {p | check p.2 p.1.request = some .memRoundup}

instance (s : RoundupSource) (f : FunctionObject) : Decidable ((s, f) ∈ bodyMatch) :=
  inferInstanceAs (Decidable (liftRoundup f = some s.expr))

instance (s : RoundupSource) (f : FunctionObject) : Decidable ((s, f) ∈ contractMatch) :=
  inferInstanceAs (Decidable (check f s.request = some .memRoundup))

end Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling
