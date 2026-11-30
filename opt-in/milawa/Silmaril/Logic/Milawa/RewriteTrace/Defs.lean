module

public import Silmaril.Logic.Milawa.Defs

public section

namespace Silmaril.Milawa

/-- The logical fields of the source rewrite aggregate. The decoder validates
its name, type, and each hypothesis's force mode, limit flag and limit. -/
structure RewriteRule where
  hyps : List Term
  equiv : String
  lhs : Term
  rhs : Term
  restrictions : List Term
  critical : List Term

structure RewriteTrace where
  disjunct : Option Formula
  rule : RewriteRule
  sigma : Substitution

end Silmaril.Milawa
