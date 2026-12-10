module

public import Silmaril.Logic.Lem.Sugar.Adapter.Standard
public import Silmaril.Logic.Lem.Datatype.Adapter.Policy
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
import Silmaril.Proofs.Logic.Lem.Sugar.Adapter.Composition

/-! # Higher expression rules with declared types and pattern matching -/

public section
namespace Silmaril.Logic.Lem.Sugar.Adapter.Governed
open Core Elaboration
variable {t : Surface.Target} {p : Profile}

theorem datatypes (P : Datatype.Adapter.Prepared) : Governed p (P.rules t) :=
  Proofs.datatypes P

theorem patterns (P : Pattern.Linker.Profile) (D : TypeModel) :
    Governed p (Pattern.Linker.rulesWith P t D) :=
  Proofs.patterns P D

/-- The combined file policy admits no other interpretation of a
comprehension, quantifier, set literal or do block. -/
theorem withPatterns (P : Datatype.Adapter.Prepared) (pat : Pattern.Linker.Profile)
    (h : Sets.Realizes P.types) :
    Governed p (((P.rules t).union (Pattern.Linker.rulesWith pat t P.types) rfl).union
      (standardRules t h p) rfl) :=
  ((datatypes P).union (patterns pat P.types) rfl).union .self rfl

end Silmaril.Logic.Lem.Sugar.Adapter.Governed
