module

public import Silmaril.Languages.Starlark.Functions.Lowering.Frame.Defs
public import Silmaril.Languages.Starlark.Functions.Operational.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Lowering

open Lists (State Outcome)

/-- The call-free atoms may refer to any non-scratch binding. -/
inductive AtomSafe : {α : Type} → Lists.Code α → Prop where
  | scalar (value : Starlark.Value) : AtomSafe (.scalar value)
  | builtin (id : Lists.Builtin) : AtomSafe (.builtin id)
  | string (text : String) : AtomSafe (.string text)
  | bytes (payload : Array UInt8) : AtomSafe (.bytes payload)
  | predeclared (value : Starlark.Value) : AtomSafe (.read (.predeclared value))
  | bound {name : Binding} : ¬ Scratch 0 name → AtomSafe (.read (.bound name))
  | list {values : Lists.Code (List Lists.Value)} : AtomSafe values → AtomSafe (.list values)
  | tuple {values : Lists.Code (List Lists.Value)} : AtomSafe values → AtomSafe (.tuple values)
  | dict {entries : Lists.Code (List Lists.Entry)} : AtomSafe entries → AtomSafe (.dict entries)
  | noEntries : AtomSafe .noEntries
  | entry {entries : Lists.Code (List Lists.Entry)} {key value : Lists.Expr} :
      AtomSafe entries → AtomSafe key → AtomSafe value → AtomSafe (.entry entries key value)
  | empty : AtomSafe .empty
  | cons {head : Lists.Expr} {tail : Lists.Code (List Lists.Value)} :
      AtomSafe head → AtomSafe tail → AtomSafe (.cons head tail)
  | index {receiver index : Lists.Expr} :
      AtomSafe receiver → AtomSafe index → AtomSafe (.index receiver index)
  | slice {operands : Lists.Code (List Lists.Value)} : AtomSafe operands → AtomSafe (.slice operands)
  | compare {op : Lists.ComparisonOp} {left right : Lists.Expr} :
      AtomSafe left → AtomSafe right → AtomSafe (.compare op left right)
  | scalarOp {op : Lists.ScalarOp} {operands : Lists.Code (List Lists.Value)} :
      AtomSafe operands → AtomSafe (.scalarOp op operands)
  | append {receiver value : Lists.Expr} :
      AtomSafe receiver → AtomSafe value → AtomSafe (.append receiver value)

abbrev coreClosureRuns (program : Program) (available : List DeclarationId) : ClosureRuns available :=
  fun plan state out => Exec program (withoutDeclaration available plan.id) state plan.body out

abbrev Dispatches (program : Program) (available : List DeclarationId) :=
  DispatchesWith program available (coreClosureRuns program available)

abbrev Applies (program : Program) (available : List DeclarationId) :=
  AppliesWith program available (coreClosureRuns program available)

abbrev Admitted := AdmittedWith AtomSafe

abbrev Evaluates (program : Program) (available : List DeclarationId) :=
  EvaluatesWith program available (coreClosureRuns program available) AtomSafe

abbrev EvaluatesMany (program : Program) (available : List DeclarationId) :=
  EvaluatesManyWith program available (coreClosureRuns program available) AtomSafe

namespace Dispatches
export DispatchesUsing (reject builtin returned failed)
end Dispatches

namespace Applies
export AppliesWith (expansionError expanded)
end Applies

namespace Admitted
export AdmittedWith (atom list tuple dict index slice scalarOp call branch logical compare)
end Admitted

namespace Evaluates
export EvaluatesWith (atom list tuple dict index indexReceiverError slice scalarOp call callError branch branchError
  logical shortCircuit logicalError compare compareLeftError rec)
end Evaluates

namespace EvaluatesMany
export EvaluatesManyWith (empty cons headError tailError rec)
end EvaluatesMany

end Silmaril.Languages.Starlark.Functions.Lowering
