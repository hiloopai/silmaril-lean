module

public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.BytesAssignment

open Lists (State Outcome Error)
open Lists.Iteration (Flow)
open Lowering (denoteExpr)

/-- The three prefix faults and the reached immutable-byte refusal of an
ordinary indexed assignment. Successful mutable stores are outside this judgment. -/
inductive Stops (program : Program) (available : List DeclarationId) (initial : State)
    (receiver subscript rhs : Lowering.Expr) : Outcome Flow → Prop where
  | rhsError {error : Error} {reached : State} :
      denoteExpr program available rhs initial = .error error reached →
      Stops program available initial receiver subscript rhs (.error error reached)
  | receiverError {value : Lists.Value} {afterRhs reached : State} {error : Error} :
      denoteExpr program available rhs initial = .ok value afterRhs →
      denoteExpr program available receiver afterRhs = .error error reached →
      Stops program available initial receiver subscript rhs (.error error reached)
  | indexError {value target : Lists.Value} {afterRhs afterReceiver reached : State} {error : Error} :
      denoteExpr program available rhs initial = .ok value afterRhs →
      denoteExpr program available receiver afterRhs = .ok target afterReceiver →
      denoteExpr program available subscript afterReceiver = .error error reached →
      Stops program available initial receiver subscript rhs (.error error reached)
  | immutable {value index : Lists.Value} {payload : Array UInt8} {afterRhs afterReceiver reached : State} :
      denoteExpr program available rhs initial = .ok value afterRhs →
      denoteExpr program available receiver afterRhs = .ok (.bytes payload) afterReceiver →
      denoteExpr program available subscript afterReceiver = .ok index reached →
      Stops program available initial receiver subscript rhs (.error .bytesAssignmentTarget reached)

end Silmaril.Languages.Starlark.Functions.BytesAssignment
