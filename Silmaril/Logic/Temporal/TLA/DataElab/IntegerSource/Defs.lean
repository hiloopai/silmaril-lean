module

public import Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs

/-! An opt-in integer interpretation of the pinned Naturals and Integers signatures. -/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.IntegerSource

open Resolution Tagged Data.Tagged

universe u

def revision : String := "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"

def naturalsId : ModuleId := "tlaplus/" ++ revision ++ "/integer-signatures/Naturals"
def integersId : ModuleId := "tlaplus/" ++ revision ++ "/integer-signatures/Integers"

/-- Members in original source unit order. Integers re-exports Naturals
through EXTENDS, which preserves the originating declaration identities. -/
def members : List (ModuleId × List (Name × NumericPrimitive)) :=
  [(naturalsId,
      [(.ident "Nat", .naturals), (.symbol .infix "+", .add),
       (.symbol .infix "-", .sub), (.symbol .infix "*", .mul),
       (.symbol .infix "^", .pow), (.symbol .infix "<", .lt),
       (.symbol .infix ">", .gt), (.symbol .infix "\\leq", .le),
       (.symbol .infix "\\geq", .ge), (.symbol .infix "%", .modulo),
       (.symbol .infix "\\div", .quotient), (.symbol .infix "..", .interval)]),
    (integersId, [(.ident "Int", .integers), (.symbol .prefix "-.", .intNeg)])]

/-- Link these reserved IDs only to the signatures attested against the
pinned standard-module sources. The tool stub bodies supply no equations. -/
def inputs : Registry :=
  members.map fun (id, operators) =>
    let (name, imports) := if id = naturalsId then ("Naturals", [])
      else ("Integers", [("Naturals", naturalsId)])
    (id, .signature name imports (operators.map fun (op, interpretation) =>
      .operator op (List.replicate interpretation.arity .expression)))

def operatorAt : BindingId → Option NumericPrimitive
  | .declared ⟨id, [.member index]⟩ => do
    let operators ← members.lookup id
    return (← operators[index]?).2
  | _ => none

def signature : ExternalSignature := numericSignature operatorAt

/-- All operands contribute to the result level. Use the summaries only for
the attested members present in this registry. -/
def levels (registry : CheckedRegistry) : Levels.ExternalLevels :=
  members.flatMap fun (id, operators) =>
    operators.zipIdx.filterMap fun ((_, op), index) =>
      let binding := BindingId.declared ⟨id, [.member index]⟩
      if (registry.findBinding binding).isSome then
        some (binding, ⟨.constant, List.replicate op.arity ⟨.action, true⟩⟩)
      else none

/-- Check levels and lower a nullary definition in the same signature registry. -/
def lowerState (registry : CheckedRegistry) (maxDepth : Nat) (id : BindingId) :
    Except Endpoints.Diagnostic (CheckedExpr signature) :=
  Endpoints.lowerState registry (levels registry) signature maxDepth id

noncomputable def external (policy : Policy.{u}) :
    ExternalInterpretation Value.{u} signature :=
  policy.external operatorAt

end Silmaril.Logic.Temporal.TLA.DataElab.IntegerSource
