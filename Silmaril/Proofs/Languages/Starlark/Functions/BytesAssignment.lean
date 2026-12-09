module

public import Silmaril.Languages.Starlark.Functions.BytesAssignment.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.BytesAssignment

open Silmaril.Languages.Starlark.Lists (State Outcome Error)
open Silmaril.Languages.Starlark.Lists.Iteration (Flow)
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Lowering (denoteExpr exec_setIndexExpr_iff_denoteExpr)
open Silmaril.Languages.Starlark.Functions.BytesAssignment (Stops)
open Silmaril.Languages.Starlark.Functions.Comprehensions

theorem exec_of_stops {program : Program} {available : List DeclarationId} {initial : State}
    {receiver subscript rhs : Lowering.Expr} {out : Outcome Flow}
    (ran : Stops program available initial receiver subscript rhs out) :
    Exec program available initial (.setIndexExpr receiver subscript rhs) out := by
  apply (exec_setIndexExpr_iff_denoteExpr ..).mpr
  cases ran with
  | rhsError h => rw [h]; rfl
  | receiverError h g => simp only [h, Outcome.resume, g]
  | indexError h g k => simp only [h, Outcome.resume, g, k]
  | immutable h g k => simp only [h, Outcome.resume, g, k]; rfl

theorem reached_exact (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (initial afterRhs afterReceiver reached : State)
    (value index : Silmaril.Languages.Starlark.Lists.Value) (payload : Array UInt8)
    (right : denoteBody program available (rhs.compile directStages (argumentSlot 0)) initial = .ok .next afterRhs)
    (target : denoteBody program available (receiver.compile directStages (argumentSlot 1)) afterRhs = .ok .next afterReceiver)
    (key : denoteBody program available (subscript.compile directStages (argumentSlot 2)) afterReceiver = .ok .next reached)
    (savedRhs : reached.bindingValue (argumentSlot 0) = .ok value)
    (savedReceiver : reached.bindingValue (argumentSlot 1) = .ok (.bytes payload))
    (savedIndex : reached.bindingValue (argumentSlot 2) = .ok index) :
    Exec program available initial (setIndexCode receiver subscript rhs directStages)
      (.error .bytesAssignmentTarget (restoreCaller initial reached)) := by
  have last : Exec program available reached
      (.setIndexExpr (.atom (readSaved (argumentSlot 1))) (.atom (readSaved (argumentSlot 2)))
        (.atom (readSaved (argumentSlot 0)))) (.error .bytesAssignmentTarget reached) := by
    apply exec_of_stops (.immutable (value := value) (index := index) (payload := payload)
      (afterRhs := reached) (afterReceiver := reached) ?_ ?_ ?_)
    all_goals simp [denoteExpr, Lowering.denoteExprWith, Silmaril.Languages.Starlark.Lists.denote,
      readSaved, State.read, savedRhs, savedReceiver, savedIndex]
  have wrote := (exec_iff_denoteBody ..).mp last
  apply (exec_setIndex_iff_denoteOrder ..).mpr
  dsimp only
  rw [right]
  simp only [Outcome.resume, target, key, wrote]
  rfl

end Silmaril.Proofs.Languages.Starlark.Functions.BytesAssignment
