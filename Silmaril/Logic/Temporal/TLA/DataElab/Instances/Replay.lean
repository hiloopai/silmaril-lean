module

public import Silmaril.Logic.Temporal.TLA.Resolution.Defs

/-! Prepare a first-order instance invocation in its captured host frame. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Instances.Replay

open Resolution

public section

/-- Substitutions for one instantiation of a module. -/
abbrev Frame (Value : Type) := List (BindingId × Value)

inductive DiagnosticKind where
  | missingBinding (id : BindingId)
  | invalidArity (id : BindingId)
  deriving DecidableEq, Repr

structure Diagnostic where
  site : Site
  kind : DiagnosticKind
  deriving DecidableEq, Repr

structure Invocation (Value : Type) where
  home : Binding
  frame : Frame Value
  arguments : List Value

/-- Interpret all replacements in the incoming host frame with the instance
formals. Only the finished substitutions enter the child frame. -/
def prepare {Value : Type} {m : Type → Type} [Monad m]
    (registry : CheckedRegistry) (site : Site) (plan : InstancePlan) (member : InstanceMember)
    (args : List Value) (fail : {α : Type} → Diagnostic → m α)
    (visit : Frame Value → Site → Surface.Expr → m Value)
    (invoke : Frame Value → Site → Binding → m Value)
    (capture : Site → Binding → Value) :
    m (Invocation Value) := do
  let some home := registry.findBinding member.home
    | fail ⟨site, .missingBinding member.home⟩
  unless args.length = plan.parameters.length + home.slots.length do
    fail ⟨site, .invalidArity member.id⟩
  let formals := plan.parameters.zip (args.take plan.parameters.length)
  let find (origin : Site) (id : BindingId) : m Binding :=
    match registry.findBinding id with
    | some binding => pure binding
    | none => fail ⟨origin, .missingBinding id⟩
  let frame ← plan.substitutions.mapM fun (id, replacement) => do
    let value ← match replacement with
      | .expression rhsSite body => visit formals rhsSite body
      | .binding replacementId => do
        invoke formals plan.site (← find plan.site replacementId)
      | .operatorBinding rhsSite replacementId => do
        pure (capture rhsSite (← find rhsSite replacementId))
    return (id, value)
  return ⟨home, frame, args.drop plan.parameters.length⟩

end

end Silmaril.Logic.Temporal.TLA.DataElab.Instances.Replay
