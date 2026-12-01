module

public import Silmaril.Semantics.TrackA.Interaction.Defs

/-! Typed call boundaries for function inventories. Signatures and contracts
are independent of the body language and the semantics that runs the bodies. -/

@[expose] public section
namespace Silmaril.Semantics.FunctionBag.Operations

open TrackA.Interaction (Signature)

abbrev Returns (sig : Signature.{0, 0}) (State : Type) (Observe : sig.Request → Type) :=
  (request : sig.Request) → State → sig.Response request → State → List (Observe request) → Prop

/-- A declarative contract separates the caller's obligation from the allowed
return. Its state may be a logical model of an implementation's state. -/
structure Contract (sig : Signature.{0, 0}) (State : Type) (Observe : sig.Request → Type) where
  admits : sig.Request → State → Prop
  post : Returns sig State Observe

/-- The runner supplies returns of a particular bag in a particular execution
environment. The receipt type can retain the bag's typed import calls. -/
abbrev Runner (sig : Signature.{0, 0}) (State : Type) (Observe : sig.Request → Type) (Call : Type) :=
  (request : sig.Request) → State → sig.Response request → State →
    List (Observe request) → List Call → Prop

variable {sig : Signature.{0, 0}} {State Call : Type} {Observe : sig.Request → Type}

def Contract.allows (spec : Contract sig State Observe) : Returns sig State Observe :=
  fun q before reply after events => spec.admits q before ∧ spec.post q before reply after events

/-- Project the public return, retaining its observations and hiding the
internal call receipts. Import proofs can use the original runner. -/
def Runner.project (run : Runner sig State Observe Call) : Returns sig State Observe :=
  fun q before reply after events => ∃ calls, run q before reply after events calls

/-- Local adequacy at a shared state boundary. Projects with different concrete
and logical state representations first transport their runner to this boundary. -/
structure Runner.Satisfies (run : Runner sig State Observe Call) (spec : Contract sig State Observe) : Prop where
  sound : ∀ {q before reply after events calls}, spec.admits q before →
    run q before reply after events calls → spec.post q before reply after events
  total : ∀ {q before}, spec.admits q before → ∃ reply after events calls,
    run q before reply after events calls

/-- A completed import call. Its reply and observations are typed by the
request. Local action proofs can inspect the import's entry and return states. -/
structure Receipt (sig : Signature.{0, 0}) (State : Type) (Observe : sig.Request → Type) where
  request : sig.Request
  before : State
  reply : sig.Response request
  after : State
  events : List (Observe request)

def Receipt.Valid (spec : Contract sig State Observe) (call : Receipt sig State Observe) : Prop :=
  spec.allows call.request call.before call.reply call.after call.events

/-- Check import obligations on the original receipts, before projecting the
call to its public return. Receipt coverage comes from the runner semantics. -/
def Runner.RespectsImports {imports : Signature.{0, 0}} {World : Type}
    {ImportObserve : imports.Request → Type}
    (run : Runner sig State Observe (Receipt imports World ImportObserve))
    (admits : sig.Request → State → Prop) (spec : Contract imports World ImportObserve) : Prop :=
  ∀ {q before reply after events calls}, admits q before → run q before reply after events calls →
    ∀ receipt ∈ calls, receipt.Valid spec

end Silmaril.Semantics.FunctionBag.Operations
