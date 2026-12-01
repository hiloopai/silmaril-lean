module

public import Silmaril.Machine.DriverBag.Defs
public import Silmaril.Machine.CBackend.Lir.Bag.Defs

/-! Validation interface for a particular installation of an existing Lir bag. -/

@[expose] public section

namespace Silmaril.Machine.DriverBag

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Exports : Signature.{0, 0}} {Method R Hook State Event : Type}

/-- Per-build encoding and interpretation of actual Lir receipts and returns.
The observation relation can account for both each receipt in order and
additional effects visible in the initial and final memory. -/
structure LirInterface (Exports : Signature.{0, 0}) (Method Hook State Event : Type) where
  method : Exports.Request → Method
  args : Exports.Request → List Lir.Word
  represents : Lir.Memory → State → Prop
  observes : (q : Exports.Request) → Lir.Memory → List (Lir.Receipt Hook) → List Lir.Word →
    Lir.Memory → List Event → Exports.Response q → Prop

/-- Obligations for lowering or validating a chosen high-level behavior into
real Lir. The progress premise demands an actual routed run in the installed
program, and the return premise interprets every such run. -/
structure LirValidation [DecidableEq R] (high : Behavior Exports State Event)
    (bag : Lir.Bag Method R) (link : Lir.Installation R) (watch : Lir.FuncId → Option Hook)
    (obs : LirInterface Exports Method Hook State Event) : Prop where
  installed : bag.Installed link
  imports : bag.Imports link watch
  progress : ∀ {q s mem}, obs.represents mem s → high.total q s →
    ∃ f start, bag.entry (obs.method q) = some f ∧
      link.program.start f (obs.args q) mem = some start ∧
      ∃ calls values out, bag.Run link watch start calls values out
  returns : ∀ {q s mem f start calls values out}, obs.represents mem s →
    bag.entry (obs.method q) = some f → link.program.start f (obs.args q) mem = some start →
    bag.Run link watch start calls values out →
    ∃ log result final, high.returns q s log result final ∧
      obs.observes q mem calls values out log result ∧ obs.represents out final

end Silmaril.Machine.DriverBag
