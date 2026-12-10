module

public import Silmaril.Calculi.Forth.Reference.Defs
public import Silmaril.Calculi.Forth.Thms
public import Silmaril.Calculi.Forsp.Thms
import Silmaril.Proofs.Calculi.Forth.Reference

/-! # Adequacy for the unmodified reference handler -/

public section

namespace Silmaril.Calculi.Forth.Reference

open Forsp.Reference (Value World)

/-- Both executions terminate. A literal takes one transition. A stack word
needs at most two to enter its closure, eighteen for local bindings and
retrievals, and one to return. The last transition halts. -/
theorem bounded (ws : Block) (s : List Value) (w : World) :
    ∃ o, machine.run (ws.length + 1) ⟨ws, s, []⟩ = some o ∧
      Represents w o (run (21 * ws.length + 1) ws s w) :=
  Proofs.bounded ws s w

/-- Exact stack or underflow agreement on every input stack. No assumption
on the object's tag, allocation label, or the initial world is needed. -/
theorem eval_iff (ws : Block) (s : List Value) (w : World) (o : Outcome Value) :
    Eval machine ⟨ws, s, []⟩ o ↔ Represents w o (run (21 * ws.length + 1) ws s w) :=
  Proofs.evalIff ws s w o

end Silmaril.Calculi.Forth.Reference
