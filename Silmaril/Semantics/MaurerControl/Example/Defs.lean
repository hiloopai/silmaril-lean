module

public import Silmaril.Semantics.MaurerControl.Defs
public import Silmaril.Semantics.MaurerUB.Examples.Defs

/-! Branch on a flag after signaling an error. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerControl.Example

open MaurerUB.Examples Action

/-- Clear on false, signal again on true. The first name selects the reply cell. -/
def program (a : Action) : Tree Action :=
  .action a fun b => .ofWord [if b then signal else clear]

def recovered : Outcome Action Flags :=
  ⟨[signal, clear], [false, true], ok⟩

def recovery (_ : Unit) : Request Action Flags :=
  ⟨program signal, ok, (· = recovered)⟩

end Silmaril.Semantics.MaurerControl.Example
