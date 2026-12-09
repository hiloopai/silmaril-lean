module

public import Silmaril.Wasm.Wax.Full.Compile.Target.TextModule.Defs

@[expose] public section

/-! # Wax full lowering: removing hints from a text module

`stripHints` removes every `hinted` wrapper and every function's compilation priority:
the module without its branch-hinting and compilation-hints metadata. The image tests
use it to show that hint annotations do not change the Core 3.0 lexical reading of a
rendering.
-/

namespace Silmaril.Wasm.Wax.Full.Hints

open Target Target.Text

mutual

def instr : TInstr → TInstr
  | .hinted _ i => instr i
  | .block l bt b => .block l bt (instrs b)
  | .loop l bt b => .loop l bt (instrs b)
  | .if l bt t e => .if l bt (instrs t) (instrs e)
  | .tryTable l bt cs b => .tryTable l bt cs (instrs b)
  | .try l bt b cs ca => .try l bt (instrs b) (catches cs) (opt ca)
  | i => i

def instrs : List TInstr → List TInstr
  | [] => []
  | i :: is => instr i :: instrs is

def catches : List (TIdx × List TInstr) → List (TIdx × List TInstr)
  | [] => []
  | (t, b) :: cs => (t, instrs b) :: catches cs

def opt : Option (List TInstr) → Option (List TInstr)
  | none => none
  | some b => some (instrs b)

end

def field : ModuleField → ModuleField
  | .func id tu locals body ex _ => .func id tu locals (instrs body) ex none
  | f => f

/-- The module without hints and compilation priorities. -/
def stripHints (m : Text.Module) : Text.Module := { m with fields := m.fields.map field }

end Silmaril.Wasm.Wax.Full.Hints
