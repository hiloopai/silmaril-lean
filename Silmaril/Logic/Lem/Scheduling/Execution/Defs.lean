module

public import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Equations for the individual compiler runs of a linked development -/

@[expose] public section

namespace Silmaril.Logic.Lem.Elaboration

/-- The file compiler uses a budget in bytes of the original source. -/
abbrev fileBudget (f : Surface.File) := 4 * f.source.utf8ByteSize + 1

/-- A typed file can be constructed independently of the compiler.
This stronger property retains the compiler equation for each actual
job list with the original preceding world and hooks. -/
def Files.Executed {t reg out w v fs} (hooks : Hooks w.rules w.types) :
    Files t reg w fs out v → Prop
  | .nil .. => True
  | @Files.cons _ _ _ f mid _ _ _ a tail =>
    compileWith (fileBudget f) w hooks a.jobs = .ok ⟨mid, a.code⟩ ∧
    tail.Executed (hooks.forward a.code.extension)

end Silmaril.Logic.Lem.Elaboration
