module

public import Silmaril.Cerberus.Bmc.GenericExtraction.Defs
public import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GenericExtraction.Cached

open Cat Preexec PreexecCat

/-- Reuse the ordinary partition/witness checks and report assembly while
materializing the pinned CAT matrices before querying them. -/
def extract {σ : Type} (p : Preexecution σ) (v : σ) (c : ConcreteRC11.Candidate (ids p).length)
    (display : Bool) : Except Error Outcome :=
  extractWith p v c display (ConcreteRC11.runWith p v c display (Cat.Cached.run · RC11.program))

end Silmaril.Cerberus.Bmc.GenericExtraction.Cached
