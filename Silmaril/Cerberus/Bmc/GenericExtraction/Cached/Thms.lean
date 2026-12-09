module

public import Silmaril.Cerberus.Bmc.GenericExtraction.Cached.Defs
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms

public section

namespace Silmaril.Cerberus.Bmc.GenericExtraction.Cached

open Cat Preexec PreexecCat

/-- Full equality, including rejection branches and all ordered report fields. -/
theorem extract_eq {σ : Type} (p : Preexecution σ) (v : σ) (c : ConcreteRC11.Candidate (ids p).length)
    (display : Bool) : extract p v c display = GenericExtraction.extract p v c display := by
  have h : (Cat.Cached.run · RC11.program) = (RC11.program.run : Env (ids p).length → _) :=
    funext fun η => Cat.Cached.run_eq η RC11.program
  simp only [extract, GenericExtraction.extract, ConcreteRC11.run, h]

end Silmaril.Cerberus.Bmc.GenericExtraction.Cached
