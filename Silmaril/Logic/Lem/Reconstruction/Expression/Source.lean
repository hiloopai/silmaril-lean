module

public import Silmaril.Logic.Lem.Reconstruction.Files

/-! # Recovering the exact input syntax from recorded final scopes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction
open Elaboration

/-- Read the retained file, without using the source index of TypedFile.
An unvalidated candidate might have no source or the wrong source. -/
def File.source? {w v : World} (f : File w v) : Option Surface.File := f.finalScope.sourceFile

/-- Read in dependency order. No file index or parsing oracle supplies
the result. A missing file invalidates the entire projection. -/
def Chain.sources? {reg out : Registry} {w v : World} {fs : List Surface.File} :
    Chain reg w fs out v → Option (List Surface.File)
  | .nil .. => some []
  | .cons f rest => do return (← f.source?) :: (← rest.sources?)

end Silmaril.Logic.Lem.Reconstruction
