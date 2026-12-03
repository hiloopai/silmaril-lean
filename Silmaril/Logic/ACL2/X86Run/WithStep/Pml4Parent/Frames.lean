module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Structural
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent

open Standard Object Translated

def outer (calls : Pml4Walk.Calls) : Frame (Pml4Parent.signature calls)
    Source.outerScope Source.outerFormals :=
  Frame.ofRaw _ _ _ Source.outerActuals (by decide) (by rfl) (by rfl)

def linear (calls : Pml4Walk.Calls) : Frame (Pml4Parent.signature calls)
    Source.linearScope Source.linearFormals :=
  Frame.ofRaw _ _ _ Source.linearActuals (by decide) (by rfl) (by rfl)

def base (calls : Pml4Walk.Calls) : Frame (Pml4Parent.signature calls)
    Source.baseScope Source.baseFormals :=
  Frame.ofRaw _ _ _ Source.baseActuals (by decide) (by rfl) (by rfl)

def address (calls : Pml4Walk.Calls) : Frame (Pml4Parent.signature calls)
    Source.addressScope Source.addressFormals :=
  Frame.ofRaw _ _ _ Source.addressActuals (by decide) (by rfl) (by rfl)

def entry (calls : Pml4Walk.Calls) : Frame (Pml4Parent.signature calls)
    Source.entryScope Source.entryFormals :=
  Frame.ofRaw _ _ _ Source.entryActuals (by decide) (by rfl) (by rfl)

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent
