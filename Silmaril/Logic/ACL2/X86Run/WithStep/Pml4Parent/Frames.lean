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

def permissionUser (calls : Pml4Walk.Calls) : Frame (Pml4Parent.signature calls)
    Source.permissionUserScope Source.permissionUserFormals :=
  Frame.ofRaw _ _ _ Source.permissionUserActuals (by decide) (by rfl) (by rfl)

def permissionWrite (calls : Pml4Walk.Calls) : Frame (Pml4Parent.signature calls)
    Source.permissionWriteScope Source.permissionWriteFormals :=
  Frame.ofRaw _ _ _ Source.permissionWriteActuals (by decide) (by rfl) (by rfl)

def permissionExecute (calls : Pml4Walk.Calls) : Frame (Pml4Parent.signature calls)
    Source.permissionExecuteScope Source.permissionExecuteFormals :=
  Frame.ofRaw _ _ _ Source.permissionExecuteActuals (by decide) (by rfl) (by rfl)

def marking (calls : Pml4Walk.Calls) : Frame (Pml4Parent.signature calls)
    Source.markingScope Source.markingFormals :=
  Frame.ofRaw _ _ _ Source.markingActuals (by decide) (by rfl) (by rfl)

def mv (calls : Pml4Walk.Calls) : Frame (Pml4Parent.signature calls)
    Source.mvScope Source.mvFormals :=
  Frame.ofRaw _ _ _ Source.mvActuals (by decide) (by rfl) (by rfl)

def fault (calls : Pml4Walk.Calls) : Frame (Pml4Parent.signature calls)
    Source.faultScope Source.faultFormals :=
  Frame.ofRaw _ _ _ Source.faultActuals (by decide) (by rfl) (by rfl)

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent
