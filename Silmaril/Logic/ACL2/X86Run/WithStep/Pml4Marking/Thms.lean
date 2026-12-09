module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Check
import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking

open Standard Object Status

attribute [local irreducible] Pml4EntryFields.fixEntry partSelectWidthLow partInstallWidthLow
  TlbKey.bitFix PeripheralWrite.write64

theorem presentField_equation (entry : Object) :
    present entry = eval Source.presentFieldFormals Source.presentField (by rfl) ![entry] := rfl

theorem accessedField_equation (entry : Object) :
    accessed entry = eval Source.accessedFieldFormals Source.accessedField (by rfl) ![entry] := rfl

theorem setField_equation (value entry : Object) :
    setField value entry = eval Source.setFieldFormals Source.setField (by rfl) ![value, entry] := rfl

attribute [local irreducible] present accessed setField

theorem present_equation (entry : Object) :
    present entry = eval Source.presentFormals Source.present (by rfl) ![entry] := rfl

theorem accessed_equation (entry : Object) :
    accessed entry = eval Source.accessedFormals Source.accessed (by rfl) ![entry] := rfl

theorem setAccessed_equation (entry : Object) :
    setAccessed entry = eval Source.setAccessedFormals Source.setAccessed (by rfl) ![entry] := rfl

theorem write_equation (address entry state : Object) :
    write address entry state = eval Source.writeFormals Source.write (by rfl) ![address, entry, state] :=
  rfl

theorem write_source_equation (address entry state : Object) :
    eval Source.writeFormals Source.write (by rfl) ![address, entry, state] =
      PeripheralWrite.eval PeripheralWrite.Source.write64Formals PeripheralWrite.Source.write64
        (by decide) ![address, setAccessed entry, state] :=
  (write_equation address entry state).symm.trans (PeripheralWrite.write64_equation address _ state)

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking
