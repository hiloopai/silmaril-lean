module

public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check
import Silmaril.Proofs.Logic.ACL2.X86Run.Status.RecordUpdate

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.RecordUpdate

open Standard AppView

/-- The sparse entry setter satisfies its pinned body even for malformed spines
and with arbitrary keys and values. Element fixing and outer repair precede
this helper in X86REC-SET. -/
theorem setEntries_equation (key value entries : Object) :
    setEntries primitives key (elemDefault key.car) value entries =
      eval BooleanReaders.Source.setEntriesFormals BooleanReaders.Source.setEntries
        (by decide) ![key, value, entries] :=
  Proofs.Logic.ACL2.X86Run.Status.RecordUpdate.setEntries_equation key value entries

end Silmaril.Logic.ACL2.X86Run.Status.RecordUpdate
