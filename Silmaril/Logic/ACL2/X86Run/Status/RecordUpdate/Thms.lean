module

public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check
public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Defs
import Silmaril.Proofs.Logic.ACL2.X86Run.Status.RecordUpdate
import Silmaril.Proofs.Logic.ACL2.X86Run.Status.RecordUpdate.ReadOther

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

/-- A fixed entry update preserves the read of every distinct key. The outer
repair and reconstruction cover rejected records and arbitrary bad tails. -/
theorem readOther (rs : List FieldRule) (ps : FieldPredicates) (key val query fallback state : Object)
    (hne : query ≠ key)
    (hv : val = (fieldRule rs key.car).fallback ∨ (fieldRule rs key.car).fieldType.accepts ps val = true) :
    let p := recordPrimitives rs ps
    readEntries p query fallback
        (toRecord p (InhibitWriter.setRecord p key (fieldRule rs key.car).fallback val state)).car =
      readEntries p query fallback (toRecord p state).car :=
  Proofs.Logic.ACL2.X86Run.Status.RecordUpdate.readOther rs ps key val query fallback state hne hv

end Silmaril.Logic.ACL2.X86Run.Status.RecordUpdate
