module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Readback

/-! # Finite graphs and source set displays -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals
variable {w : World} (i : Input w)

abbrev View (a : Ty 0) :=
  Read i (a := set a) (fun s : Finset (i.val a) => Sets.char (↑s : Set (i.val a)))

def entries (m : Finite Bool) : Finset (Nat × Bool) :=
  (m.keys ×ˢ Finset.univ).filter fun p => m.lookup p.1 = some p.2

def box {D : TypeModel} (e : w.types = D) (k : Codec w) :
    @Sugar.Sets.Codec D _ (w.runtimeAt e) :=
  ⟨e ▸ (letI := w.types; k.realizes), (letI := w.types; k.included.hom), by
    cases e; let _ := w.types; exact k.included.agrees⟩

abbrev Test (a : Ty 0) := @Sugar.EqualityAt (types i.base) _ _ i.model a

def displayTerm {a : Ty 0} (test : Test i a) (xs : List (Atom i a)) : Closed w (set a) :=
  letI := types i.base
  let body := if xs.isEmpty then .lam (.bool false) else i.L.setLiteral test (xs.map Read.term)
  .app (box i.same i.sets).write body

/-- Reconstruct the list before beta reduction moves it under the
characteristic predicate. The fully typed operand is still compared. -/
def candidates? {a : Ty 0} (read : Raw w → Option (Atom i a)) : Raw w → Option (List (Atom i a))
  | .app _ (.lam _ (.bool false)) => some []
  | .app _ (.app (.app _ (.app _ (.app _ xs))) _) => elements? i read 12 xs
  | _ => none

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
