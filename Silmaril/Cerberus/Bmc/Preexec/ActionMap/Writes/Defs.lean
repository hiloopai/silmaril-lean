module

public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Defs

public section

namespace Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes

/-- Map projection before ancestor guarding: keep the primitive's ID/thread
and the polarity that `do_po_e` reads and can promote. The guard and other
primitive fields are outside this projection. -/
structure Entry where
  role : Row
  positive : Bool
  deriving DecidableEq, Repr

abbrev Map := Nat → Option Entry

@[expose] def roles (m : Map) : Table := fun i => (m i).map Entry.role

/-- `Pmap.add` is a replacement, not a fresh insertion. Writes use the
primitive's own ID as their key. -/
@[expose] def add (m : Map) (e : Entry) : Map := fun i => if i = e.role.id then some e else m i

@[expose] def install (m : Map) (xs : List Entry) : Map := xs.foldl add m

/-- One strong sequence reads its left and right UID entries through the
current map, then replaces the left entries by their positive versions.
The right list is checked even though there are no writes to it. -/
structure Read where
  leftUid : Nat
  rightUid : Nat
  strong : Bool
  deriving DecidableEq, Repr

abbrev Cache := Nat → Option (List Nat)

/-- The transition after the two UID lookups return their child lists. -/
@[expose] def stepIds (m : Map) (strong : Bool) (left right : List Nat) : Option Map := do
  let l ← left.mapM m
  let _ ← right.mapM m
  return if strong then install m (l.map fun a => {a with positive := true}) else m

@[expose] def step (cache : Cache) (m : Map) (r : Read) : Option Map := do
  stepIds m r.strong (← cache r.leftUid) (← cache r.rightUid)

@[expose] def run (cache : Cache) (m : Map) (rs : List Read) : Option Map :=
  rs.foldlM (step cache) m

end Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes
