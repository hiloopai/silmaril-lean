module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Generate
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Cascade.Defs

/-! Proof-only schedule for two immediate sibling DELETE CASCADEs on the
closed Composite store. No user triggers or downstream references. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling

def config : Config where
  active := { onDelete := .cascade }
  passive := { onDelete := .cascade }

/-- Observer order is fixed independently of the order of the two actions. -/
def edges := [link config true, link config false]

def target (id : Int64) (p : TableRow model parent) : Bool := p.rowId? == some id

/-- Both passes use the same old parent key, even after the root edit. -/
def hit (d : Store) (id : Int64) (rev : Bool) : TableRow model child → Bool :=
  Cascade.induced (rel rev) d.p.rows (target id)

def removed (d : Store) (id : Int64) (c : TableRow model child) : Bool :=
  hit d id true c || hit d id false c

/-- A single filter over occurrences, including repeated child keys. -/
def Exact (d : Store) (id : Int64) (b : Store) : Prop :=
  b.p.rows.Perm (d.p.rows.filter fun p => !target id p) ∧
  b.c.rows.Perm (d.c.rows.filter fun c => !removed d id c)

/-- One level of action nesting. The second pass edits only survivors of
the first. This patch has no entry point in Composite.generate. -/
noncomputable def schedule (d : Store) (id : Int64) (first : Bool) {depth : Nat}
    (_ : 1 ≤ depth) : Patch d :=
  let root := Patch.ofParent d (TableEdit.eraseWhere d.p (target id))
  let one := TableEdit.eraseWhere d.c (hit d id first)
  let two := TableEdit.eraseWhere one.after (hit d id (!first))
  root.seq (Patch.ofChild root.after (one.seq two))

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling
