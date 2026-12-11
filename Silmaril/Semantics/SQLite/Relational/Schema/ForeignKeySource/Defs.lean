module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.BoundWrites.Defs

/-! A finite CREATE TABLE profile for the existing integer FK editor. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Resolved.ForeignKeySource

open ForeignKey (Action Policy explicit)
open ForeignKey.BoundWrites (Declarations)

/-- Supply every (name, sql) from one main.sqlite_schema snapshot in
binary name order. SQL NULL must survive collection. -/
abbrev Sources := List (String × Option String)

def actionSQL : Action → String
  | .noAction => "NO ACTION"
  | .restrict => "RESTRICT"
  | .cascade => "CASCADE"
  | .setNull => "SET NULL"
  | .setDefault => "SET DEFAULT"

/-- Exactly the whole statements used by the integer editor's comparison
fixture. Omitted timing means immediate. Both actions are explicit. -/
def source (p : Policy) : Sources :=
  let timing := if p.deferred then "DEFERRABLE INITIALLY DEFERRED" else ""
  [("c", some ("CREATE TABLE c(k INTEGER REFERENCES p(id) ON DELETE " ++
    actionSQL p.onDelete ++ " ON UPDATE " ++ actionSQL p.onUpdate ++ " " ++ timing ++ ") STRICT")),
   ("p", some "CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT")]

/-- Slot zero of c, no declarations on p. Keep the FK owner's types. -/
def declarations (p : Policy) : Declarations :=
  [("c", explicit ForeignKey.IntegerWrites.fk p)]

def policies : List Policy :=
  let actions : List Action := [.noAction, .restrict, .cascade, .setNull, .setDefault]
  [false, true].flatMap fun deferred =>
    actions.flatMap fun del => actions.map fun upd => ⟨deferred, del, upd⟩

/-- Compare complete inputs. No SQL fragments, PRAGMAs or caller policy. -/
def policy? (rows : Sources) : Option Policy :=
  policies.find? fun p => rows == source p

/-- On refusal retain rows. In particular, none never denotes an empty FK list. -/
def declarations? (rows : Sources) : Option Declarations :=
  (policy? rows).map declarations

end Silmaril.SQLite.Relational.Resolved.ForeignKeySource
