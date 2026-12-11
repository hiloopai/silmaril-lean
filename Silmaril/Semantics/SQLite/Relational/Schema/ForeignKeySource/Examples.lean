module

import Silmaril.Semantics.SQLite.Relational.Schema.ForeignKeySource.Thms

/-! Whole-source controls and integration with the existing bound editor. -/

namespace Silmaril.SQLite.Relational.Resolved.ForeignKeySource

open ForeignKey (Policy)
open ForeignKey.BoundWrites (prepare?)

private abbrev immediate : Policy := ⟨false, .cascade, .restrict⟩
private abbrev delayed : Policy := ⟨true, .cascade, .restrict⟩

private abbrev parentSQL := "CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT"
private abbrev pair (sql : String) : Sources := [("c", some sql), ("p", some parentSQL)]
private abbrev early := pair
  "CREATE TABLE c(k INTEGER REFERENCES p(id) ON DELETE CASCADE ON UPDATE RESTRICT ) STRICT"
private abbrev late := pair
  "CREATE TABLE c(k INTEGER REFERENCES p(id) ON DELETE CASCADE ON UPDATE RESTRICT DEFERRABLE INITIALLY DEFERRED) STRICT"

private theorem a : declarations? early = some (declarations immediate) :=
  (declarations?_iff _ _).2 ⟨immediate, rfl, rfl⟩
private theorem b : declarations? late = some (declarations delayed) :=
  (declarations?_iff _ _).2 ⟨delayed, rfl, rfl⟩

example : declarations? early ≠ declarations? late := by
  rw [a, b]
  intro eq
  cases eq

example : declarations? [("c", none), ("p", some parentSQL)] = none := rfl
example : declarations? early.tail = none := rfl
example : declarations? (early ++ [("other", some "CREATE TABLE other(x)")]) = none := rfl
example : declarations? early.reverse = none := rfl

-- An extra FK on either owner, or an implicit target, cannot be erased.
example : declarations? (pair
    "CREATE TABLE c(k INTEGER REFERENCES p(id) ON DELETE CASCADE ON UPDATE RESTRICT REFERENCES p(id)) STRICT") =
    none := rfl
example : declarations? [early.head (by decide),
    ("p", some "CREATE TABLE p(id INTEGER PRIMARY KEY REFERENCES c(k)) STRICT")] = none := rfl
example : declarations? (pair
    "CREATE TABLE c(k INTEGER REFERENCES p ON DELETE CASCADE ON UPDATE RESTRICT ) STRICT") = none := rfl

-- This timing spelling is immediate in SQLite, but outside the exact profile.
example : declarations? (pair
    "CREATE TABLE c(k INTEGER REFERENCES p(id) ON DELETE CASCADE ON UPDATE RESTRICT NOT DEFERRABLE INITIALLY DEFERRED) STRICT") =
    none := rfl

private abbrev lang : Language :=
  ⟨fun _ => Empty, fun _ => [], Empty, Empty.elim, fun _ => Empty⟩

private abbrev child : Table lang where
  name := "c"
  mode := .strict
  width := 1
  column := ForeignKey.IntegerWrites.child.column
  source _ := .supplied none
  layout := .rowid none

private abbrev parent : Table lang :=
  { child with
    name := "p"
    column := ForeignKey.IntegerWrites.parent.column
    layout := .alias 0 .ordinary }

private abbrev schema : Schema lang :=
  ⟨{ tables := [(parent, .ordinary), (child, .ordinary)] }, []⟩

example : ((declarations? early).map fun ds => (prepare? schema ds).isSome) = some true := by
  rw [a]; decide +kernel
example : ((declarations? late).map fun ds => (prepare? schema ds).isSome) = some true := by
  rw [b]; decide +kernel

example (p : Policy) :
    ((declarations? (source p)).map fun ds => (prepare? schema ds).isSome) = some true := by
  have valid : (prepare? schema (declarations immediate)).isSome := by decide +kernel
  obtain ⟨r⟩ := (ForeignKey.BoundWrites.prepare_iff _ _).1 valid
  exact prepare_source r p

end Silmaril.SQLite.Relational.Resolved.ForeignKeySource
