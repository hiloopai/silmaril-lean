module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Control

/-! Partition the fixed edge list by declared timing. These lists describe
the statement and transaction gates when the deferral override is off. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey

open Silmaril.Relational.ForeignKey (Edge)

variable {DB : Type}

def immediateEdges (edges : List (Edge DB)) : List (Edge DB) :=
  edges.filter (fun e => !e.deferred)

def deferredEdges (edges : List (Edge DB)) : List (Edge DB) :=
  edges.filter (·.deferred)

end Silmaril.SQLite.Relational.ForeignKey
