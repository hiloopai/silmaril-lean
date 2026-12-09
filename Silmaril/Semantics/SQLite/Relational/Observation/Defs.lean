module

public import Silmaril.Semantics.Relational.Query.Defs
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Read-only SQLite observations

Fix the environment and the observable result type before comparing files.
Use `F` for the file snapshot and `Q := AST × Inputs` for a statement and
its bindings or other per-call inputs. For `parse : String → Option AST`,
the query map `Prod.map (Ext.parsed parse) id` sends
`Ext.Admitted parse × Inputs` to `Q`. Keep the snapshot in `F`. If a request
must identify a snapshot, include only its identity token in the inputs.

A profile can guard just the completed successes in `Ext F Q Success`.
Admission and execution failures stay in the surrounding policy. To change
environments, prove that agreement on the meanings of the query's resolved
function (name, arity) pairs preserves its observations.

The point-read executor uses a connection as input and keeps
defined errors and the poststate in `Outcome`. Its checked interface also
records scope rejection in `CheckedOutcome`. Host UB reasons remain separate
in `HostRequest.explicit`. An empty result predicate alone makes no UB claim.

At fixed indices, `s ≤ t` means every observation of `s` is allowed by `t`.
The function and proposition instances give a complete lattice pointwise.
In particular `⊤` permits every result of the chosen type.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational

open Silmaril.Relational (QueryRel)

universe u v w

/-- The read-only query relation, with the file as its first index. -/
abbrev Ext (F : Type u) (Q : Type v) (R : Type w) := QueryRel F Q R

namespace Ext

variable {F Q R F' Q' : Type*}

/-- The two files admit precisely the same observations on the specified queries. -/
def FileEquiv (s : Ext F Q R) (family : Q → Prop) (a b : F) : Prop :=
  ∀ q, family q → ∀ r, s a q r ↔ s b q r

/-- One query and result witness a difference in either direction. -/
def Distinguishable (s : Ext F Q R) (family : Q → Prop) (a b : F) : Prop :=
  ∃ q, family q ∧ ∃ r, ¬ (s a q r ↔ s b q r)

/-- Local determinism allows an empty set of observations. -/
def AtMostOne (s : Ext F Q R) (f : F) (q : Q) : Prop :=
  ∀ ⦃x y⦄, s f q x → s f q y → x = y

/-- Existence and uniqueness at this particular file and query. -/
def ExactlyOne (s : Ext F Q R) (f : F) (q : Q) : Prop :=
  ∃! r, s f q r

/-- Contravariant in both inputs. Maps from new representations to old ones
pull an old specification back to the new indices, preserving the entire result. -/
def reindex (file : F' → F) (query : Q' → Q) (s : Ext F Q R) : Ext F' Q' R :=
  fun f q => s (file f) (query q)

/-- Restrict either input by a predicate, using `fun _ => True` for an unrestricted side. -/
def restrictTo (files : F → Prop) (queries : Q → Prop) (s : Ext F Q R) :
    Ext (Subtype files) (Subtype queries) R :=
  reindex Subtype.val Subtype.val s

/-- Domain of a partial parser. Failed parses are outside this comparison. -/
abbrev Admitted (parse : F' → Option F) := {raw // (parse raw).isSome}

/-- A file map for `reindex`. No inverse or choice of a default file is required. -/
def parsed (parse : F' → Option F) (raw : Admitted parse) : F :=
  (parse raw.val).get raw.property

end Ext
end Silmaril.SQLite.Relational
