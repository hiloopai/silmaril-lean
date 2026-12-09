module

public import Silmaril.Formats.Sqlite.TableLeaf.Defs
public import Silmaril.Formats.Sqlite.WriteProfile.Defs

/-! Completed calls on one file, observed only at entry and return. The environment
must establish exclusive access and no interference throughout the sequence,
including between calls. A clean image needs no sidecar or recovery to read.
No crash, durability, WAL, concurrency or uncertain commit semantics are modeled. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.AtomicWrite

variable {DB Query Ret Err : Type}

/-- The profile supplies file admission (including schema and layout), query
permission and a physical frame, e.g. equality outside permitted byte ranges.
Access and cleanliness are external obligations, independent of parsing. -/
structure Policy (Query : Type) where
  exclusive : Prop
  noInterference : Prop
  clean : Bytes → Prop
  admitted : Bytes → Prop
  allows : Bytes → Query → Prop
  frame : Bytes → Query → Bytes → Prop

def Policy.Ready (p : Policy Query) (file : Bytes) : Prop :=
  p.exclusive ∧ p.noInterference ∧ p.clean file ∧ p.admitted file

/-- A possible `Policy.frame` for fixed-width writes. The policy determines
which absolute byte positions the query owns in the original image. -/
def ByteFrame (owns : Bytes → Query → Nat → Prop) (pre : Bytes) (q : Query)
    (post : Bytes) : Prop :=
  post.length = pre.length ∧ ∀ i, ¬ owns pre q i → post.data[i]? = pre.data[i]?

/-- Representation may identify several logical states with the same file,
for instance snapshots with different insertion orders. -/
structure Model (DB Query Ret Err : Type) where
  represents : Bytes → DB → Prop
  eval : DB → Query → Except Err (Ret × DB)

def Model.Step (m : Model DB Query Ret Err) (before : DB) (q : Query) (r : Ret)
    (after : DB) : Prop := m.eval before q = .ok (r, after)

/-- An acknowledged write must simulate the logical edit from *every*
representation of the input, preserving admission and the physical frame. -/
structure Success (p : Policy Query) (m : Model DB Query Ret Err)
    (pre : Bytes) (q : Query) (retval : Ret) (post : Bytes) : Prop where
  entry : p.Ready pre
  permitted : p.allows pre q
  exit : p.Ready post
  preserved : p.frame pre q post
  represented : ∃ db, m.represents pre db
  simulate : ∀ db, m.represents pre db →
    ∃ next, m.Step db q retval next ∧ m.represents post next

/-- Only definite outcomes. A missing acknowledgement or a generic I/O error
does not establish refusal to publish. -/
inductive Refusal (Err : Type) where
  | denied
  | statement (error : Err)
  | publication

/-- Within the admitted domain, refusal preserves the entire set of possible
logical observations. Publication refusal discards a successful logical result. -/
structure DefiniteAbort (p : Policy Query) (m : Model DB Query Ret Err)
    (pre : Bytes) (q : Query) (why : Refusal Err) (post : Bytes) : Prop where
  entry : p.Ready pre
  exit : p.Ready post
  represented : ∃ db, m.represents pre db
  unchanged : ∀ db, m.represents post db ↔ m.represents pre db
  reason : ∀ db, m.represents pre db → match why with
    | .denied => ¬ p.allows pre q
    | .statement e => p.allows pre q ∧ m.eval db q = .error e
    | .publication => p.allows pre q ∧ ∃ r next, m.Step db q r next

/-- A finite sequence with the return value of each call retained. -/
inductive Trace {State : Type} (step : State → Query → Ret → State → Prop) :
    State → List (Query × Ret) → State → Prop where
  | nil (s) : Trace step s [] s
  | cons {s q r t calls u} : step s q r t → Trace step t calls u →
      Trace step s ((q, r) :: calls) u

def committed (calls : List (Query × Except (Refusal Err) Ret)) : List (Query × Ret) :=
  calls.filterMap fun (q, result) => result.toOption.map (q, ·)

/-- One-step obligations for a proposed implementation relation on completed calls. -/
def Sound (p : Policy Query) (m : Model DB Query Ret Err)
    (run : Bytes → Query → Except (Refusal Err) Ret → Bytes → Prop) : Prop :=
  ∀ pre q result post, p.Ready pre → run pre q result post →
    match result with
    | .ok r => Success p m pre q r post
    | .error why => DefiniteAbort p m pre q why post

/-- Example only. The packed STRICT sample table occupies two 512-byte pages and
has an integer primary key and one non-null integer amount. Each query is
one autocommit edit. Its return value counts matched rows for UPDATE. -/
def sample : Model WriteProfile.Snapshot WriteProfile.Edit Nat WriteProfile.Error where
  represents file db := TableLeaf.open? file = some db.readTable
  eval db q := (db.apply q).map fun edit => (edit.changed, edit.snapshot)

/-- Outer none means reopen failed. Inner none means the row was absent. -/
def readRow (file : Bytes) (key : Int) : Option (Option (List Value)) :=
  (TableLeaf.open? file).map fun table => table.get key

/-! ### Intended read-only integration

A separate adapter can import `Silmaril.Semantics.SQLite.Relational.Observation.Thms`
and open `Silmaril.SQLite.Relational`. For `fileRead : Ext Bytes Q R`,
`dbRead : Ext DB Q' R` and `resolve : Q → Q'`, use the common domain
`P := {x : Bytes × DB // m.represents x.1 x.2}`. This avoids choosing a
canonical snapshot or assigning a default to a failed parse.

For `x : P` with `p.Ready x.val.1`, `q` satisfying `family q` and every `r`, prove
`Ext.reindex (fun y : P => y.val.1) id fileRead x q r ↔
 Ext.reindex (fun y : P => y.val.2) resolve dbRead x q r`.
Apply this law to the input pair and the output pair from `Success.simulate`
to compare reads across an edit. For `DefiniteAbort`, use the same database on both
sides via `unchanged` to derive `Ext.FileEquiv fileRead family pre post`
for the chosen read family. -/

end Silmaril.Formats.Sqlite.AtomicWrite
