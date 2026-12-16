module

public import Silmaril.Dwarf.Info.Payload.Defs
public import Silmaril.Dwarf.Tables.Defs

/-! # Complete logical sections (DWARF 4/5 §7.5 and DWARF 5 erratum §7.34) -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Traversal

open Wire (Cursor Endian)
open Tables (Extent)

/-- Includes the terminating zero code. No unit owns a table exclusively. -/
structure Table where
  extent : Extent
  declarations : List Abbreviation
  deriving DecidableEq, Repr

/-- A complete run of nonempty tables. No version, cursor fuel, index or
choice of referring units is needed to specify the boundaries. -/
inductive Run : Cursor → List Table → Prop where
  | done {c} : c.pos = c.limit → Run c []
  | next {c mid xs ts} : Payload.TableBytes c xs mid → xs ≠ [] →
      (xs.map Abbreviation.code).Nodup → Run mid ts →
      Run c (⟨⟨c.pos, mid.pos⟩, xs⟩ :: ts)

/-- Read each unversioned table under one supported version. Info.decode
checks referenced tables under the version of each actual user. -/
def readTableWith (vendor : Bool) (p : Profile) (c : Cursor) : Except Error (List Abbreviation × Cursor) :=
  match Read.abbreviationsWith vendor p .v5 c with
  | .ok pair => .ok pair
  | .error err =>
    match Read.abbreviationsWith vendor p .v4 c with
    | .ok pair => .ok pair
    | .error _ => .error err

def readTable (p : Profile) (c : Cursor) : Except Error (List Abbreviation × Cursor) :=
  readTableWith false p c

/-- Scan every byte, including unreferenced tables. A bare terminator
between tables is rejected, so padding cannot create new starts. -/
def scanWith (vendor : Bool) (p : Profile) (data : ByteArray) : Except Error (List Table) :=
  go (data.size + 1) (.ofBytes data) []
where
  go : Nat → Cursor → List Table → Except Error (List Table)
    | 0, _, _ => .error (.wire .truncated)
    | n + 1, c, acc =>
      if c.pos = c.limit then .ok acc.reverse
      else match readTableWith vendor p c with
        | .error err => .error err
        | .ok (xs, mid) =>
          if xs.isEmpty then .error (.invalid "empty abbreviation table")
          else go n mid (⟨⟨c.pos, mid.pos⟩, xs⟩ :: acc)

/-- Strict abbreviation traversal. -/
def scan (p : Profile) (data : ByteArray) : Except Error (List Table) :=
  go (data.size + 1) (.ofBytes data) []
where
  go := scanWith.go false p

/-- One relocated section and its complete logical abbreviation section. -/
structure Index where
  tables : List Table
  units : List DebugUnit
  deriving DecidableEq, Repr

/-- Both the root and every subsequent entry use precisely the
declarations of a traversed table. -/
def Backed (e : Endian) (data : ByteArray) (ts : List Table) (u : DebugUnit) : Prop :=
  u.header.Encoded e data ∧ ∃ t ∈ ts, t.extent.start = u.header.abbrevOffset ∧
    ∃ first last : Cursor, first.data = data ∧ first.pos = u.header.first ∧
      first.limit = u.header.stop ∧
      Payload.Events e u.header t.declarations first (.entry u.root :: u.body) last

/-- Independent grammar. Both traversals begin at byte zero and end
at the physical limit of the supplied logical sections. -/
def Complete (p : Profile) (e : Endian) (sections : Sections)
    (obj : Nat) (space : Space) (idx : Index) : Prop :=
  ∃ abbr data, sections .abbrev = some abbr ∧ sections space.sectionId = some data ∧
    Run (.ofBytes abbr) idx.tables ∧ Covers p obj space data.size 0 idx.units ∧
    ∀ u ∈ idx.units, Backed e data idx.tables u

/-- Require both sections to be present. Reject a readable suffix
of an abbreviation table even if the unit could use that suffix. -/
def decode (p : Profile) (e : Endian) (sections : Sections)
    (obj : Nat) (space : Space) : Except Error Index :=
  match sections .abbrev with
  | none => .error (.wire .missingSection)
  | some abbr =>
    match scan p abbr with
    | .error err => .error err
    | .ok ts =>
      match Info.decode p e sections obj space with
      | .error err => .error err
      | .ok us =>
        if us.all (fun u => ts.any (·.extent.start == u.header.abbrevOffset)) then
          .ok ⟨ts, us⟩
        else .error (.missing "abbreviation table start")

/-- Separate header, non-null entry and end-of-children markers.
Only the second kind can be the target of a DIE reference. -/
inductive Record where
  | header (h : Header)
  | event (owner : UnitId) (ev : Event)
  deriving DecidableEq, Repr

def Record.extent : Record → Extent
  | .header h => ⟨h.id.start, h.first⟩
  | .event _ (.entry d) => ⟨d.pos, d.stop⟩
  | .event _ (.close i j) => ⟨i, j⟩

def records (u : DebugUnit) : List Record :=
  .header u.header :: (.entry u.root :: u.body).map (.event u.header.id)

def Index.records (idx : Index) : List Record :=
  idx.units.flatMap Traversal.records

/-- Exact start only. Payload interiors and one-past-end have no record. -/
def Index.atStart (idx : Index) (i : Nat) : Option Record :=
  idx.records.find? (·.extent.start == i)

/-- Exact table starts, including those that no unit uses. -/
def Index.tableAt (idx : Index) (i : Nat) : Option Table :=
  idx.tables.find? (·.extent.start == i)

end Silmaril.Dwarf.Info.Traversal
