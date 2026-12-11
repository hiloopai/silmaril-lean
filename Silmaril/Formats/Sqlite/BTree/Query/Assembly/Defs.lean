module

public import Silmaril.Formats.Sqlite.BTree.Wire.Tree.Defs
public import Silmaril.Formats.Sqlite.Record.Defs
public import Silmaril.Formats.Sqlite.Vdbe.Defs
public import Silmaril.Semantics.BTree.Defs

/-! Storage columns in traversal order. Interpret only complete payloads.
Table separators route searches and index interior cells carry records. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Query

open Wire.Tree

/-- Strict text decoding in the caller's encoding. No schema expansion. -/
def storageRow? (encoding : File.TextEncoding) (payload : List UInt8) : Option (List Value) :=
  (Record.decode? encoding (Bytes.ofList payload)).map Array.toList

def tableEntries? (encoding : File.TextEncoding) : List Entry → Option (List (Int × List Value))
  | [] => some []
  | .indexRecord _ :: _ => none
  | .tableSeparator _ :: rest => tableEntries? encoding rest
  | .tableRow id payload :: rest => do
    let row ← storageRow? encoding payload
    return (id.toInt, row) :: (← tableEntries? encoding rest)

def indexEntries? (encoding : File.TextEncoding) (entries : List Entry) : Option (List (List Value)) :=
  entries.mapM fun entry => match entry with
    | .indexRecord payload => storageRow? encoding payload
    | _ => none

/-- Page-local order, with payloads already reconstructed. A missing cell
role fails the projection. Descendants are outside this view. -/
def pageEntries? (page : PageEvidence) : Option (List Entry) :=
  page.cells.mapM cellEntry?

/-- First matching table payload in traversal order. This observation can
select a record without decoding any other record. -/
def tablePayload? (key : Int) : List Entry → Option (List UInt8)
  | [] => none
  | .tableRow id payload :: rest =>
    if id.toInt = key then some payload else tablePayload? key rest
  | _ :: rest => tablePayload? key rest

/-- A table observation forgets page identity and separator placement.
Validity supplies inclusive upper fences and strict signed rowid order. -/
def RepresentsTable (encoding : File.TextEncoding) (assembly : Assembly)
    (tree : Silmaril.Semantics.BTree.Tree Int (List Value)) : Prop :=
  assembly.family = .table ∧ tree.Valid ∧
    tableEntries? encoding assembly.entries = some tree.entries

/-- Preserve complete index records and multiplicity. A schema supplies
the ordered key, including its locator where needed, and the comparator. -/
def RepresentsIndex {Key : Type} (encoding : File.TextEncoding) (assembly : Assembly)
    (key : List Value → Key) (cmp : Key → Key → Ordering) (records : List (List Value)) : Prop :=
  assembly.family = .index ∧ indexEntries? encoding assembly.entries = some records ∧
    records.Pairwise (fun a b => cmp (key a) (key b) = .lt)

/-- Storage snapshot adapter. Structural assembly, family and decoding can
fail. Success alone makes no order, schema or integrity claim. -/
def readTable? (image : File.Image) (root : Nat) (limits : Limits) : Option Vdbe.Table := do
  let assembly ← (assembleImage image root limits).toOption
  if assembly.family = .table then
    (tableEntries? image.header.encoding assembly.entries).map ReadModel.ofList
  else none

/-- Select a database slot and B-tree root in immutable file bytes. -/
def readDatabase (files : Nat → Option Bytes) (limits : Limits) : Vdbe.Database :=
  fun slot root => do
    let image ← File.parse? (← files slot)
    readTable? image root limits

end Silmaril.Formats.Sqlite.BTree.Query
