module

public import Silmaril.Formats.Sqlite.Sqlar.Plan
public import Silmaril.Formats.Sqlite.Record.Defs

/-! SQLAR projection of SQLite storage values. No affinity conversions,
schema defaults, rowid aliases or SQL evaluation. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar.Native

abbrev Slots := List Value

/-- Observation at the SQLite record boundary. The rowid is deliberately absent. -/
def columns (r : Row) : Slots :=
  [.text r.name, .integer (Int64.ofInt r.mode), .integer (Int64.ofInt r.mtime),
    .integer (Int64.ofInt r.sz), match r.data with
    | .null => .null
    | .text t => .text t
    | .blob b => .blob ⟨b⟩]

def row? : Slots → Option Row
  | [.text n, .integer m, .integer t, .integer sz, d] => do
    guard (0 ≤ m.toInt)
    let data ← match d with
      | .null => some Data.null
      | .text target => some (.text target)
      | .blob b => some (.blob b.data)
      | _ => none
    return ⟨n, m.toInt.toNat, t.toInt, sz.toInt, data⟩
  | _ => none

/-- Until there is a bounded Lean inflate operation, cap the *input* to
the decoder independently of the untrusted declared size. -/
def content? (r : Row) : Option Content :=
  match r.data with
  | .null => some .directory
  | .text t => some (.link t)
  | .blob b =>
    if r.sz = b.size then some (.file b)
    else if b.size < r.sz.toNat && b.size ≤ 16384 then
      Content.file <$> Compression.zlibDecompress b
    else none

def member? (slots : Slots) (remaining : Nat) : Option Member := do
  let row ← row? slots
  guard (row.sz.toNat ≤ remaining)
  let content ← content? row
  (admit row content).toOption

/-- Charge the declared size before decoding each row. Admission checks the
actual decompressed length and the exact encoded/decoded relation. -/
def members? : List Slots → Nat → Option Archive
  | [], _ => some []
  | slots :: rest, remaining => do
    let m ← member? slots remaining
    let ms ← members? rest (remaining - m.row.sz.toNat)
    return m :: ms

def projection (a : Archive) : List Slots := a.map fun m => columns m.row

def byName (m n : Member) : Bool := m.name ≤ n.name

def project? (rows : List Slots) : Option Archive := do
  guard (rows.length ≤ 1024)
  let a ← members? rows 16777216
  let sorted := a.mergeSort byName
  guard (decide (Tree sorted))
  return sorted

end Silmaril.Formats.Sqlite.Sqlar.Native
