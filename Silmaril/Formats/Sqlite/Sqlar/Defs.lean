module

public import Silmaril.Formats.Compression.Zlib.Basic
public import Silmaril.Formats.Sqlite.DateTime.Defs

/-! SQLAR's logical projection and checked archive operations. See
`docs/projects/databases/sqlar.md` for the adapter and filesystem contracts. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar

/-- The first four columns have already passed storage-class and UTF-8 checks. -/
inductive Data where
  | blob (stored : ByteArray)
  | text (target : String)
  | null
  deriving DecidableEq

structure Row where
  name : String
  mode : Nat
  mtime : Int
  sz : Int
  data : Data
  deriving DecidableEq

inductive Content where
  | file (bytes : ByteArray)
  | directory
  | link (target : String)
  deriving DecidableEq

def printable (s : String) : Bool :=
  s.toList.all fun c => c.toNat >= 32 && !(127 <= c.toNat && c.toNat < 160)

def component (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." && s.utf8ByteSize <= 255 &&
  !s.contains '\\' && !s.contains ':' && printable s

def relative (s : String) : Bool :=
  s.utf8ByteSize <= 4095 && (s.splitOn "/").length <= 64 && (s.splitOn "/").all component

/-- A compressed candidate is evidence only when the library decoder agrees byte for byte. -/
def fileData (bytes stored : ByteArray) : Prop :=
  stored = bytes ∨
    (stored.size < bytes.size ∧ Compression.zlibDecompress stored = some bytes)
  deriving Decidable

def represents (r : Row) : Content → Prop
  | .directory => r.mode / 4096 = 4 ∧ r.sz = 0 ∧ r.data = .null
  | .link target => r.mode / 4096 = 10 ∧ r.sz = -1 ∧ r.data = .text target ∧
      target ≠ "" ∧ target.utf8ByteSize ≤ 4095 ∧ printable target
  | .file bytes => r.mode / 4096 = 8 ∧ r.sz = bytes.size ∧
      match r.data with
      | .blob stored => fileData bytes stored
      | _ => False

instance (r : Row) (c : Content) : Decidable (represents r c) := by
  unfold represents
  split <;> first | infer_instance | (split <;> infer_instance)

def Valid (r : Row) (c : Content) : Prop :=
  relative r.name ∧ -(2^63) ≤ r.mtime ∧ r.mtime < 2^63 ∧ represents r c
  deriving Decidable

structure Member where
  row : Row
  content : Content
  valid : Valid row content

def admit (r : Row) (c : Content) : Except String Member :=
  if h : Valid r c then .ok ⟨r, c, h⟩ else .error "invalid SQLAR member"

def storage (bytes candidate : ByteArray) (compress : Bool) : ByteArray :=
  if compress && candidate.size < bytes.size then candidate else bytes

def fromDisk (name : String) (mode : Nat) (mtime : Int) (c : Content)
    (candidate : ByteArray) (compress : Bool) : Except String Member :=
  let (sz, data) : Int × Data := match c with
    | .directory => (0, .null)
    | .link target => (-1, .text target)
    | .file bytes => (bytes.size, .blob (storage bytes candidate compress))
  admit ⟨name, mode, mtime, sz, data⟩ c

abbrev Archive := List Member

def Member.name (m : Member) : String := m.row.name

def Member.isFile (m : Member) : Bool :=
  match m.content with
  | .file _ => true
  | _ => false

/-- Proper ancestors may be implicit, but may never be files or links. -/
def compatible (m n : Member) : Bool :=
  m.name != n.name &&
  (m.content == .directory || !n.name.startsWith (m.name ++ "/")) &&
  (n.content == .directory || !m.name.startsWith (n.name ++ "/"))

def Tree (a : Archive) : Prop :=
  a.length ≤ 1024 ∧ (a.map fun m => m.row.sz.toNat).sum ≤ 16777216 ∧
    a.Pairwise (fun m n => compatible m n = true)
  deriving Decidable

def targetName (name target : String) : String :=
  String.intercalate "/" ((name.splitOn "/").dropLast ++ [target])

/-- Every installed symlink must refer directly to a selected regular file. -/
def installable (a : Archive) (m : Member) : Bool :=
  match m.content with
  | .link t => relative t && a.any fun n => n.isFile && n.name == targetName m.name t
  | _ => true

inductive Op where
  | create | insert | update | list | extract | remove
  deriving DecidableEq, Repr

def Op.adds : Op → Bool
  | .create | .insert | .update => true
  | _ => false

structure Request where
  op : Op
  shell : Bool
  names : List String
  glob : Bool
  verbose : Bool
  dryrun : Bool

/-- SQLite counts the low endpoint as a literal even in a reversed range. -/
def inRanges (c : Char) : List Char → Bool
  | lo :: '-' :: hi :: rest => c == lo || (lo ≤ c && c ≤ hi) || inRanges c rest
  | x :: rest => c == x || inRanges c rest
  | [] => false

/-- Consume a bracket expression after its opening bracket. A leading ] is literal. -/
def bracket (pat : List Char) : Option ((Char → Bool) × List Char) := do
  let invert := pat.head? == some '^'
  let pat := if invert then pat.drop 1 else pat
  let close := pat.head? == some ']'
  let pat := if close then pat.drop 1 else pat
  let body := pat.takeWhile (· != ']')
  let _ :: rest := pat.drop body.length | none
  return (fun c => ((close && c == ']') || inRanges c body) != invert, rest)

/-- One dynamic programming row records matches against all prefixes of the name.
Every step consumes at least one pattern character. -/
def globMatch (pattern name : String) : Bool := Id.run do
  let chars := name.toList.toArray
  let mut pat := pattern.toList
  let mut prev := (Array.replicate (chars.size + 1) false).set! 0 true
  for _ in [:pat.length] do
    let p :: tail := pat | break
    let some (test, rest) := if p == '[' then bracket tail
      else some (fun c => p == '?' || p == c, tail) | return false
    pat := rest
    let mut next := #[p == '*' && prev[0]!]
    for i in [:chars.size] do
      next := next.push (if p == '*' then next[i]! || prev[i+1]!
        else prev[i]! && test chars[i]!)
    prev := next
  return prev[chars.size]!

def direct (q : Request) (p name : String) : Bool :=
  if q.glob && (p.contains '*' || p.contains '?' || p.contains '[') then
    globMatch p name else p == name

/-- The shell uses strlen(pattern)+1 as a SQLite substr character count. -/
def selected (q : Request) (m : Member) : Bool :=
  q.names.isEmpty || q.names.any fun p =>
    direct q p m.name || (q.shell &&
      direct q (p ++ "/") (m.name.take (p.utf8ByteSize + 1)).toString)

def unchanged (a : Archive) (m : Member) : Bool :=
  a.any fun n => n.name == m.name && n.row.mode == m.row.mode && n.row.mtime == m.row.mtime

structure Edit where
  erase : List String := []
  put : Archive := []

def Edit.keeps (e : Edit) (name : String) : Bool :=
  !(e.erase.contains name || e.put.any (fun m => m.name == name))

/-- Membership is observed independently of physical row order and rowid. -/
def Edit.apply (e : Edit) (a : Archive) : Archive :=
  a.filter (fun m => e.keeps m.name) ++ e.put

/-- Extra is the observation of unrelated tables (schema and logical rows). -/
structure Database (Extra : Type) where
  archive : Archive
  unrelated : Extra

def Database.apply {Extra : Type} (db : Database Extra) (e : Edit) : Database Extra :=
  { db with archive := e.apply db.archive }

def edits (q : Request) (a disk : Archive) : Edit :=
  match q.op with
  | .create => ⟨a.map Member.name, disk⟩
  | .insert => ⟨[], disk⟩
  | .update => ⟨[], disk.filter fun m => !unchanged a m⟩
  | .remove => ⟨(a.filter (selected q)).map Member.name, []⟩
  | _ => {}

def extracted (q : Request) (a : Archive) : Archive :=
  if q.op = .extract then a.filter (selected q) else []

/-- Names and the implicit parent directories installed beneath the supplied root. -/
def footprint (a : Archive) (name : String) : Bool :=
  a.any fun m => name == m.name || m.name.startsWith (name ++ "/")

/-- Implicit directories have no specified mtime. Symlink permissions are host-defined. -/
structure Node where
  content : Content
  permissions : Option Nat
  mtime : Option Int

def Member.node (m : Member) : Node :=
  let perms := match m.content with
    | .link _ => none
    | _ => some (m.row.mode % 512)
  ⟨m.content, perms, some m.row.mtime⟩

abbrev Vfs := String → Option Node

def Fresh (fs : Vfs) (a : Archive) : Prop :=
  ∀ name, footprint a name → fs name = none

def install (fs : Vfs) (a : Archive) (name : String) : Option Node :=
  if footprint a name then
    some (((a.find? fun m => m.name == name).map Member.node).getD
      ⟨.directory, some 448, none⟩)
  else fs name

end Silmaril.Formats.Sqlite.Sqlar
