module

public import Silmaril.Apps.Sqlar.FlatFiles

/-! Install phases for one explicit top-level directory and direct regular
children. This model is separate from executable admission. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.OneDir
open Formats.Sqlite.Sqlar

/-- Spell out both the components used by the adapter and the literal
slash prefixes used by the functional footprint. -/
def Profile (d : Member) (xs : Archive) : Prop :=
  OneFile.Flat d.name ∧ '/' ∉ d.name.toList ∧ d.content = .directory ∧ ∀ m ∈ xs,
    ∃ leaf b, m.name.splitOn "/" = [d.name, leaf] ∧
      m.name = d.name ++ "/" ++ leaf ∧ '/' ∉ leaf.toList ∧ m.content = .file b

def isDir (old : Cache) (k : String) : Bool :=
  match old k with
  | some ⟨_, _, .directory, _⟩ => true
  | _ => false

def parents (parts : List String) : List String :=
  (List.range (parts.length - 1)).map fun i => String.intercalate "/" (parts.take (i + 1))

structure Phases where
  top : List String
  mkdir : List String
  files : List String
  finalize : List String
  deriving DecidableEq

/-- Model the top and directory sets, the stable non-link-first loop (the
directory iteration has no write), and reverse order on explicit directories. -/
def phases (old : Cache) (keys : List String) : Phases :=
  let top := (keys.map fun k => (k.splitOn "/").headD "").eraseDups
  let dirs := (keys.flatMap fun k =>
    parents (k.splitOn "/") ++ if isDir old k then [k] else []).eraseDups.mergeSort
  let files := (FlatFiles.order old keys).filter fun k => !isDir old k
  ⟨top, dirs, files, (dirs.filter keys.contains).reverse⟩

structure Ready (old : Cache) (d : Member) (xs : Archive) : Prop where
  layout : phases old ((d :: xs).map Member.name) =
    ⟨[d.name], [d.name], xs.map Member.name, [d.name]⟩
  unique : ((d :: xs).map Member.name).Nodup
  directory : d.content = .directory ∧
    ∃ packed, old d.name = some ⟨d.row.mode, d.row.mtime, .directory, packed⟩
  children : ∀ m ∈ xs, ∃ b packed, m.content = .file b ∧
    old m.name = some ⟨m.row.mode, m.row.mtime, .file b, packed⟩

/-- Sample stopping points. A partial directory mtime is unobserved, including
changes caused by child creation and timestamps clamped by the host. -/
inductive Finalize where
  | chmodError
  | timeError
  | installed

inductive Stage where
  | beforeCreate
  | firstWriteError (bytes : Nat)
  | finalize (progress : Finalize)

def privateDir : Node := ⟨.directory, some 448, none⟩

def mkdir (fs : Vfs) (k : String) : Vfs :=
  fun n => if n = k ∧ (fs k).isNone then some privateDir else fs n

def file (old : Cache) (s : OneFile.Progress) (fs : Vfs) (k : String) : Vfs :=
  match old k with
  | some ⟨mode, t, .file b, _⟩ => OneFile.applyAt fs k (OneFile.steps b mode t s)
  | _ => fs

/-- Chmod precedes timestamp setting and readback. -/
def metadata (old : Cache) (s : Finalize) (fs : Vfs) (k : String) : Vfs :=
  match old k with
  | some ⟨mode, t, .directory, _⟩ => fun n =>
    if n = k then
      let chmod := OneFile.step (fs k) (.chmod (mode &&& 511))
      match s with
      | .chmodError => fs k
      | .timeError => chmod
      | .installed => OneFile.step chmod (.mtime t)
    else fs n
  | _ => fs

def run (old : Cache) (fs : Vfs) (reserved keys : List String) (s : Stage) : Vfs :=
  let l := phases old keys
  if !FlatFiles.free fs reserved l.top then fs else
  let created := l.mkdir.foldl mkdir fs
  match s with
  | .beforeCreate => fs
  | .firstWriteError n => (l.files.take 1).foldl (file old (.writeError n)) created
  | .finalize progress =>
    let written := l.files.foldl (file old .installed) created
    l.finalize.foldl (metadata old progress) written

end Silmaril.Apps.Sqlar.OneDir
