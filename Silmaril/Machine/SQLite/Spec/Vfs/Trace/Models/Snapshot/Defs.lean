module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Defs

@[expose] public section

/-! # Snapshot models: optional blobs, total blobs and directory trees

The merged store `Store N = N → String → Option Bytes` (#9716) is the *optional
blob* snapshot: a path may be absent, and operations on absent paths fail with
`invalidHandle`. Two further snapshot shapes are interpreted by the same primitives
`readFile` and `writeFile`:

* `TotalStore N = N → String → Bytes`: every path holds bytes. `Store.ofTotal`
  embeds it as the subspace of optional stores where every file is present, and
  `storeStep` restricted to that subspace *is* `totalStep` (`Thms`). Off that
  subspace the two agree on every operation that touches a present file
  (`PresentAgree`); on absent files they genuinely differ.
* `Tree`: an explicit directory tree whose leaves are byte files, addressed by
  component lists. `decodePath` splits a path string at `'/'`; `encodePath`
  joins components with `'/'`. `decodePath` is injective (`encodePath` is a left
  inverse), and on component lists that are nonempty and contain no `'/'` the two
  are mutually inverse. `Store.ofTrees` views a tree per VFS name as a store and is
  an exact observational bridge: `storeStep` on the view is `treeStep` followed by
  the view.

Limits. These are snapshot models of the three data-plane operations of `Op`. They
model no file creation or deletion, directories as observable objects, links,
permissions, normalisation of `.`/`..`, or any other host filesystem behaviour;
they are not a model of an operating-system filesystem. -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

open Silmaril.Machine.SqliteVfs (Bytes)

variable {N : Type}

/-! ## Total blobs -/

/-- Every path of every VFS holds a byte file. -/
def TotalStore (N : Type) := N → String → Bytes

/-- Replace one file of a total store. -/
def TotalStore.set [DecidableEq N] (s : TotalStore N) (name : N) (path : String)
    (file : Bytes) : TotalStore N :=
  fun n p => if n = name ∧ p = path then file else s n p

/-- The store interpreter on total blobs, using the primitives of `storeStep`. -/
def totalStep [DecidableEq N] (s : TotalStore N) : (o : Op N) → o.Resp × TotalStore N
  | .read name path offset count => (readFile (s name path) offset count, s)
  | .write name path offset data =>
    (.ok (), s.set name path (writeFile (s name path) offset data))
  | .fileSize name path => (.ok (s name path).length, s)

/-- The total-blob model as a step relation. -/
def totalRel [DecidableEq N] : Step (TotalStore N) N :=
  Step.ofFun totalStep

/-- A total store as an optional store in which every file is present. -/
def Store.ofTotal (t : TotalStore N) : Store N :=
  fun n p => some (t n p)

/-- The total store agrees with the optional store on every present file. -/
def PresentAgree (s : Store N) (t : TotalStore N) : Prop :=
  ∀ n p b, s n p = some b → t n p = b

/-! ## Directory trees -/

/-- A directory tree: no entry, a byte file, or a directory mapping each component
name to a subtree (`absent` for names that are not entries). -/
inductive Tree where
  | absent
  | file (bytes : Bytes)
  | dir (child : String → Tree)

namespace Tree

/-- The file at a component path, if any. Directories are not files. -/
def lookup : Tree → List String → Option Bytes
  | .file b, [] => some b
  | .dir child, c :: cs => (child c).lookup cs
  | _, _ => none

/-- Apply `g` to the file at a component path; other trees are unchanged. -/
def modify : Tree → List String → (Bytes → Bytes) → Tree
  | .file b, [], g => .file (g b)
  | .dir child, c :: cs, g =>
    .dir (fun c' => if c' = c then (child c).modify cs g else child c')
  | t, _, _ => t

end Tree

/-- Split a path string into components at every `'/'`. Total: `""` is `[""]` and
`"/a"` is `["", "a"]`. -/
def decodePath (p : String) : List String :=
  (p.toList.splitOn '/').map String.ofList

/-- Join components with `'/'`. -/
def encodePath (cs : List String) : String :=
  String.ofList (['/'].intercalate (cs.map String.toList))

/-- One tree per VFS name, viewed as an optional-blob store through `decodePath`. -/
def Store.ofTrees (fs : N → Tree) : Store N :=
  fun n p => (fs n).lookup (decodePath p)

/-- The store interpreter on trees, using the primitives of `storeStep`. -/
def treeStep [DecidableEq N] (fs : N → Tree) : (o : Op N) → o.Resp × (N → Tree)
  | .read name path offset count =>
    match (fs name).lookup (decodePath path) with
    | none => (.error .invalidHandle, fs)
    | some b => (readFile b offset count, fs)
  | .write name path offset data =>
    match (fs name).lookup (decodePath path) with
    | none => (.error .invalidHandle, fs)
    | some _ =>
      (.ok (), fun n => if n = name then
        (fs name).modify (decodePath path) (fun b => writeFile b offset data) else fs n)
  | .fileSize name path =>
    match (fs name).lookup (decodePath path) with
    | none => (.error .invalidHandle, fs)
    | some b => (.ok b.length, fs)

/-- The tree model as a step relation. -/
def treeRel [DecidableEq N] : Step (N → Tree) N :=
  Step.ofFun treeStep

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
