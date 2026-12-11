module
public import Silmaril.Formats.Sqlite.Integrity.Rootless.Defs

/-! SQLite 3.54.1 diagnostic projection. These observations carry no strict
ownership verdict. See the README for supported failures and ordering. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Rootless.Reference

open BTree.Wire.Tree (Assembly Limits)
open WholeImage (Stop)

inductive Atom where
  | largest (claimed stored : Nat)
  | root (page : Nat) (stored : File.PointerEntry)
  | rightChild (root page : Nat) (stored : File.PointerEntry)
  | unused (page : Nat)
  | logical (issue : Report.Issue)
  deriving DecidableEq, Repr

def Atom.global : Atom → Bool
  | .largest .. | .root .. | .unused .. => true
  | _ => false

def Atom.shared : Atom → Bool
  | .logical issue => issue.shared
  | _ => true

structure Trace where
  roots : List Nat
  findings : List Atom
  deriving DecidableEq, Repr

/-- The first root is interpreted as a partial-check marker only when zero. -/
def Trace.visible (t : Trace) : List Atom :=
  if t.roots.head? = some 0 then t.findings.filter (!·.global) else t.findings

def project : Profile → List Atom → List Atom
  | .full, xs => xs
  | .quick, xs => xs.filter Atom.shared

def cap : Report.Budget → List Atom → List Atom
  | .unlimited, xs => xs
  | .limited n, xs => xs.take (Report.effective n)

def observe (p : Profile) (b : Report.Budget) (t : Trace) : List Atom :=
  cap b (project p t.visible)

def pointerCode : File.PointerKind → Nat
  | .root => 1 | .free => 2 | .firstOverflow => 3 | .nextOverflow => 4 | .btreeChild => 5

def mismatch (page kind parent : Nat) (stored : File.PointerEntry) : String :=
  s!"Bad ptr map entry key={page} expected=({kind},{parent}) got=({pointerCode stored.kind},{stored.parent})"

def Atom.message : Atom → String
  | .largest n h => s!"max rootpage ({n}) disagrees with header ({h})"
  | .root n entry => mismatch n 1 0 entry
  | .rightChild r n entry => s!"Tree {r} page {r} right child: " ++ mismatch n 5 r entry
  | .unused n => (Report.Issue.ownership (.neverUsed n)).message
  | .logical i => i.message

def Atom.physical : Atom → Bool
  | .logical _ => false
  | _ => true

/-- Render only after limiting atoms. Several errors can occupy one SQL row. -/
def rows (xs : List Atom) : List String :=
  if xs.isEmpty then ["ok"]
  else
    let physical := xs.takeWhile Atom.physical
    let logical := (xs.dropWhile Atom.physical).map Atom.message
    if physical.isEmpty then logical
    else ("*** in database main ***\n" ++ String.intercalate "\n" (physical.map Atom.message))
      :: logical

/-- Fresh small tblHash before rehash. Triggers have no slot. A view has
a zero slot. Group each explicit index with its owning table. -/
def rootList (catalog : List SchemaRow) : List Nat :=
  let reversed := catalog.reverse
  (reversed.flatMap fun r =>
    if r.type == "view" then [0]
    else if r.type == "table" then
      let indexes := reversed.filter fun i => i.type == "index" && decide (SameName i.tableName r.name)
      r.rootPage :: indexes.map (·.rootPage)
    else []) ++ [1]

/-- Only render failures with known traversal order and diagnostic context.
Every other child entry has to agree, including those deeper in the tree. -/
def treeFindings (image : File.Image) (tree : Assembly) : Except Stop (List Atom) := do
  let edges := WholeImage.parentEdges tree
  let right := ((edges.filter (·.parent == tree.root)).getLast?).map (·.child)
  let mut xs := []
  for item in PointerMap.treeEntries (fun _ => edges) tree.treeClaim do
    if item.page != 1 then
      let some got := File.pointerEntry? image item.page
        | throw (.unsupported "undecodable map entry")
      if got != item.entry then
        if item.page == tree.root then xs := .root item.page got :: xs
        else if right == some item.page then
          xs := .rightChild tree.root item.page got :: xs
        else throw (.unsupported "child diagnostic context")
  return xs.reverse

variable {file : Bytes} {limits : Limits}

/-- Keep global findings even when the leading view will hide them. Refuse
overlaps and unmodeled failures before any observation or truncation. -/
def physical (s : Source file limits) (roots : List Nat) : Except Stop (List Atom) := do
  let image := s.free.image
  let frame := Ownership.Frame.ofImage image
  let claims := s.claims
  let live := roots.filter (· != 0)
  unless decide frame.Admitted && decide (live.Perm (claims.trees.map (·.root))) do
    throw (.unsupported "reference roots")
  let unused ← (Ownership.scan frame claims).mapM fun
    | .neverUsed n => pure (Atom.unused n)
    | _ => throw (.unsupported "reference ownership order")
  if !image.header.autoVacuum then return unused
  let edges := WholeImage.edgesOf s.trees
  unless decide (PointerMap.WellLinked claims edges) do throw (.pointerMap .links)
  for item in PointerMap.expected claims edges do
    if item.entry.kind != .root && item.entry.kind != .btreeChild then
      unless decide (item.Matches image) do throw (.unsupported "freelist or overflow map diagnostic")
  let largest := PointerMap.largestRoot claims
  let header := image.header.largestRoot
  let groups ← live.mapM fun root => do
    let some tree := s.trees.find? (·.root == root) | throw .catalog
    treeFindings image tree
  return (if largest == header then [] else [.largest largest header]) ++ groups.flatten ++ unused

def trace (schema : Schema) (s : Source file limits) : Except Stop Trace := do
  let l ← interpret schema s
  if l.tables.any (fun t => t.indexes.length > 1) then throw (.unsupported "reference index order")
  let roots := rootList l.rows
  let findings ← physical s roots
  return ⟨roots, findings ++ l.trace.map Atom.logical⟩

def scan (schema : Schema) (file : Bytes) (limits : Limits := {}) : Except Stop Trace := do
  trace schema (← prepare file limits)

/-- SQL diagnostics only. An empty observation can coexist with a strict
ownership error. Unsupported cases and resource failure remain errors. -/
def run (schema : Schema) (file : Bytes) (p : Profile)
    (b : Report.Budget := .limited Report.defaultLimit) (limits : Limits := {}) :
    Except Stop (List Atom) :=
  (scan schema file limits).map (observe p b)

end Silmaril.Formats.Sqlite.Integrity.Rootless.Reference
