module

public import Silmaril.Elf.Link.Storeld.SysLoader.Defs

/-! Preflight on immutable filesystem bytes, before any image has an address.
Discovery uses the insertion-ordered image table and records one table index
per reference, including references to previously loaded paths. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Preflight

open Silmaril.Process.LPS
open Silmaril.X86.Link (Blob)
open SysLoader (DigestFn)

inductive Error where
  | notFound (path : Fs.Path)
  | badPath (path : Fs.Path)
  | tooManyImages
  | malformed (path : Fs.Path)
  | hashMismatch (path : Fs.Path)
  | noEntry
  | cycle
  | binding
  deriving DecidableEq, Repr

def Error.exitCode : Error → Nat
  | .notFound _ => 127
  | _ => 126

/-- A single read of the immutable filesystem. The proofs erase when compiled. -/
structure File (digest : DigestFn) (fs : Fs.FileSystem) where
  path : Fs.Path
  bytes : List Byte
  image : Image
  hash : Digest
  present : Fs.lookup fs path = some bytes
  parsed : parse (Blob.ofBytes bytes.toArray) = some image
  valid : image.Valid (Blob.ofBytes bytes.toArray)
  hashed : digest bytes = hash

def File.blob {digest : DigestFn} {fs : Fs.FileSystem} (file : File digest fs) : Blob :=
  Blob.ofBytes file.bytes.toArray

def readFile (digest : DigestFn) (fs : Fs.FileSystem) (path : Fs.Path) :
    Except Error (File digest fs) :=
  if path.isEmpty || path.contains 0 then .error (.badPath path) else
    match h : Fs.lookup fs path with
    | none => .error (.notFound path)
    | some bytes =>
      let file := Blob.ofBytes bytes.toArray
      match hp : parse file with
      | none => .error (.malformed path)
      | some image =>
        -- This is checkStoreldWf with its successful parse retained.
        if hv : image.Valid file ∧ bytes.length < 2 ^ 63 then
          .ok ⟨path, bytes, image, digest bytes, h, hp, hv.1, rfl⟩
        else .error (.malformed path)

def authenticate (path : Fs.Path) (actual : Digest) (expected : Option Digest) : Except Error Unit :=
  if expected.isSome && expected != some actual then throw (.hashMismatch path) else pure ()

section Discovery

variable {α : Type} (pathOf : α → Fs.Path) (imageOf : α → Image) (hashOf : α → Digest)
    (read : Fs.Path → Except Error α)

/-- The search precedes the capacity check. A hit still authenticates this
request's hash, even when the image was originally loaded as the root. -/
def loadOne (images : Array α) (path : Fs.Path) (expected : Option Digest) :
    Except Error (Array α × Nat) := do
  match images.findIdx? (fun file => pathOf file == path) with
  | some i =>
    let some file := images[i]? | throw .binding
    authenticate path (hashOf file) expected
    return (images, i)
  | none =>
    if images.size ≥ maxImages then throw .tooManyImages else
      let file ← read path
      authenticate path (hashOf file) expected
      return (images.push file, images.size)

def loadRefs (images : Array α) (refs : List Ref) :
    Except Error (Array α × List Nat) := do
  match refs with
  | [] => return (images, [])
  | ref :: rest =>
    let (images, target) ← loadOne pathOf hashOf read images ref.path (some ref.hash)
    let (images, targets) ← loadRefs images rest
    return (images, target :: targets)

/-- Read the next row by index, allowing references to append to the table
while it is being traversed. Fuel bounds the number of rows processed. -/
def visit : Nat → Nat → Array α → Array (List Nat) →
    Except Error (Array α × Array (List Nat))
  | fuel, i, images, slots =>
    match images[i]? with
    | none => .ok (images, slots)
    | some file => do
      match fuel with
      | 0 => throw .tooManyImages
      | fuel + 1 =>
        let (images, targets) ← loadRefs pathOf hashOf read images (imageOf file).refs
        visit fuel (i + 1) images (slots.push targets)

def discover (root : Fs.Path) (expected : Option Digest) :
    Except Error (Array α × Array (List Nat)) := do
  let file ← read root
  authenticate root (hashOf file) expected
  visit pathOf imageOf hashOf read maxImages 0 #[file] #[]

end Discovery

abbrev Discovery (digest : DigestFn) (fs : Fs.FileSystem) :=
  Array (File digest fs) × Array (List Nat)

def preflightDiscovery (digest : DigestFn) (fs : Fs.FileSystem) :=
  discover File.path File.image File.hash (readFile digest fs)

/-- Kahn's algorithm, breaking ties in discovery order. A nonempty remainder
without a ready row is rejected. -/
def sortRows (slots : Array (List Nat)) :
    Nat → List Nat → List Nat → Except Error (List Nat)
  | fuel, pending, done =>
    match pending with
    | [] => .ok done.reverse
    | _ :: _ => do
      match fuel with
      | 0 => throw .cycle
      | fuel + 1 =>
        let some row := pending.find? (fun row =>
          (slots[row]?).any (fun targets => targets.all done.contains)) | throw .cycle
        sortRows slots fuel (pending.erase row) (row :: done)

def sort (slots : Array (List Nat)) : Except Error (List Nat) :=
  sortRows slots slots.size (List.range slots.size) []

variable {digest : DigestFn} {fs : Fs.FileSystem}

/-- The CPU-independent part of a closure node. The original index identifies
its row in the upstream image table. Targets have been translated into
topological indices. -/
structure Row (digest : DigestFn) (fs : Fs.FileSystem) where
  original : Nat
  file : File digest fs
  targets : List Nat

def Row.toNode (row : Row digest fs) (base : Word) : Node :=
  ⟨row.file.blob, row.file.image, row.file.hash, row.targets, base⟩

structure Layout (digest : DigestFn) (fs : Fs.FileSystem) where
  rows : Array (Row digest fs)
  root : Fin rows.size
  bfsOrder : List (Fin rows.size)

abbrev Layout.Index (data : Layout digest fs) := Fin data.rows.size

def Layout.row (data : Layout digest fs) (i : data.Index) : Row digest fs := data.rows[i]

def Layout.resolve (data : Layout digest fs) (i : data.Index) (slot : Nat) :
    Option data.Index := do
  let target ← (data.row i).targets[slot]?
  if h : target < data.rows.size then some ⟨target, h⟩ else none

def Layout.toClosure (data : Layout digest fs) (bases : data.Index → Word) : Closure :=
  ⟨Array.ofFn (fun i => (data.row i).toNode (bases i)), ⟨data.root, by simp⟩⟩

def Layout.closureIndex (data : Layout digest fs) (bases : data.Index → Word)
    (i : data.Index) : (data.toClosure bases).Index :=
  ⟨i.val, by simp [toClosure]⟩

def Layout.closureOrder (data : Layout digest fs) (bases : data.Index → Word) :
    List (data.toClosure bases).Index :=
  data.bfsOrder.map (data.closureIndex bases)

def Layout.SpanLayout (data : Layout digest fs) (bases : data.Index → Word) : Prop :=
  (∀ i, (bases i).toNat % pageSize = 0) ∧
  (∀ i, (bases i).toNat + (data.row i).file.image.maxEnd ≤ 2 ^ 64) ∧
  ∀ i j, i ≠ j → apart (bases i).toNat (data.row i).file.image.maxEnd
    (bases j).toNat (data.row j).file.image.maxEnd

def Layout.Valid (data : Layout digest fs) (rootPath : Fs.Path) (expectedRoot : Option Digest) : Prop :=
  data.rows.size ≤ maxImages ∧
  (data.row data.root).file.path = rootPath ∧
  (data.row data.root).file.image.header.entry ≠ 0 ∧
  (expectedRoot = none ∨ expectedRoot = some (data.row data.root).file.hash) ∧
  data.bfsOrder.Nodup ∧ (∀ i, i ∈ data.bfsOrder) ∧
  (∀ i, ((data.row i).file.image.name : Fs.Path) = (data.row i).file.path) ∧
  (∀ i j, (data.row i).file.image.name = (data.row j).file.image.name → i = j) ∧
  (∀ i, (data.row i).targets.length = (data.row i).file.image.refs.length) ∧
  (∀ i, ∀ slot : Fin (data.row i).file.image.refs.length,
    let ref := (data.row i).file.image.refs[slot]
    ∃ j : data.Index, data.resolve i slot = some j ∧ j.val < i.val ∧
      ref.path = (data.row j).file.image.name ∧ ref.hash = (data.row j).file.hash) ∧
  ∀ i, ∀ imp ∈ (data.row i).file.image.imports,
    ∃ j : data.Index, data.resolve i imp.slot = some j ∧
      ∃ exp ∈ (data.row j).file.image.exports,
        imp.name = exp.name ∧ imp.offset = (data.row j).file.image.metadata.vaddr + exp.offset

instance (data : Layout digest fs) (rootPath : Fs.Path) (expectedRoot : Option Digest) :
    Decidable (data.Valid rootPath expectedRoot) := by
  unfold Layout.Valid
  dsimp
  infer_instance

/-- How the retained BFS order and slot targets read in upstream coordinates. -/
def Layout.bindings (data : Layout digest fs) : List (Fs.Path × List (Option Nat)) :=
  data.bfsOrder.map fun i =>
    ((data.row i).file.path, (data.row i).targets.map fun j => (data.rows[j]?).map Row.original)

def discoveryBindings (discovery : Discovery digest fs) : List (Fs.Path × List (Option Nat)) :=
  (List.finRange discovery.1.size).map fun i =>
    (discovery.1[i].path, (discovery.2[i.val]?.getD []).map some)

structure PreflightCert (digest : DigestFn) (fs : Fs.FileSystem) (rootPath : Fs.Path)
    (expectedRoot : Option Digest) extends Layout digest fs where
  discovery : Discovery digest fs
  discovered : preflightDiscovery digest fs rootPath expectedRoot = .ok discovery
  valid : toLayout.Valid rootPath expectedRoot
  bindings : toLayout.bindings = discoveryBindings discovery

abbrev PreflightCert.Index {rootPath : Fs.Path} {expectedRoot : Option Digest}
    (cert : PreflightCert digest fs rootPath expectedRoot) := cert.toLayout.Index

abbrev PreflightCert.toClosure {rootPath : Fs.Path} {expectedRoot : Option Digest}
    (cert : PreflightCert digest fs rootPath expectedRoot) := cert.toLayout.toClosure

abbrev PreflightCert.closureOrder {rootPath : Fs.Path} {expectedRoot : Option Digest}
    (cert : PreflightCert digest fs rootPath expectedRoot) := cert.toLayout.closureOrder

abbrev SpanLayout {rootPath : Fs.Path} {expectedRoot : Option Digest}
    (cert : PreflightCert digest fs rootPath expectedRoot) := cert.toLayout.SpanLayout

def makeLayout (found : Discovery digest fs) : Except Error (Layout digest fs) := do
  let order ← sort found.2
  let target := fun row => order.idxOf? row
  let sorted ← order.mapM fun row => do
    let some file := found.1[row]? | throw .binding
    let some refs := found.2[row]? | throw .binding
    let targets ← refs.mapM fun slot => do
      let some index := target slot | throw .binding
      pure index
    return (⟨row, file, targets⟩ : Row digest fs)
  let rows := sorted.toArray
  let index := fun row => do
    let n ← target row
    if h : n < rows.size then some (⟨n, h⟩ : Fin rows.size) else none
  let some root := index 0 | throw .binding
  if rows[root].file.image.header.entry = 0 then throw .noEntry
  let bfsOrder ← (List.range found.1.size).mapM fun row => do
    let some i := index row | throw .binding
    pure i
  return ⟨rows, root, bfsOrder⟩

def check (digest : DigestFn) (fs : Fs.FileSystem) (rootPath : Fs.Path)
    (expectedRoot : Option Digest) : Except Error (PreflightCert digest fs rootPath expectedRoot) :=
  match h : preflightDiscovery digest fs rootPath expectedRoot with
  | .error e => .error e
  | .ok found => do
    let layout ← makeLayout found
    if hv : layout.Valid rootPath expectedRoot then
      if hb : layout.bindings = discoveryBindings found then
        return ⟨layout, found, h, hv, hb⟩
      else throw .binding
    else throw .binding

end Silmaril.Elf.Link.Storeld.Preflight
