module

public import Silmaril.Logic.Lem.Reconstruction.Files
public import Silmaril.Logic.Lem.Reconstruction.Whole.Syntax
public import Silmaril.Logic.Lem.Reconstruction.Whole.Jobs

/-! # Typed source syntax along an existing file schedule -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration
variable {w v : World} {reg out : Registry} {t : Surface.Target} {f : Surface.File} {fs : List Surface.File}

/-- The two checks are independent. Script typing alone may use an
opaque installed expression rule or a declaration with no premises. -/
def FileTyped (P : Profile) (t : Surface.Target) (reg : Registry) (f : Surface.File) (a : File w v) : Prop :=
  a.Typed t reg f ∧ AllTyped P a.script

structure FileTree (P : Profile) (t : Surface.Target) (reg : Registry) (f : Surface.File) (a : File w v) where
  checked : a.Typed t reg f
  block : Block t (fileScope reg w f a.name) f.decls a.finalScope a.jobs
  trees : Trees P a.script

/-- Keep the file name and text. Rebuild its declaration tree from
the decorated blocks, independently of the final scope. -/
def FileTree.erase {P a} (x : FileTree P t reg f (a : File w v)) : Surface.File :=
  ⟨f.filename, f.source, x.block.erase⟩

def ChainTyped (P : Profile) (t : Surface.Target) {reg w fs out v} : Chain reg w fs out v → Prop
  | .nil .. => True
  | .cons (f := f) a tail => FileTyped P t reg f a ∧ ChainTyped P t tail

def ChainTree (P : Profile) (t : Surface.Target) {reg w fs out v} : Chain reg w fs out v → Type 2
  | .nil .. => PUnit
  | .cons (f := f) a tail => FileTree P t reg f a × ChainTree P t tail

def ChainTree.erase {P t reg w fs out v} (a : Chain reg w fs out v) : ChainTree P t a → List Surface.File :=
  match a with
  | .nil .. => fun _ => []
  | .cons _ tail => fun x => x.1.erase :: ChainTree.erase tail x.2

def ChainTree.schedule {P t reg w fs out v} (a : Chain reg w fs out v) :
    ChainTree P t a → List (Surface.Decl × Job) :=
  match a with
  | .nil .. => fun _ => []
  | .cons _ tail => fun x => x.1.block.schedule ++ ChainTree.schedule tail x.2

structure FileAt (P : Profile) (t : Surface.Target) (file : Surface.File) where
  imports : Registry
  before : World
  after : World
  issued : File before after
  syntaxTree : FileTree P t imports file issued

/-- Access by dependency-order index retains the file's incoming
registry and both worlds, including files with no semantic jobs. -/
def ChainTree.get {P reg w fs out v} (a : Chain reg w fs out v) :
    ChainTree P t a → (i : Fin fs.length) → FileAt P t (fs.get i) :=
  match a with
  | .nil .. => fun _ i => i.elim0
  | .cons b tail => fun x i => Fin.cases ⟨reg, w, _, b, x.1⟩ (ChainTree.get tail x.2) i

def ChainTree.append {P t reg mid out w u v xs ys} (a : Chain reg w xs mid u) :
    (b : Chain mid u ys out v) →
    ChainTree P t a → ChainTree P t b → ChainTree P t (a.append b) :=
  match a with
  | .nil .. => fun _ _ y => y
  | .cons _ more => fun b x y => (x.1, ChainTree.append more b x.2 y)

def BatchTyped (P : Profile) (t : Surface.Target) (inputs : List Surface.File) (b : Batch reg w) : Prop :=
  inputs.Perm b.order ∧ ChainTyped P t b.chain

structure BatchTree (P : Profile) (t : Surface.Target) (inputs : List Surface.File) (b : Batch reg w) where
  perm : inputs.Perm b.order
  files : ChainTree P t b.chain

def BatchTree.append {P xs ys} {a : Batch reg w} {b : Batch a.exports a.world}
    (x : BatchTree P t xs a) (y : BatchTree P t ys b) : BatchTree P t (xs ++ ys) (a.append b) :=
  ⟨x.perm.append y.perm, ChainTree.append a.chain b.chain x.files y.files⟩

end Silmaril.Logic.Lem.Reconstruction.Whole
