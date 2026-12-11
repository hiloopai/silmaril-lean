module

public import Silmaril.Logic.Lem.Reconstruction.Language.Jobs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms

/-! # Independent and linked source files with exact scopes and exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Elaboration

/-- Choose the source selection and initial type names only. Even an
adapted scope needs no policy, primitive table, model or emitted code. -/
structure Selection where
  target : Surface.Target
  builtin : Option Publication := none

def Selection.scope (a : Selection) (reg : Registry) (src : Surface.File) (name : String) : Scope :=
  let s := startScope reg src name
  let seed := a.builtin.getD {}
  let symbols : Elaboration.Symbols := {types := seed.types.map (fun c => (c.name, c)), typeBindings := seed.typeBindings}
  {s with adapted := a.builtin.isSome, builtins := seed.typeNames,
          sourceFile := some src, block := src.decls, remaining := src.decls,
          undefinedKeys := if a.builtin.isSome then Unavailable.sites a.target [name] [] src.decls else []
          visible := .table [] [] s.visible.modules symbols}

/-- A file proposes only a structural interface and the jobs from its
layout. The store before and after the file is indexed separately. -/
structure Outline where
  name : String
  finalScope : Scope
  jobs : List Job

def Outline.register (b : Outline) (reg : Registry) : Registry :=
  (b.name, ⟨b.finalScope.exports, accessible reg b.finalScope.requests,
    b.jobs.flatMap NameRestriction.introduced⟩) :: reg

structure Boundary (reg : Registry) (src : Surface.File) (b : Outline) : Prop where
  named : moduleName src = some b.name
  fresh : reg.lookup b.name = none
  ready : Ready reg src

/-- One original declaration. A child module must discharge its
own promises before the parent sees its published names. -/
inductive DeclTyped (t : Surface.Target) (s : Scope) (g : Store) :
    Surface.Decl → Scope → Store → Prop where
  | atomic {d z u js} : Action t s d.val z js → Whole.Route t s d js → Checks t g js u →
      DeclTyped t s g d z u
  | nest {span name body inner js u} : name.val ∉ s.modules →
      Layout t (s.enter name.val body) body inner js → Checks t g js u →
      DeclTyped t s g ⟨span, .moduleDef name body⟩ (s.leave name.val inner) u

inductive Declaration (t : Surface.Target) (s : Scope) (g : Store) : Scope → Store → Type 1 where
  | atomic {js z u} (source : Surface.Decl) : Action t s source.val z js → Whole.Route t s source js →
      Trace t g js u → Declaration t s g z u
  | nest {body inner js u} (span : Surface.Span) (name : Surface.Name) : name.val ∉ s.modules →
      Whole.Block t (s.enter name.val body) body inner js → Trace t g js u →
      Declaration t s g (s.leave name.val inner) u

namespace Declaration
variable {t : Surface.Target} {s z : Scope} {g u : Store}

def source : Declaration t s g z u → Surface.Decl
  | .atomic d .. => d
  | .nest span x _ b _ => ⟨span, .moduleDef x b.erase⟩

def jobs : Declaration t s g z u → List Job
  | .atomic (js := js) .. | .nest (js := js) .. => js

def trace (x : Declaration t s g z u) : Trace t g x.jobs u :=
  match x with
  | .atomic _ _ _ h | .nest _ _ _ _ h => h

end Declaration

def Trace.append {t g m u xs ys} : Language.Trace t g xs m → Language.Trace t m ys u →
    Language.Trace t g (xs ++ ys) u
  | .nil .., b => b
  | .cons x xs, b => .cons x (xs.append b)

def FileTyped (a : Selection) (reg : Registry) (g : Store) (src : Surface.File)
    (b : Outline) (u : Store) : Prop :=
  Boundary reg src b ∧ Layout a.target (a.scope reg src b.name) src.decls b.finalScope b.jobs ∧
    Checks a.target g b.jobs u

structure FileTree (a : Selection) (reg : Registry) (g : Store) (src : Surface.File) (b : Outline) (u : Store) where
  boundary : Boundary reg src b
  block : Whole.Block a.target (a.scope reg src b.name) src.decls b.finalScope b.jobs
  trace : Trace a.target g b.jobs u

variable {a : Selection} {reg out : Registry} {g u : Store} {b : Outline} {src : Surface.File}
    {fs : List Surface.File}

def FileTree.erase (x : FileTree a reg g src b u) : Surface.File :=
  ⟨src.filename, src.source, x.block.erase⟩

inductive ChainTyped (a : Selection) : Registry → Store → List Surface.File → Registry → Store → Prop
  | nil (reg : Registry) (g : Store) : ChainTyped a reg g [] reg g
  | cons {reg g src b u fs out v} : FileTyped a reg g src b u →
      ChainTyped a (b.register reg) u fs out v → ChainTyped a reg g (src :: fs) out v

inductive ChainTree (a : Selection) : Registry → Store → List Surface.File → Registry → Store → Type 1
  | nil (reg : Registry) (g : Store) : ChainTree a reg g [] reg g
  | cons {reg g src b u fs out v} : FileTree a reg g src b u →
      ChainTree a (b.register reg) u fs out v → ChainTree a reg g (src :: fs) out v

def ChainTree.erase {reg g fs out u} : ChainTree a reg g fs out u → List Surface.File
  | .nil .. => []
  | .cons x more => x.erase :: more.erase

def ChainTree.append {reg g fs mid v out u ys} : ChainTree a reg g fs mid v →
    ChainTree a mid v ys out u → ChainTree a reg g (fs ++ ys) out u
  | .nil .., y => y
  | .cons x xs, y => .cons x (xs.append y)

structure FileAt (a : Selection) (f : Surface.File) where
  imports : Registry
  before : Store
  outline : Outline
  after : Store
  file : FileTree a imports before f outline after

def ChainTree.get {reg g fs out u} : ChainTree a reg g fs out u → (i : Fin fs.length) → FileAt a (fs.get i)
  | .nil .., i => i.elim0
  | .cons first more, i => Fin.cases ⟨_, _, _, _, first⟩ more.get i

def Linked (a : Selection) (reg : Registry) (g : Store) (inputs : List Surface.File)
    (out : Registry) (u : Store) : Prop :=
  ∃ order, inputs.Perm order ∧ ChainTyped a reg g order out u

/-- Keep the original input list, even if the dependency order differs. -/
structure Development (a : Selection) (reg : Registry) (g : Store) (out : Registry) (u : Store) where
  inputs : List Surface.File
  order : List Surface.File
  perm : inputs.Perm order
  files : ChainTree a reg g order out u

def Development.append {mid v} (x : Development a reg g mid v) (y : Development a mid v out u) :
    Development a reg g out u :=
  ⟨x.inputs ++ y.inputs, x.order ++ y.order, x.perm.append y.perm, x.files.append y.files⟩

/-- Use the existing parser, independently of import scheduling. -/
def Parses (a : Selection) (reg : Registry) (g : Store) (sources : Sources) (out : Registry) (u : Store) : Prop :=
  ∃ fs, parseSources sources = .ok fs ∧ Linked a reg g fs out u

end Silmaril.Logic.Lem.Reconstruction.Language
