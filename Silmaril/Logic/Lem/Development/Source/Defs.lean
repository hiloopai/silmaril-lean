module

public import Silmaril.Logic.Lem.Development.Definitions.Thms
public import Silmaril.Logic.Lem.Development.Primitives.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Read obligations from the linker's checked history -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core
open Elaboration (World Extension Primitives Claim Build)

variable {u v : World}

def runtime (u : World) : Interpretation u.frag := ⟨u.types, u.runtime⟩

def generic (u : World) (I : TypeModel) : Interpretation u.frag := ⟨I, @u.model I⟩

def fixed (u : World) : Contract u.frag := ⟨{runtime u}, ∅⟩

/-- For the stock linker, the standard data and list interpretations
are available for every nominal type model. -/
def standard (u : World) : Contract u.frag :=
  ⟨Set.range (generic u), ∅⟩

/-- Semantic obligations of an installed primitive batch. The default
checks the reference on the actual preceding runtime. A policy admitting
other interpretations must specify their import contract explicitly. -/
abbrev InstallPolicy := ∀ {w : World} (p : Primitives w), Contract (w.install p).frag

def pinned : InstallPolicy :=
  fun {w} p => ⟨{join (runtime w) p.reference}, ∅⟩

/-- Read the actual definition bodies, scheme instances and installed
batches, in order. There is no parsing or inference in this fold. -/
def follow (P : InstallPolicy) {u v : World} (e : Extension u v) (C : Contract u.frag) :
    Contract v.frag :=
  match e with
  | .id _ | .note .. | .replace .. => C
  | .add _ _ _ t .. => C.define (Elaboration.define t)
  | .install _ p _ => C.extend Hom.left (P p)
  | .comp a b => follow P b (follow P a C)

def step (e : Extension u v) (C : Contract u.frag) (A : Contract v.frag)
    (data : u.data.comp e.hom = v.data) (lists : u.lists.comp e.hom = v.lists) :
    Embedding ⟨u, C⟩ ⟨v, C.extend e.hom A⟩ where
  hom := e.hom
  injective := e.injective
  names _ _ := e.lookup
  families _ _ := e.family
  data := data
  lists := lists
  laws _ hp := Or.inl ⟨_, hp, rfl⟩
  imports _ hp := hp.1

def inclusion (P : InstallPolicy) {u v : World} (e : Extension u v) (C : Contract u.frag) :
    Embedding ⟨u, C⟩ ⟨v, follow P e C⟩ :=
  match u, v, e with
  | _, _, .id _ => .id _
  | _, _, .note w _ | _, _, .replace w _ _ =>
    { Embedding.id ⟨w, C⟩ with hom := Hom.id _ }
  | _, _, .add w k s t h g => step (.add w k s t h g) C (definitions (Elaboration.define t)) rfl rfl
  | _, _, .install w p h => step (.install w p h) C (P p) rfl rfl
  | _, _, .comp a b => (inclusion P a C).comp (inclusion P b (follow P a C))

/-- Does the checked history introduce any primitive batch?
An adapter job can also return ordinary definitions or only metadata. -/
def installs {u v : World} (e : Extension u v) : Bool :=
  match e with
  | .install .. => true
  | .id .. | .add .. | .note .. | .replace .. => false
  | .comp a b => installs a || installs b

/-- To cover *all* permitted imports, every reachable installation needs
a fresh table at the carriers of each admitted preceding interpretation. -/
def Covers (P : InstallPolicy) {u v : World} (e : Extension u v) (C : Contract u.frag) : Prop :=
  match e with
  | .id _ | .note .. | .replace .. | .add .. => True
  | .install _ p _ => ∀ M ∈ C.admitted, ∃ a, join M a ∈ (P p).admitted
  | .comp a b => Covers P a C ∧ Covers P b (follow P a C)

variable {t : Surface.Target} {fs : List Surface.File} {reg : Elaboration.Registry}

/-- Imported declarations use the previously checked contract. -/
def linked (a : Build t reg u fs) (P : InstallPolicy) (C : Contract u.frag) : Signature :=
  ⟨a.world, follow P a.files.extension C⟩

/-- A source definition contributes its own checked equation to the
final presentation, even when imported primitives vary. -/
def Presents (S : Signature) (k : Elaboration.Key) (ns : Elaboration.Namespace)
    (spec : Option Elaboration.Signature) (rhs : Surface.Expr) : Prop :=
  ∃ (w : World) (sig : Elaboration.Signature)
    (b : Elaboration.Checked w ns sig.params [] Fin.elim0 rhs.val sig.result)
    (tail : Extension (w.extend k sig.scheme b.term (Elaboration.Shape.exportKey w ns spec rhs sig)) S.world),
    w.lookup k = none ∧ Elaboration.Admitted w ns rhs.val spec sig b.term ∧
    S.world.lookup k = some ⟨sig.scheme, tail.hom _ (.inr .fresh)⟩ ∧
    Lem.ToHOL.family.map tail.hom (definition (Elaboration.define b.term) sig.scheme .fresh) ∈
      S.contract.laws

def closed (a : Elaboration.Development t fs) :=
  linked a pinned (standard World.initial)

def adapted {r : Elaboration.Rules} {I : TypeModel} (a : Elaboration.DevelopmentWith r I fs) :=
  linked a pinned (fixed (World.start r I))

/-- Exactly the term and source evidence returned by the linker's name lookup. -/
def assertion (p : Claim v) : Sentence v.frag := p.term.close

def named (a : Build t reg u fs) (k : Elaboration.Key) : Option (Sentence a.world.frag) :=
  (a.claim? k).map assertion

end Silmaril.Logic.Lem.Development
