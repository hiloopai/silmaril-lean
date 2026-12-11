module

public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Slots.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Tree.Defs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Matching

/-! # Installation contract for positive inductive relation groups -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Coverage
open Elaboration (World Frame Scope Rules Extension Publication)
open Core Reconstruction

variable {w v : World} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {d : Surface.Decl} {p : Publication}

/-- A premise sees positive, saturated applications of members of the
group. A conclusion argument sees only earlier globals and rule binders. -/
def clauseTrees {E} {b : Linked E w s ms rs} (u : Syntax.Reading b) :
    ClauseTrees w.frame s.visible rs
  | ⟨k, none⟩ =>
    let c := u.clauses k
    ⟨⟨b.ps, localNames (rs.get k), c.ctx, .bool, Syntax.forms (context E w s ms b.ps b.sig)⟩, c.premise.tree⟩
  | ⟨k, some j⟩ =>
    let c := u.clauses k
    let i := j.cast c.head.arity
    ⟨⟨b.ps, localNames (rs.get k), c.ctx, (b.sig c.head.rel).types i,
      Expression.Installed w s.visible b.ps⟩, (c.head.args i).tree⟩

/-- The witnesses of the adapter's existing justification, with one
exact reading of the selected clauses. Equality of frames retains the
previous lookup and runtime even if private policy fields differ. -/
structure Evidence (w v : World) (s : Scope) (d : Surface.Decl) (p : Publication) where
  policy : Rules
  enabled : w.rules = some policy
  prev : World
  same : w.frame = prev.frame
  group : Export (Adapter.environment s) prev s policy.target d
  publication : p = Adapter.publication s group.members group.rules
  advertised : Adapter.Advertised group.linked
  assignment : @Model prev.types (Adapter.fragment group.linked)
  meaning : Adapter.Interprets group.linked assignment
  after : v.frame = Adapter.frame group.linked assignment
  reading : Syntax.Reading group.linked

variable (a : Evidence w v s d p)

def transport {x y : Frame} (h : x = y) : Hom x.frag y.frag :=
  h ▸ Hom.id _

/-- Earlier symbols follow the given extension. New symbols are the
right summand in the actual installed frame. -/
def Evidence.embed (f : Extension w v) :
    Hom (a.prev.frag.sum (Adapter.fragment a.group.linked)) v.frag :=
  fun ty => Sum.elim ((transport a.same.symm).comp f.hom ty)
    ((Hom.right.comp (transport a.after.symm)) ty)

def Evidence.clauses : ClauseTrees w.frame s.visible a.group.rules :=
  a.same.symm ▸ clauseTrees a.reading

def Evidence.plan : Whole.Plan d := a.clauses.plan a.group.original

/-- Certification is at the endpoints of the actual symbol extension.
The policy checks headers, requests and publication as well as bodies. -/
def contract : Whole.Contract :=
  fun {w v} _ s d p plan => ∃ a : Evidence w v s d p, plan = a.plan

def Evidence.installation (f : Extension w v) : Whole.Installation contract f s d p :=
  ⟨a.plan, ⟨a, rfl⟩, a.clauses.trees a.group.original⟩

/-- Alignment constrains the very trees included in an installation.
One reading accounts for the entire mutually defined group. -/
def law : Whole.Contract.Law contract :=
  fun {w v f s d p} x => ∃ a : Evidence w v s d p, x = a.installation f

end Silmaril.Logic.Lem.Indreln.Source.Coverage
