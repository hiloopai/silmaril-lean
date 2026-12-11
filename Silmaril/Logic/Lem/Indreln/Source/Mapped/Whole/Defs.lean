module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Syntax.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union

/-! # Mapped inductive groups in a typed source development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped
open Core Reconstruction
open Elaboration (World Scope Extension Publication)

variable {w v : World} {s : Scope} {ts : Surface.Targets} {rs : List Surface.Relation}
  {cs : List Surface.Rule} {p : Publication} {t : Surface.Target} {level : String → Nat}

/-- Only the complete premise admits positive calls and traversals.
The conclusion arguments are ordinary operands in the preceding scope. -/
noncomputable def Group.clauseTrees (g : Scoped w s rs cs) :
    Source.Coverage.ClauseTrees w.frame s.visible cs
  | ⟨k, none⟩ =>
    let a := g.clauses k
    ⟨⟨[], localNames (cs.get k), a.locals, .bool, forms g.ctx⟩, a.body.tree g.lib⟩
  | ⟨k, some j⟩ =>
    let a := (g.clauses k).conclusion
    let i := j.cast a.arity
    ⟨⟨[], localNames (cs.get k), (g.clauses k).locals, (g.sig a.rel).types i,
      Expression.Installed w s.visible []⟩, (a.args i).tree⟩

namespace Coverage

/-- The installation is in the selected dialect. The policy observes a
frame. It need not recover the private fields of the submitting world. -/
structure Site (t : Surface.Target) (level : String → Nat) (f : Extension w v)
    (s : Scope) (ts : Surface.Targets) (rs : List Surface.Relation) (cs : List Surface.Rule) (p : Publication) where
  active : w.rules.map Elaboration.Rules.target = some t
  selected : Elaboration.selected t ts
  published : p = Adapter.publication s rs cs
  world : World
  same : w.frame = world.frame
  group : Scoped world s rs cs
  advertised : group.Advertised
  ordered : group.Ordered (level ∘ memberNames rs)
  full : Adapter.Full world.types
  codecs : group.Codecs
  represents : Represents group full codecs v.frame

variable {f : Extension w v} {d : Surface.Decl}

/-- Follow the *actual* extension for old symbols. Only the right
summand comes from the mapped policy's identification of new keys. -/
noncomputable def Site.embed (u : Site t level f s ts rs cs p) :
    Hom (u.world.frag.sum u.group.fragment) v.frag := fun ty =>
  Sum.elim ((Source.Coverage.transport u.same.symm).comp f.hom ty)
    (Hom.right.comp u.represents.choose_spec.choose ty)

theorem Site.types (u : Site t level f s ts rs cs p) : v.types = u.world.types :=
  f.types_eq.trans (congrArg Elaboration.Frame.types u.same)

/-- Evaluate the canonical symbol in the later runtime. -/
noncomputable def Site.accepts (u : Site t level f s ts rs cs p) {z : World}
    (later : Extension v z) (x : Fact u.world.types u.group.sig Fin.elim0) : Bool :=
  letI := u.world.types
  let M := (z.runtimeAt (later.types_eq.trans u.types)).reduct (u.embed.comp later.hom)
  Binders.applyPred (u.group.sig x.1).types (M _ (.inr (.rel x.1)) Fin.elim0) x.2

noncomputable def Site.trees (u : Site t level f s ts rs cs p) :
    Source.Coverage.ClauseTrees w.frame s.visible cs :=
  u.same.symm ▸ u.group.clauseTrees

/-- The checked group has no type variables, numeric size parameters
or requested search modes. Each slot therefore has a single context. -/
def contract (t : Surface.Target) (level : String → Nat) : Whole.Contract :=
  fun f s d p plan => ∃ ts rs cs, ∃ (src : d.val = .relations ts rs cs)
    (u : Site t level f s ts rs cs p), plan = u.trees.plan src

noncomputable def Site.installation (u : Site t level f s ts rs cs p) (src : d.val = .relations ts rs cs) :
    Whole.Installation (contract t level) f s d p :=
  ⟨u.trees.plan src, ⟨ts, rs, cs, src, u, rfl⟩, u.trees.trees src⟩

/-- Stronger than typing. The plan and the chosen trees come from
one resolution of the actual group in one declaration-time frame. -/
def law (t : Surface.Target) (level : String → Nat) : Whole.Contract.Law (contract t level) :=
  fun {_ _ f s d p} x => ∃ ts rs cs, ∃ (src : d.val = .relations ts rs cs)
    (u : Site t level f s ts rs cs p), x = u.installation src

def profile (t : Surface.Target) (level : String → Nat) : Whole.Profile :=
  { Whole.Profile.ordinary with install := contract t level }

def alignment (t : Surface.Target) (level : String → Nat) : Whole.Alignment (profile t level) :=
  ⟨Whole.Alignment.ordinary.code, Whole.Alignment.ordinary.ok, law t level⟩

end Coverage
end Silmaril.Logic.Lem.Indreln.Source.Mapped
