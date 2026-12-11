module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Adapter
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Recovering a complete group from any of its public names -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual
open Core Elaboration
variable {a : Family} {s : Scope} {w v z : World} {b : Code w.frag a} {h : a.G.Realizes w.types}

/-- The same original expressions and equations apply through a client. -/
def Exports.after (u : Exports w.frame v.frame s b h) (e : Extension v z) : Exports w.frame z.frame s b h where
  same := e.types_eq.trans u.same
  symbol i := e.hom _ (u.symbol i)
  found i := e.lookup (u.found i)
  equations δ :=
    (congrArg (fun M : @Model w.types v.frag =>
      b.Equations δ w.runtime h Collect.standard (table δ M u.symbol)) (e.runtimeAt_reduct u.same)).mpr
        (u.equations δ)

theorem Exports.unique (u : Exports w.frame v.frame s b h) (δ : TyEnv 0) :
    table δ (v.runtimeAt u.same) u.symbol = b.run δ w.runtime h :=
  b.unique δ w.runtime h _ (u.equations δ)

variable (P : Datatype.Adapter.Prepared) (r : Elaboration.Rules)

/-- Only recursive jobs publishing source scheme keys need inversion.
Expression policies may be extended freely. -/
def Owns : Prop :=
  ∀ w s loc ts bs (p : Publication) v, p.schemeKeys ≠ [] →
    let d := ⟨loc, .value (.recursive ts bs)⟩
    ¬r.declaration w s d p v ∧ (∀ cs, r.declarationStep w s d p v cs → Step P r.target w s d p v cs)

theorem owns (t : Surface.Target) : Owns P (rules P t) :=
  fun _ _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩

variable {P r} {D : TypeModel} {fs : List Surface.File} (dev : DevelopmentWith r D fs) (k : Elaboration.Key)

/-- Computational evidence consisting solely of a public resolution
and the original recursive job in the linked files. -/
structure Site where
  scope : Scope
  loc : Surface.Span
  ts : Surface.Targets
  bs : List (Surface.Binding Surface.Expr)
  pub : Publication
  job : Job.install scope ⟨loc, .value (.recursive ts bs)⟩ pub ∈ dev.files.jobs
  keys : pub.schemeKeys ≠ []
  member : k ∈ pub.values.map scope.key
  publicKey : (publicNames dev.exports).Resolves k k

def site? : Option (Site dev k) := do
  let hit ← ((publicNames dev.exports).resolve default k).toOption
  if eq : hit.val = k then
    dev.files.jobs.attach.findSome? fun
      | ⟨.install s ⟨loc, .value (.recursive ts bs)⟩ pub, job⟩ =>
        if h : pub.schemeKeys ≠ [] ∧ k ∈ pub.values.map s.key then
          some ⟨s, loc, ts, bs, pub, job, h.1, h.2, (congrArg ((publicNames dev.exports).Resolves k) eq).mp hit.property⟩
        else none
      | _ => none
  else none

variable {dev k} (aSite : Site dev k)
abbrev Site.node : Surface.DeclNode := .value (.recursive aSite.ts aSite.bs)

theorem Site.origin : InSources fs aSite.scope.path aSite.node ∧ active r.target aSite.node :=
  ⟨(dev.install_origin aSite.job).1, (dev.install_origin aSite.job).2.1⟩

/-- All members are simultaneous. Recovered expressions have individual
lowering proofs under the composite policy in the original world. -/
structure Linked (P : Datatype.Adapter.Prepared) where
  layout : Layout P r.target aSite.scope aSite.node
  index : layout.family.Id
  key : layout.family.key aSite.scope index = k
  publication : aSite.pub = layout.publication
  before : World
  extension : Extension before dev.world
  terms : layout.Terms before.frag
  lowered : ∀ i c, (layout.premise terms i c).Lowered (w := before)
  realization : layout.family.G.Realizes before.types
  imports : ∀ i, (layout.family.member i).imported before.frame
  mapping : Mapping layout.family before.frame
  exports : Exports before.frame dev.world.frame aSite.scope (layout.code terms) realization

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual
