module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Adapter
public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Defs

/-! # Recover a qualified fold in the final world at its original class cutoff -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary
open Core Elaboration
open Classes.Adapter (inventory Note)
open Library.Lists.Inline.Check (Symbol)
variable {t : Surface.Target} {P : Datatype.Adapter.Prepared} {r : Elaboration.Rules}
  {fs : List Surface.File} {k : Elaboration.Key}

def definitionKey : Note → Option Elaboration.Key
  | .definition k _ => some k
  | _ => none

/-- Notes are newest first. Only the strict suffix following the most
recent definition is eligible to supply its instances. -/
inductive Prior (k : Elaboration.Key) (q : Classes.Qualified) (ns : List Note) : List Note → Prop
  | here : Prior k q ns (.definition k q :: ns)
  | later {ms n} : definitionKey n ≠ some k → Prior k q ns ms → Prior k q ns (n :: ms)

def prior? (k : Elaboration.Key) :
    (ms : List Note) → Option {z : Classes.Qualified × List Note // Prior k z.1 z.2 ms}
  | [] => none
  | n :: ns =>
    if hit : definitionKey n = some k then
      match n, hit with
      | .definition _ q, e => some ⟨(q, ns), (Option.some.inj e).symm ▸ .here⟩
      | _, _ => none
    else (prior? k ns).map fun z => ⟨z.val, .later hit z.property⟩

structure Linked (P : Datatype.Adapter.Prepared) (b : DevelopmentWith r P.types fs)
    (cls : Component (Classes.Adapter.rules t) r P.types) (k : Elaboration.Key) where
  scope : Scope
  decl : Surface.Decl
  layout : Layout P t scope decl.val
  primary : scope.key layout.clause.fn = k
  publicKey : (publicNames b.exports).Resolves k k
  installed : Job.install scope decl layout.publication ∈ b.files.jobs
  earlier : List Note
  ops : Methods b.world (inventory earlier scope.visible) scope layout.tree layout.clause
  recorded : Prior k (ops.profile.qualified layout.tree) earlier (cls.readNotes b.files.extension.rules_eq)
  fn : Symbol b.world k ops.type
  h : layout.tree.group.Realizes b.world.types
  equations : ops.Correct h fn.value

variable {b : DevelopmentWith r P.types fs} {cls : Component (Classes.Adapter.rules t) r P.types}

theorem Linked.origin (x : Linked P b cls k) : InSources fs x.scope.path x.decl.val ∧ active t x.decl.val :=
  ⟨(b.install_origin x.installed).1, (show r.target = t from cls.rules.1.symm) ▸ (b.install_origin x.installed).2.1⟩

theorem Linked.fold_eq (x : Linked P b cls k) (δ : TyEnv 1) (dm : @Val 1 b.world.types δ x.ops.profile.dict) :
    x.fn.value δ dm = x.layout.tree.run x.h δ x.ops.profile.result
      (x.ops.read δ dm x.ops.leaf.val) (x.ops.read δ dm x.ops.node.val) :=
  x.layout.tree.unique _ _ _ _ _ _ (x.equations δ dm)

/-- Compare the rechecked operations and fold against the saved body
of the exported symbol. Re-resolution alone cannot justify its value. -/
def check? (inc : Component (rules P t) r P.types) (cls : Component (Classes.Adapter.rules t) r P.types)
    (b : DevelopmentWith r P.types fs) (k : Elaboration.Key) : Option (Linked P b cls k) := do
  let ⟨z, hz⟩ ← ((publicNames b.exports).resolve default k).toOption
  if key : z = k then
    let hr := b.files.extension.rules_eq
    let hd := b.files.extension.types_eq
    let ⟨(q, ns), note⟩ ← prior? k (cls.readNotes hr)
    b.files.jobs.attach.findSome? fun
      | ⟨.install s d pub, job⟩ => do
        guard (s.path == k.dropLast)
        let x ← layout? P t s d.val
        if ok : s.key x.clause.fn = k ∧ pub = x.publication then
          let m ← (methods b.world (inventory ns s.visible) s x.tree x.clause).toOption
          if eq : q = m.profile.qualified x.tree then
            let f ← Library.Lists.Inline.Check.resolve b.world k m.type
            let _ := P.types
            let h := x.realizes P
            let i := inc.includes hr hd
            let ⟨same⟩ ← f.check b.world.symbolEq (m.body i.hom h)
            return ⟨s, d, x, ok.1, (congrArg ((publicNames b.exports).Resolves k) key).mp hz, ok.2 ▸ job,
              ns, m, eq ▸ note, f, hd.symm ▸ h, same ▸ m.correct i h⟩
          else none
        else none
      | _ => none
  else none

end Silmaril.Logic.Lem.Recursion.Nominal.Binary
