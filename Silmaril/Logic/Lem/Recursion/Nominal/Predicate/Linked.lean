module

public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Adapter

/-! # Recover the predicate and its original arms in the final runtime -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Predicate
open Core Elaboration

variable {t : Surface.Target} {w v : World} {fs : List Surface.File} {reg : Registry}
  {P : Datatype.Adapter.Prepared} {p : Program} {k : Elaboration.Key} {r : Elaboration.Rules}

/-- The two spellings (declaration and external lookup) identify the
same exported value. Every arm belongs to this particular source job. -/
structure Linked (P : Datatype.Adapter.Prepared) (b : Build t reg w fs) (k : Elaboration.Key) where
  scope : Scope
  decl : Surface.Decl
  layout : Layout P t scope decl.val
  primary : scope.key layout.name = k
  publicKey : (publicNames b.exports).Resolves k k
  installed : Job.install scope decl layout.publication ∈ b.files.jobs
  constructors : layout.program.subject.imported b.world.frame
  exports : Exports b.world.frame k layout.program

theorem Linked.origin {b : Build t reg w fs} (l : Linked P b k) :
    InSources fs l.scope.path l.decl.val ∧ active t l.decl.val :=
  ⟨(b.install_origin l.installed).1, (b.install_origin l.installed).2.1⟩

/-- A fresh comparison of the saved body avoids an exclusion premise
about other components of the policy. -/
def recover? (inc : Component (rules P t) r P.types) (hr : w.rules = some r) (hd : w.types = P.types)
    (h : p.subject.group.Realizes P.types) (k : Elaboration.Key) : Option (Exports w.frame k p) := do
  let _ := P.types
  let f ← Library.Lists.Inline.Check.resolve w k p.type
  let i := inc.includes hr hd
  let a ← argument? w p.prior
  let ⟨e⟩ ← f.check w.symbolEq (body i.hom h a)
  let g ← library? w (by simp [hr])
  let _ := w.types
  let m : p.subject.group.Realizes w.types := hd.symm ▸ h
  have eq (δ : TyEnv 0) : f.value δ = p.run δ m (a.value δ) := (congrFun e.symm δ).trans (body_value i h a δ)
  return ⟨m, f.sym, f.found, g, a, fun δ =>
    (congrArg₂ (fun ops val => p.Equations δ m ops (a.value δ) val) g.property (eq δ)).mpr
      (p.equations δ m (a.value δ))⟩

def check? (inc : Component (rules P t) r P.types) (b : DevelopmentWith r P.types fs) (k : Elaboration.Key) :
    Option (Linked P b k) := do
  let hit ← ((publicNames b.exports).resolve default k).toOption
  if key : hit.val = k then
    b.files.jobs.attach.findSome? fun
      | ⟨.install s d pub, job⟩ => do
        guard (s.path == k.dropLast)
        let x ← layout? P r.target s d.val
        if ok : s.key x.name = k ∧ pub = x.publication ∧ x.program.subject.imported b.world.frame then
          let u ← recover? inc b.files.extension.rules_eq b.files.extension.types_eq (x.realizes P) k
          return ⟨s, d, x, ok.1, (congrArg ((publicNames b.exports).Resolves k) key).mp hit.property, ok.2.1 ▸ job, ok.2.2, u⟩
        else none
      | _ => none
  else none

/-- Earlier equations still hold when the exported function is used by
a later client. All library symbols also survive by `Symbols.after`. -/
theorem Exports.after (u : Exports w.frame k p) (e : Extension w v) (δ : TyEnv 0) :
    letI := w.types
    v.lookup k = some ⟨_, e.hom _ u.fn⟩ ∧
      p.Equations δ u.h u.library.val.ops (u.prior.value δ) (v.runtimeAt e.types_eq _ (e.hom _ u.fn) δ) :=
  ⟨e.lookup u.found, (congrArg (fun M : @Model w.types w.frag =>
    p.Equations (I := w.types) δ u.h u.library.val.ops (u.prior.value δ) (M _ u.fn δ)) e.runtime_reduct).mpr (u.equations δ)⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Predicate
