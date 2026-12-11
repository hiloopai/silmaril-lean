module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Adapter

/-! # Recover the original clause and both symbols after linking -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {r : Elaboration.Rules}
  {w v : World} {fs : List Surface.File} {reg : Registry} {a : Tree} {k : Elaboration.Key}

/-- Public spelling, actual original clause, canonical keys and joint
equations in the *final* runtime. No exclusion of other policies is needed. -/
structure Linked (P : Datatype.Adapter.Prepared) (b : Build t reg w fs) (k : Elaboration.Key) where
  scope : Scope
  decl : Surface.Decl
  layout : Layout P scope decl.val t
  primary : scope.key layout.name = k
  publicKey : (publicNames b.exports).Resolves k k
  installed : Job.install scope decl {values := [layout.name]} ∈ b.files.jobs
  exports : Exports b.world.frame k layout.tree

theorem Linked.origin {b : Build t reg w fs} (l : Linked P b k) :
    InSources fs l.scope.path l.decl.val ∧ active t l.decl.val :=
  ⟨(b.install_origin l.installed).1, (b.install_origin l.installed).2.1⟩

/-- Optimized checks can refuse, but only the saved body at the same
scheme, layout and symbol identity supplies the fold equation. -/
def recover? (inc : Component (rules P t) r P.types) (hr : w.rules = some r) (hd : w.types = P.types)
    (h : a.group.Realizes P.types) (k : Elaboration.Key) : Option (Exports w.frame k a) := do
  let _ := P.types
  let f ← Library.Lists.Inline.Check.resolve w k a.type
  let i := inc.includes hr hd
  let ⟨e⟩ ← f.check w.symbolEq (body i.hom h)
  let g ← All.check? w (by simp [hr])
  let _ := w.types
  let m : a.group.Realizes w.types := hd.symm ▸ h
  have eq (δ : TyEnv 0) : f.value δ = a.run m δ := (congrFun e.symm δ).trans (body_value i h δ)
  return ⟨m, g.val.sym, f.sym, g.val.found, f.found, g.property, fun δ =>
    let α : TyEnv 1 := fun _ => a.edge.denote δ
    (congrArg (a.Equations m δ (g.val.value α)) (eq δ)).mpr (a.equations m δ _ (g.property α))⟩

def check? (inc : Component (rules P t) r P.types) (b : DevelopmentWith r P.types fs) (k : Elaboration.Key) :
    Option (Linked P b k) := do
  let hit ← ((publicNames b.exports).resolve default k).toOption
  if key : hit.val = k then
    b.files.jobs.attach.findSome? fun
      | ⟨.install s d pub, job⟩ => do
        guard (s.path == k.dropLast)
        let x ← layout? P s d.val r.target
        if ok : s.key x.name = k ∧ pub = {values := [x.name]} then
          let y ← recover? inc b.files.extension.rules_eq b.files.extension.types_eq (x.realizes P) k
          return ⟨s, d, x, ok.1, (congrArg ((publicNames b.exports).Resolves k) key).mp hit.property, ok.2 ▸ job, y⟩
        else none
      | _ => none
  else none

theorem Exports.unique (u : Exports w.frame k a) (δ : TyEnv 0) :
    w.runtime _ u.fn δ = a.run u.h δ :=
  letI := w.types
  a.unique u.h δ _ (u.traversal (fun _ => a.edge.denote δ)) _ (u.equations δ)

/-- There is no premise on the continuation at the parent, labels
outside this list or larger trees. The relation is well-founded by
`Nominal.child_wf`. -/
theorem Exports.node_of_smaller (u : Exports w.frame k a) (δ : TyEnv 0)
    (xs : List (@Val 0 w.types δ a.edge)) (x : @Val 0 w.types δ a.arg) (q : @Val 0 w.types δ a.type)
    (same : ∀ y, Child u.h Fin.elim0 δ ⟨Tree.root, y⟩ ⟨Tree.root, a.ofNode u.h δ xs⟩ →
      w.runtime _ u.fn δ y x = q y x) :
    w.runtime _ u.fn δ (a.ofNode u.h δ xs) x =
      w.runtime _ u.all (fun _ => @Ty.denote _ w.types δ a.edge) (fun y => q y.2 x) xs :=
  let g : All.Resolved w := ⟨⟨u.all, u.foundAll⟩, u.traversal⟩
  ((u.equations δ).2 xs x).trans (All.local_on g (fun _ => @Ty.denote _ w.types δ a.edge) xs
    (fun y hy => same y.2 (a.descent u.h δ xs hy)))

theorem Exports.node_true (u : Exports w.frame k a) (δ : TyEnv 0)
    (xs : List (@Val 0 w.types δ a.edge)) (x : @Val 0 w.types δ a.arg) :
    w.runtime _ u.fn δ (a.ofNode u.h δ xs) x = true ↔ ∀ y ∈ xs, w.runtime _ u.fn δ y.2 x = true := by
  rw [u.unique δ, a.run_node u.h δ xs x]
  exact List.all_eq_true

theorem Exports.after (u : Exports w.frame k a) (e : Extension w v) (δ : TyEnv 0) :
    letI := w.types
    v.lookup k = some ⟨_, e.hom _ u.fn⟩ ∧ v.lookup All.key = some ⟨_, e.hom _ u.all⟩ ∧
      a.Equations u.h δ (v.runtimeAt e.types_eq _ (e.hom _ u.all) (fun _ => a.edge.denote δ))
        (v.runtimeAt e.types_eq _ (e.hom _ u.fn) δ) :=
  ⟨e.lookup u.found, e.lookup u.foundAll,
    congrArg (fun M : @Model w.types w.frag => a.Equations u.h δ
      (M _ u.all (fun _ => @Ty.denote _ w.types δ a.edge)) (M _ u.fn δ)) e.runtime_reduct |>.mpr (u.equations δ)⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal
