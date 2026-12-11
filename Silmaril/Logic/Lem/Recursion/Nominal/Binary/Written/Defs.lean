module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Adapter
public import Silmaril.Logic.Lem.Classes.Reconstruction.Read
public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Saved

/-! # One written binary-tree match with two independently typed operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written
open Core Elaboration Reconstruction
open Expression (Forms Handler)
open Source.Written (decl)
variable {t : Surface.Target} {P : Datatype.Adapter.Prepared} {w : World} {s : Scope}
  {ts : Surface.Targets} {b : Source.Binding} {info : Classes.Adapter.Inventory}

abbrev LayoutAt (P : Datatype.Adapter.Prepared) (t : Surface.Target) (s : Scope)
    (ts : Surface.Targets) (b : Source.Binding) := Layout P t s (.value (.recursive ts [b]))

def argument (b : Source.Binding) : String :=
  match b.head with
  | .function _ [p] => (Spine.binder p).getD ""
  | _ => ""

variable (x : LayoutAt P t s ts b) (p : Profile)

theorem original {a c} (site : Binary.Site t s.visible a (.value (.recursive ts [b])) c) :
    ∃ f y, b.head = .function f [y] ∧ f.val = c.fn ∧ Spine.binder y = some (argument b) := by
  cases site with
  | mk _ input => exact ⟨_, _, rfl, rfl, by simp [argument, Spine.binder, input]⟩

abbrev dictName := Classes.Adapter.dictionaryName p.req
abbrev oracle := x.tree.self.arr p.result
abbrev bodyCtx := ((one p.dict).push (oracle x p)).push x.tree.self

def root : Expression.Site [p.param] :=
  ⟨[argument b, x.clause.fn, dictName p], bodyCtx x p, b.body.val, p.result⟩

def operation (path : Surface.Path) (a : Ty 1) : Expression.Site [p.param] :=
  ⟨[dictName p], one p.dict, .ident path, a⟩

def children : Fin 2 → Expression.Site [p.param] :=
  Fin.cases (operation p x.clause.method (Tree.method p.result))
    (fun _ => operation p x.clause.op (Tree.join p.result))

/-- The layout requires both original constructor patterns and both
calls on their distinct children, in written order. -/
inductive Match (x : LayoutAt P t s ts b) (p : Profile) : Forms [p.param] where
  | rows : Match x p (root x p) (children x p)

variable {I : TypeModel} (h : x.tree.group.Realizes I) (δ : TyEnv 1)

/-- One unfolding on a candidate function. No recursive evaluator. -/
def step (l : Val δ (Tree.method p.result)) (n : Val δ (Tree.join p.result))
    (f : Val δ (oracle x p)) (u : Val δ x.tree.self) : Val δ p.result :=
  let args := h.out Fin.elim0 δ Tree.root u
  (Fin.cases (motive := fun c => Core.Curried.Args δ (x.tree.group.args Fin.elim0 Tree.root c) → Val δ p.result)
    (fun xs => l (xs (0 : Fin 1))) (fun _ xs => n (f (xs (0 : Fin 2))) (f (xs (1 : Fin 2)))) args.1) args.2

def dispatch : Handler (Match x p) (@Expression.Site.Value [p.param] I δ)
  | _, _, _, .rows, cs => fun ρ =>
    let env := (emptyEnv δ).push (a := p.dict) (ρ (2 : Fin 3))
    step x p h δ (cs 0 env) (cs 1 env) (ρ (1 : Fin 3)) (ρ (0 : Fin 3))

variable {x} (m : Methods w info s x.tree x.clause)

abbrev profile := Classes.Reconstruction.Form w info.context s.visible [m.profile.param]

structure Heads where
  leaf : Expression.Read.Result (X := profile m) w s.visible Classes.Reconstruction.code Classes.Reconstruction.ready
    [dictName m.profile] (one m.profile.dict) (.ident x.clause.method) m.leaf.val
  node : Expression.Read.Result (X := profile m) w s.visible Classes.Reconstruction.code Classes.Reconstruction.ready
    [dictName m.profile] (one m.profile.dict) (.ident x.clause.op) m.node.val

def context : Whole.Context :=
  ⟨[m.profile.param], (root x m.profile).locals, bodyCtx x m.profile, m.profile.result,
    Forms.sum (Match x m.profile) (profile m)⟩

def tree (u : Heads m) : (context m).Tree w s.visible b.body.val :=
  .form (.inl (.rows (x := x) (p := m.profile)))
    (Fin.cases (u.leaf.tree.mapForms Forms.right) fun _ => u.node.tree.mapForms Forms.right)

def Equation (u : Heads m) (M : @Model I w.frag)
    (dm : Val δ m.profile.dict) (f : Val δ (oracle x m.profile)) : Prop :=
  ∀ z, f z = (tree m u).denote (ps := [m.profile.param]) M δ (Handler.sum (dispatch x m.profile h δ) (Classes.Reconstruction.meaning (ps := [m.profile.param]) M δ))
    ((((emptyEnv δ).push dm).push f).push z)

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written
