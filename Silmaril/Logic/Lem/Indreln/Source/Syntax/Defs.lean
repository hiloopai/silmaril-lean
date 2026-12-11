module

public import Silmaril.Logic.Lem.Indreln.Source.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Installed
public import Silmaril.Semantics.SOS.Defs

/-! # Typed source clauses and their ground instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Syntax
open Core Reconstruction.Expression
open Elaboration (World Key)

variable {w : World} {ps : List String} {m : Nat} {σ : Signature ps.length m}
  (c : Context w ps σ) (ls : List String) (Γ : Ctx ps.length ls.length)

/-- A guard or argument in the lexical world before the group.
The last field retains the restrictions for generated modes. -/
structure Operand (blocked : List Key) (e : Surface.ExprNode) (a : Ty ps.length) where
  ordinary : Ordinary (List.ofFn c.names) e
  tree : Derivation w c.visible ps ls Γ e a
  valid : tree.Valid
  allowed : TermLinks w c.visible blocked (List.ofFn c.names) ps ls Γ e (tree.emit Installed.code) ∨
    (c.noModes = true ∧ blocked = [] ∧ adapted w c.visible ls e = true)

/-- Every operand is indexed by its original position and type. -/
structure Atom (name : String) (xs : List Surface.Expr) where
  rel : Fin m
  named : name = c.names rel
  arity : xs.length = (σ rel).arity
  args : ∀ j, Operand c ls Γ c.blocked (xs.get (j.cast arity.symm)).val ((σ rel).types j)

inductive Premise : Surface.ExprNode → Type 1 where
  | test {e} : Operand c ls Γ c.guardBlocked e .bool → Premise e
  | call {e name xs} : Spine e name xs → Atom c ls Γ name xs → Premise e
  | both {l op r} : op.val = "&&" → Conjunction w c.visible →
      Premise l.val → Premise r.val → Premise (.binop l op r)
  | paren {e} : Premise e.val → Premise (.paren e)
  | block {e} : Premise e.val → Premise (.block e)

/-- The index retains the entire located rule, including annotations. -/
structure Clause (types : Types) (r : Surface.Rule) where
  ctx : Ctx ps.length (localNames r).length
  scope : LocalScope c (localNames r)
  annotations : ∀ i t, annotation r i = some t → types.forms ps t.val (ctx i)
  premise : Premise c (localNames r) ctx r.premise.val
  head : Atom c (localNames r) ctx r.relation.val r.args

abbrev Clauses (types : Types) (rules : List Surface.Rule) :=
  (k : Fin rules.length) → Clause c types (rules.get k)

variable {c ls Γ} {types : Types} {name : String} {xs : List Surface.Expr} {e : Surface.ExprNode}
  {r : Surface.Rule} {rules : List Surface.Rule}

def Atom.emit (a : Atom c ls Γ name xs) : Indreln.Atom w.frag σ Γ :=
  ⟨a.rel, fun j => (a.args j).tree.emit Installed.code⟩

def Premise.emit : {e : Surface.ExprNode} → Premise c ls Γ e → Indreln.Premise w.frag σ Γ
  | _, .test t => .test (t.tree.emit Installed.code)
  | _, .call _ a => .call a.emit
  | _, .both _ _ l r => .both l.emit r.emit
  | _, .paren p | _, .block p => p.emit

def Clause.emit (v : Clause c types r) : Indreln.Rule w.frag σ :=
  ⟨r.name.val, ⟨_, v.ctx⟩, v.premise.emit, v.head.emit⟩

/-- A particular resolution with exactly the terms and instances
selected by the linker. No uniqueness of type inference is required. -/
structure Reading {E s rs} (b : Linked E w s rs rules) where
  clauses : Clauses (context E w s rs b.ps b.sig) E.types rules
  emits : ∀ k, (clauses k).emit = b.clauses k

section
variable {T : TypeModel} (M : Model w.frag) (δ : TyEnv ps.length)

abbrev Meaning (c : Context w ps σ) (δ : TyEnv ps.length) :=
  Handler (Installed w c.visible ps) (Site.Value δ)

variable (h : Meaning c δ)

def Atom.fact (a : Atom c ls Γ name xs) (ρ : Env δ Γ) : Fact T σ δ :=
  ⟨a.rel, fun j => (a.args j).tree.denote M δ h ρ⟩

/-- Tests are interpreted in the earlier model. A recursive call
contributes a premise and is never tested in that model. -/
def Premise.enabled (ρ : Env δ Γ) : {e : Surface.ExprNode} → Premise c ls Γ e → Bool
  | _, .test t => t.tree.denote M δ h ρ
  | _, .call .. => true
  | _, .both _ _ l r => l.enabled ρ && r.enabled ρ
  | _, .paren p | _, .block p => p.enabled ρ

def Premise.children (ρ : Env δ Γ) : {e : Surface.ExprNode} → Premise c ls Γ e → List (Fact T σ δ)
  | _, .test _ => []
  | _, .call _ a => [a.fact M δ h ρ]
  | _, .both _ _ l r => l.children ρ ++ r.children ρ
  | _, .paren p | _, .block p => p.children ρ

/-- The ground rules of the source. Each assignment satisfying the
tests contributes its ordered child list and its conclusion. -/
def ground (v : Clauses c types rules) : Set (Semantics.SOS.Rule (Fact T σ δ)) :=
  {q | ∃ k ρ, (v k).premise.enabled M δ h ρ = true ∧
    (v k).premise.children M δ h ρ = q.premises ∧ (v k).head.fact M δ h ρ = q.conclusion}

/-- Primitive laws for interpreting the expression language. -/
structure Laws : Prop where
  data : M.reduct w.data = Data.model
  lists : M.reduct w.lists = Lists.model
  forms : Realizes M δ Installed.code Installed.matches h

end

/-- A source occurrence in the final model. The adapter observes
frames. Its linking world need not agree in private fields such as
the policy itself with the world that submitted the declaration. -/
structure Group (policy : Elaboration.Rules) (v : World) (path : Key)
    (members : List Surface.Relation) (rules : List Surface.Rule) where
  before : World
  active : before.rules = some policy
  later : Elaboration.Extension before v
  world : World
  same : before.frame = world.frame
  scope : Elaboration.Scope
  path_eq : scope.path = path
  linked : Linked (Adapter.environment scope) world scope members rules
  advertised : Adapter.Advertised linked
  types : v.types = world.types
  hom : Hom (world.frag.sum (Adapter.fragment linked)) v.frag
  earlier : @Model.reduct world.types _ _ (Hom.left.comp hom) (v.frame.runtimeAt types) = world.runtime
  model : Adapter.Interprets linked
    (@Model.reduct world.types _ _ (Hom.right.comp hom) (v.frame.runtimeAt types))
  lookup : ∀ x, v.lookup (scope.key (Adapter.spelling linked x)) = some (x.map (Hom.right.comp hom))

namespace Group
variable {policy : Elaboration.Rules} {v : World} {path : Key} {members : List Surface.Relation}
  (g : Group policy v path members rules)

/-- Application of the canonical symbol in the final designated model. -/
def accepts (δ : TyEnv g.linked.ps.length) (i : Fin members.length)
    (xs : Args g.world.types g.linked.sig δ i) : Bool :=
  letI := g.world.types
  let M := (v.frame.runtimeAt g.types).reduct (Hom.right.comp g.hom)
  Binders.applyPred (g.linked.sig i).types (M _ (.rel i) δ) xs

end Group
end Silmaril.Logic.Lem.Indreln.Source.Syntax
