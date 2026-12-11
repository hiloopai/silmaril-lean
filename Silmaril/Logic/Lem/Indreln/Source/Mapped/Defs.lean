module

public import Silmaril.Logic.Lem.Indreln.Source.Thms
public import Silmaril.Logic.Lem.Indreln.Generation.Mapped.Thms
public import Silmaril.Logic.Lem.Library.Lists.Mapping.Thms
public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All.Thms

/-! # List premises in Ott-generated Lem relations

Only an entire conjunct can be a mapped call. The body must be one
saturated call. Its arguments are checked under the original pattern
and cannot refer to any member. Both traversals need laws for the
actual symbols visible at the declaration.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped

open Core
open Elaboration (World Namespace Scope)

def bare : Surface.ExprNode → Surface.ExprNode
  | .paren ⟨_, e⟩ | .block ⟨_, e⟩ => bare e
  | e => e

def application (op : String) (e : Surface.ExprNode) : Option (Surface.Expr × Surface.Expr) := do
  let .app f xs ← some (bare e) | none
  let .app g p ← some (bare f.val) | none
  let .ident path ← some (bare g.val) | none
  guard (Elaboration.components path == ["List", op])
  return (p, xs)

structure Callback where
  identity : String
  pat : Surface.Pattern
  body : Surface.Expr
  rows : Surface.Expr

/-- The precise source idiom. Even a negation between the two
applications or around the callback body is outside this grammar. -/
def callback (e : Surface.ExprNode) : Option Callback := do
  let (idFn, mapped) ← application "all" e
  let .lambda [p] t := bare idFn.val | none
  let (x, none) ← Elaboration.simple p | none
  let .ident ⟨y, []⟩ := bare t.val | none
  guard (x.val == y.val)
  let (fn, rows) ← application "map" mapped.val
  let .lambda [pat] body := bare fn.val | none
  return ⟨x.val, pat, body, rows⟩

structure Library (w : World) (ns : Namespace) where
  map : Lem.Library.Lists.Mapping.MapLaw w
  all : Recursion.Nominal.Traversal.All.Resolved w
  mapKey : ns.Resolves ["List", "map"] ["List", "map"]
  allKey : ns.Resolves ["List", "all"] ["List", "all"]

variable {w : World} {m : Nat} {σ : Signature 0 m}
  (c : Context w [] σ) (ls : List String) (Γ : Ctx 0 ls.length)

/-- Row patterns must be non-refutable names or tuples of names.
A constructor, repeated variable or rebound predicate is rejected. -/
def RowScope (pat : Surface.Pattern) : Prop :=
  let parts := match pat.val with | .tuple xs => xs | _ => [pat]
  Elaboration.distinct parts ∧
    ∀ p ∈ parts, (Elaboration.simple p).any fun (x, _) =>
      (c.visible.constructorAt [x.val]).isNone && !(List.ofFn c.names).contains x.val

instance (pat) : Decidable (RowScope c pat) := by unfold RowScope; infer_instance

/-- The original scope supplies all non-recursive operations. Application
to each row binds the same pattern for every operand. -/
structure Each (e : Surface.ExprNode) where
  src : Callback
  original : callback e = some src
  visible : "List" ∉ ls ++ List.ofFn c.names
  variableId : c.visible.constructorAt [src.identity] = none
  unshadowed : RowScope c src.pat
  rel : Fin m
  args : List Surface.Expr
  body : Spine src.body.val (c.names rel) args
  arity : args.length = (σ rel).arity
  positive : args.length > 0
  elem : Ty 0
  rows : Term w.frag Γ elem.list
  rowSource : ExpressionLinks w c.visible c.blocked (List.ofFn c.names) [] ls c.noModes Γ src.rows.val rows
  project : ∀ j, Term w.frag Γ (elem.arr ((σ rel).types j))
  operands : ∀ j, ExpressionLinks w c.visible c.blocked (List.ofFn c.names) [] ls c.noModes Γ
    (.lambda [src.pat] (args.get (j.cast arity.symm))) (project j)

/-- Decompose only conjunction and grouping. All other operands use
the existing rule judgment. -/
inductive Body : Surface.ExprNode → Type where
  | ordinary {e} (p : Premise w.frag σ Γ) : PremiseLinks c ls Γ e p → Body e
  | each {e} : Each c ls Γ e → Body e
  | both {l op r} : op.val = "&&" → Conjunction w c.visible →
      Body l.val → Body r.val → Body (.binop l op r)
  | paren {e} : Body e.val → Body (.paren e)
  | block {e} : Body e.val → Body (.block e)

variable {c ls Γ} {e : Surface.ExprNode}

def Body.direct : {e : Surface.ExprNode} → Body c ls Γ e → Premise w.frag σ Γ
  | _, .ordinary p _ => p
  | _, .each _ => .test (.bool true)
  | _, .both _ _ a b => .both a.direct b.direct
  | _, .paren a | _, .block a => a.direct

def Each.fact (ρ : @Env 0 _ w.types Fin.elim0 Γ) (u : Each c ls Γ e) (y : @Val 0 w.types Fin.elim0 u.elem) : Fact w.types σ Fin.elim0 :=
  letI := w.types
  ⟨u.rel, fun j => (u.project j).eval w.runtime Fin.elim0 ρ y⟩

def Body.demands (ρ : @Env 0 _ w.types Fin.elim0 Γ) : {e : Surface.ExprNode} → Body c ls Γ e → List (Fact w.types σ Fin.elim0)
  | _, .ordinary .. => []
  | _, .each u => letI := w.types; List.map (u.fact ρ) (u.rows.eval w.runtime Fin.elim0 ρ)
  | _, .both _ _ a b => a.demands ρ ++ b.demands ρ
  | _, .paren a | _, .block a => a.demands ρ

/-- Evaluate the actual polymorphic operations, at the row
carrier and at Bool, respectively. -/
def Each.run (ρ : @Env 0 _ w.types Fin.elim0 Γ) (L : Library w c.visible) (u : Each c ls Γ e) (test : Fact w.types σ Fin.elim0 → Bool) : Bool :=
  letI := w.types
  let row := u.elem.denote Fin.elim0
  let bool := (Ty.bool : Ty 0).denote Fin.elim0
  let env : TyEnv 2 := fun i => if i.val == 0 then row else bool
  let map : (row.carrier → Bool) → List row.carrier → List Bool := L.map.val.value env
  L.all.val.value (fun _ => bool) id
    (map (fun y => test (u.fact ρ y))
      (u.rows.eval w.runtime Fin.elim0 ρ))

noncomputable def truth (X : Relations w.types σ Fin.elim0) (f : Fact w.types σ Fin.elim0) : Bool :=
  @decide (f.holds X) (Classical.propDecidable _)

def Body.holds (ρ : @Env 0 _ w.types Fin.elim0 Γ) (L : Library w c.visible) (X : Relations w.types σ Fin.elim0) :
    {e : Surface.ExprNode} → Body c ls Γ e → Prop
  | _, .ordinary p _ => p.holds w.runtime Fin.elim0 X ρ
  | _, .each u => u.run ρ L (truth X) = true
  | _, .both _ _ a b => a.holds ρ L X ∧ b.holds ρ L X
  | _, .paren a | _, .block a => a.holds ρ L X

def Body.uses : {e : Surface.ExprNode} → Body c ls Γ e → List (Fin m)
  | _, .ordinary p _ => (Generation.calls p).map (·.rel)
  | _, .each u => [u.rel]
  | _, .both _ _ a b => a.uses ++ b.uses
  | _, .paren a | _, .block a => a.uses

variable (c)

structure Clause (types : Types) (r : Surface.Rule) where
  locals : Ctx 0 (localNames r).length
  scope : LocalScope c (localNames r)
  annotations : ∀ i t, annotation r i = some t → types.forms [] t.val (locals i)
  body : Body c (localNames r) locals r.premise.val
  head : Atom w.frag σ locals
  linked : AtomLinks c (localNames r) locals r.relation.val r.args head

def Clause.direct {c : Context w [] σ} {types r} (a : Clause c types r) : Rule w.frag σ :=
  ⟨r.name.val, ⟨_, a.locals⟩, a.body.direct, a.head⟩

variable (E : Environment) (w) (s : Scope) (rs : List Surface.Relation) (rules : List Surface.Rule)

structure Group (E : Environment) (w : World) (s : Scope) (rs : List Surface.Relation) (rules : List Surface.Rule) where
  sig : Signature 0 rs.length
  headers : ∀ i, Header E [] (rs.get i) (sig i)
  noModes : ∀ i : Fin rs.length, (rs.get i).functions.length = 0
  lib : Library w s.visible
  clauses : (k : Fin rules.length) → Clause (context E w s rs [] sig) E.types (rules.get k)
  wf : WellFormed (memberNames rs) (List.ofFn fun k => (clauses k).direct)
  fresh : Fresh E w s rs ⟨memberNames rs, _, wf⟩
  deps : Dependencies rs ⟨memberNames rs, _, wf⟩

namespace Group

variable {E w s rs rules} (g : Group E w s rs rules)

def block : Block w.frag g.sig := ⟨memberNames rs, _, g.wf⟩

def index (k : Generation.Slot g.block) : Fin rules.length := k.cast List.length_ofFn

theorem clause_eq (k : Generation.Slot g.block) :
    Generation.clause g.block k = (g.clauses (g.index k)).direct :=
  List.get_ofFn _ _

def demands : Generation.Mapped.Demands w.types Fin.elim0 g.block := fun k =>
  (g.clause_eq k).symm ▸ (g.clauses (g.index k)).body.demands

def Closed (X : Relations w.types g.sig Fin.elim0) : Prop :=
  ∀ k ρ, (g.clauses k).body.holds ρ g.lib X → ((g.clauses k).head.fact w.runtime Fin.elim0 ρ).holds X

variable (level : Fin rs.length → Nat)

/-- Check the direction of *all* dependencies, including callbacks. -/
def Ordered : Prop :=
  ∀ k, ∀ j ∈ (g.clauses k).body.uses, level j ≤ level (g.clauses k).head.rel

instance : Decidable (g.Ordered level) := by unfold Ordered; infer_instance

/-- Each group is least with earlier groups fixed. -/
def Sequential (X : Relations w.types g.sig Fin.elim0) : Prop :=
  ∀ i xs, xs ∈ X i ↔ ∀ Y : Relations w.types g.sig Fin.elim0,
    (∀ j, level j < level i → Y j = X j) →
    (∀ k, level (g.clauses k).head.rel = level i → ∀ ρ,
      (g.clauses k).body.holds ρ g.lib Y → ((g.clauses k).head.fact w.runtime Fin.elim0 ρ).holds Y) →
    xs ∈ Y i

end Group
end Silmaril.Logic.Lem.Indreln.Source.Mapped
