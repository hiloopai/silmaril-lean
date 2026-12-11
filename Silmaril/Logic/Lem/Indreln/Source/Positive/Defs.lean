module

public import Silmaril.Logic.Lem.Indreln.Positive.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Rule.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Slots.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Lowering

/-! # Open expression trees of a simultaneous Lem relation group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Positive
open Core Reconstruction.Expression
open Elaboration (World Namespace)

/-- Members occupy their written positions. Rule binders push from
left to right, just as in `Binders.extend`. -/
def names (ms : List Surface.Relation) (r : Surface.Rule) :=
  (localNames r).reverse ++ ms.map (·.name.val)

private theorem depth_eq (k l : Nat) : Binders.depth k l = l + k := by
  induction l generalizing k with
  | zero => simp [Binders.depth]
  | succ l ih => simp [Binders.depth, ih, Nat.succ_add, Nat.add_assoc]

theorem width (ms : List Surface.Relation) (r : Surface.Rule) :
    Binders.depth ms.length (localNames r).length = (names ms r).length := by
  simp [depth_eq, names]

variable {ps : List String} {ms : List Surface.Relation} {r : Surface.Rule}

def ctx (σ : Signature ps.length ms.length) (Γ : Ctx ps.length (localNames r).length) :
    Ctx ps.length (names ms r).length :=
  width ms r ▸ Binders.under (predicateTypes σ) Γ

variable {d l n : Nat} {F : Fragment} {a : Ty n} {Δ : Ctx n d} {T : TypeModel} {δ : TyEnv n}

/-- Only the two presentations of the context length differ. -/
def toCore (h : d = l) (t : Term F (h ▸ Δ) a) : Term F Δ a := by cases h; exact t

def toSource (h : d = l) (ρ : Env δ Δ) : Env δ (h ▸ Δ) := by cases h; exact ρ

variable (w : World) (ns : Namespace) (ps : List String) (ms : List Surface.Relation)
  (rs : List Surface.Rule) (σ : Signature ps.length ms.length)
  (ann : Surface.TypeNode → Ty ps.length → Prop) (X : Forms ps) (code : Handler X (Site.Code w.frag))

/-- No partition into tests and recursive conjuncts. Every operand is
checked in the same open scope at the same type/size assignment. -/
structure RuleTree (r : Surface.Rule) where
  locals : Ctx ps.length (localNames r).length
  distinct : (names ms r).Nodup
  annotations : ∀ i t, annotation r i = some t → ann t.val (locals i)
  member : Fin ms.length
  target : r.relation.val = memberNames ms member
  arity : r.args.length = (σ member).arity
  premise : Tree w.lookup ns ps X (names ms r) (ctx σ locals) r.premise.val .bool
  args : ∀ j, Tree w.lookup ns ps X (names ms r) (ctx σ locals)
    (r.args.get (j.cast arity.symm)).val ((σ member).types j)

/-- Independent of the header language. In particular, a symbolic
family may use a different annotation judgment at each size. -/
structure Group (w : World) (ns : Namespace) (ps : List String) (ms : List Surface.Relation)
    (rs : List Surface.Rule) (σ : Signature ps.length ms.length)
    (ann : Surface.TypeNode → Ty ps.length → Prop) (X : Forms ps)
    (code : Handler X (Site.Code w.frag)) where
  nonempty : ms ≠ []
  members : (ms.map (·.name.val)).Nodup
  labels : (rs.map (·.name.val)).Nodup
  rule : (k : Fin rs.length) → RuleTree w ns ps ms σ ann X (rs.get k)
  covers : ∀ i, ∃ k, (rule k).member = i

variable {w ns ps ms rs σ ann X} (u : RuleTree w ns ps ms σ ann X r)

def RuleTree.emit : Indreln.Positive.Clause w.frag σ where
  locals := ⟨_, u.locals⟩
  premise := toCore (width ms r) (u.premise.emit code)
  head := ⟨u.member, fun j => toCore (width ms r) ((u.args j).emit code)⟩

def RuleTree.Meets (ok : Condition X w.frag) : Prop :=
  u.premise.Meets code ok ∧ ∀ j, (u.args j).Meets code ok

variable {code} (g : Group w ns ps ms rs σ ann X code)

def Group.clauses : List (Indreln.Positive.Clause w.frag σ) :=
  List.ofFn fun k => (g.rule k).emit code

def Group.Meets (ok : Condition X w.frag) : Prop := ∀ k, (g.rule k).Meets code ok

def Group.trees : Coverage.ClauseTrees w.frame ns rs
  | ⟨k, none⟩ =>
    let u := g.rule k
    ⟨⟨ps, names ms (rs.get k), ctx σ u.locals, .bool, X⟩, u.premise⟩
  | ⟨k, some j⟩ =>
    let u := g.rule k
    let i := j.cast u.arity
    ⟨⟨ps, names ms (rs.get k), ctx σ u.locals, (σ u.member).types i, X⟩, u.args i⟩

end Silmaril.Logic.Lem.Indreln.Source.Positive
