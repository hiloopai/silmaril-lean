module

public import Silmaril.Logic.Lem.Indreln.Compile.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Expression.Scope

/-! # Source restrictions and linking judgments for inductive rules -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source

open Core
open Elaboration (World Namespace Key Check)

/-- The file linker supplies its type formation judgment and certified resolver. -/
structure Types where
  forms : (ps : List String) → Surface.TypeNode → Ty ps.length → Prop
  lower : (ps : List String) → Nat → (t : Surface.Ty) → Check {a // forms ps t.val a}

def Types.initial : Types := ⟨Elaboration.TypeOf, Elaboration.lowerType⟩

def memberNames (rs : List Surface.Relation) (i : Fin rs.length) : String :=
  (rs.get i).name.val

def localNames (r : Surface.Rule) : List String := r.binders.map (·.1.val)

def annotation (r : Surface.Rule) (i : Fin (localNames r).length) : Option Surface.Ty :=
  (r.binders.get (i.cast (List.length_map _))).2

/-- A property of the source premises alone, independent of a linked block. -/
def GuardsOnly (rs : List Surface.Relation) (rules : List Surface.Rule) : Prop :=
  ∀ k : Fin rules.length, Ordinary (List.ofFn (memberNames rs)) (rules.get k).premise.val

def checkGuardsOnly (rs : List Surface.Relation) (rules : List Surface.Rule) (fuel := 256) :
    Check (PLift (GuardsOnly rs rules)) := do
  let hs ← Generation.gather fun k =>
    ordinary (List.ofFn (memberNames rs)) fuel (rules.get k).premise
  return ⟨fun k => (hs k).down⟩

/-- Only unqualified applications can refer to the group being defined. -/
inductive Spine : Surface.ExprNode → String → List Surface.Expr → Prop where
  | ident {p} : p.rest = [] → Spine (.ident p) p.root.val []
  | app {f x s xs} : Spine f.val s xs → Spine (.app f x) s (xs ++ [x])
  | paren {e s xs} : Spine e.val s xs → Spine (.paren e) s xs
  | block {e s xs} : Spine e.val s xs → Spine (.block e) s xs

variable {m : Nat} (names : Fin m → String) (arity : Fin m → Nat)

def Saturated (name : String) (xs : List Surface.Expr) : Prop :=
  ∃ i, name = names i ∧ xs.length = arity i ∧ ∀ x ∈ xs, Ordinary (List.ofFn names) x.val

/-- Independent source grammar. Recursive occurrences must be entire
conjuncts. Even a call under double negation is excluded. -/
inductive Positive : Surface.ExprNode → Prop where
  | test {e} : Ordinary (List.ofFn names) e → Positive e
  | call {e s xs} : Spine e s xs → Saturated names arity s xs → Positive e
  | both {a op b} : op.val = "&&" → Positive a.val → Positive b.val → Positive (.binop a op b)
  | paren {e} : Positive e.val → Positive (.paren e)
  | block {e} : Positive e.val → Positive (.block e)

structure Context (w : World) (ps : List String) (σ : Signature ps.length m) where
  visible : Namespace
  blocked : List Key
  names : Fin m → String
  guardBlocked : List Key := []
  noModes : Bool := false

variable {w : World} {ps : List String} {σ : Signature ps.length m}
  (c : Context w ps σ) (ls : List String) (Γ : Ctx ps.length ls.length)

def AtomLinks (name : String) (xs : List Surface.Expr) (a : Atom w.frag σ Γ) : Prop :=
  name = c.names a.rel ∧ ∃ h : xs.length = (σ a.rel).arity,
    ∀ j, ExpressionLinks w c.visible c.blocked (List.ofFn c.names) ps ls c.noModes Γ
      (xs.get (j.cast h.symm)).val (a.args j)

/-- A visible conjunction must resolve to the standard operator and
compute conjunction on its whole domain at the designated runtime. -/
inductive Conjunction (w : World) (ns : Namespace) : Prop where
  | syntax : ns.values.lookup "&&" = none → Conjunction w ns
  | imported (f : w.frag.Const ⟨0, .arr .bool (.arr .bool .bool)⟩) :
      ns.values.lookup "&&" = some ["Bool", "&&"] →
      w.lookup ["Bool", "&&"] = some ⟨_, f⟩ →
      (∀ a b : Bool, w.runtime _ f Fin.elim0 a b = (a && b)) → Conjunction w ns

inductive PremiseLinks : Surface.ExprNode → Premise w.frag σ Γ → Prop where
  | test {e t} : ExpressionLinks w c.visible c.guardBlocked (List.ofFn c.names) ps ls c.noModes Γ e t →
      PremiseLinks e (.test t)
  | call {e name xs a} : Spine e name xs → AtomLinks c ls Γ name xs a → PremiseLinks e (.call a)
  | both {l op r p q} : op.val = "&&" → Conjunction w c.visible →
      PremiseLinks l.val p → PremiseLinks r.val q → PremiseLinks (.binop l op r) (.both p q)
  | paren {e p} : PremiseLinks e.val p → PremiseLinks (.paren e) p
  | block {e p} : PremiseLinks e.val p → PremiseLinks (.block e) p

def LocalScope : Prop :=
  ls.Nodup ∧ "&&" ∉ ls ∧ ∀ x ∈ ls, x ∉ List.ofFn c.names

instance : Decidable (LocalScope c ls) := by unfold LocalScope; infer_instance

inductive RuleLinks (types : Types) (r : Surface.Rule) : Rule w.frag σ → Prop where
  | mk (Γ : Ctx ps.length (localNames r).length) {p a} :
      LocalScope c (localNames r) →
      (∀ i t, annotation r i = some t → types.forms ps t.val (Γ i)) →
      PremiseLinks c (localNames r) Γ r.premise.val p →
      AtomLinks c (localNames r) Γ r.relation.val r.args a →
      RuleLinks types r ⟨r.name.val, ⟨_, Γ⟩, p, a⟩

end Silmaril.Logic.Lem.Indreln.Source
