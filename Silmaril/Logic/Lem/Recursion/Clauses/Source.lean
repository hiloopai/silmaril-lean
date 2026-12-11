module

public import Silmaril.Logic.Lem.Recursion.Clauses.Defs

/-! # Declaration rules for unsigned recursive function clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Clauses
open Core Elaboration
open Source (Binding name)
open Spine.Ordered (weaken)

variable {F : Fragment} {s : Scope} {a b g : Ty 0}

/-- Only functions with parameters. Apply any result annotation
inside the original parameter binders. -/
def rhs (r : Binding) : Option Surface.Expr :=
  match r.head with
  | .function _ (p :: ps) => some (curry (p :: ps) (annotate r.annotation r.body))
  | _ => none

def unary (r : Binding) : Option Surface.PatternNode :=
  match r.head with
  | .function _ [p] => some (Spine.rowPattern p.val)
  | _ => none

/-- Only grouping parentheses are removed from the outer list patterns.
The two fields follow the ordinary simple-binder rule. The independent member keeps its entire lambda. -/
structure Rows (s : Scope) where
  zero : Binding
  other : Binding
  more : Binding
  expr : Surface.Expr
  x : String
  xs : String
  nil : unary zero = some (.list [])
  peer : rhs other = some expr
  cons : ∃ p q u v, unary more = some (.cons p q) ∧
    simple p = some (u, none) ∧ simple q = some (v, none) ∧ u.val = x ∧ v.val = xs
  same : name more = name zero
  distinct : [name zero, name other, x, xs].Nodup
  binders : s.visible.constructorAt [x] = none ∧ s.visible.constructorAt [xs] = none
  position : Position
  consFirst : Bool

def Rows.bindings (m : Rows s) := m.position.arrange m.consFirst m.zero m.other m.more

/-- Scan the original bindings for this function and list input.
For these rows both cons fields are irrefutable variable patterns. -/
def Rows.first {α} (m : Rows s) (ys : List α) : Option Binding :=
  m.bindings.find? fun r => name r == name m.zero && match unary r with
    | some (.list []) => ys.isEmpty
    | some (.cons ..) => !ys.isEmpty
    | _ => false

def Rows.locals (m : Rows s) := [name m.other, name m.zero]

def Fresh (v : Elaboration.Frame) (s : Scope) (x : String) : Prop :=
  s.available x ∧ s.visible.values.lookup x = none ∧ s.visible.constructorAt [x] = none ∧
  v.lookup (s.key x) = none ∧ v.familyAt (s.key x) = none

instance (v : Elaboration.Frame) (s : Scope) (x : String) : Decidable (Fresh v s x) := by
  unfold Fresh; infer_instance

/-- Equality to the weakening of a closed term excludes even a use
of a group member hidden under a binder. -/
def independent (s : Scope) (ls : List String) (Γ : Ctx 0 ls.length)
    (e : Surface.Expr) (u : Term F Fin.elim0 g) : DeclPremise F :=
  ⟨s.visible, [], ls, Γ, e.val, g, weaken u⟩

def Rows.premises (m : Rows s) (e : Group F a b g) : List (DeclPremise F) :=
  let base := annotate m.zero.annotation m.zero.body
  let step := annotate m.more.annotation m.more.body
  let ctx := (one (fn a b)).push g
  m.position.arrange m.consFirst
    ⟨s.visible, [], m.locals, ctx, base.val, b, e.nil⟩
    (independent s m.locals ctx m.expr e.peer)
    ⟨s.visible, [], m.locals ++ [m.xs, m.x], ((Spine.stepCtx a).push (fn a b)).push g, step.val, b, e.cons⟩

def publication (bs : List Binding) : Publication := {values := (bs.map name).eraseDups}

def Rows.output (v : Elaboration.Frame) (m : Rows s) (e : Group v.frag a b g)
    (u : Elaboration.Body v.frag ⟨0, fn a b⟩) : Elaboration.Frame :=
  let next := Spine.extendFrame v (s.key (name m.zero)) ⟨0, fn a b⟩ u
  Spine.extendFrame next (s.key (name m.other)) ⟨0, g⟩ (e.peer.map Hom.left)

/-- Every premise must be derived under the predecessor's active
expression policy. In particular this rule grants no pattern misses. -/
inductive Step (t : Surface.Target) (v : Elaboration.Frame) (s : Scope) :
    Surface.DeclNode → Publication → Elaboration.Frame → List (DeclPremise v.frag) → Prop where
  | single {ts r e g} (u : Term v.frag Fin.elim0 g) :
      selected t ts → rhs r = some e → Fresh v s (name r) → TupleShape.clear g →
      Step t v s (.value (.recursive ts [r])) (publication [r])
        (Spine.extendFrame v (s.key (name r)) ⟨0, g⟩ u)
        [independent s [name r] (one g) e u]
  | group {ts a b g} (m : Rows s) (e : Group v.frag a b g) (u : Elaboration.Body v.frag ⟨0, fn a b⟩) :
      selected t ts → Fresh v s (name m.zero) → Fresh v s (name m.other) →
      TupleShape.clear (fn a b) → TupleShape.clear g → Nonempty (Spine.Compiled e.arms) →
      e.Implements v.data v.lists u →
      Step t v s (.value (.recursive ts m.bindings)) (publication m.bindings)
        (m.output v e u) (m.premises e)

/-- The reference steps, including independent clauses that a
different search strategy might handle. -/
def reference (t : Surface.Target) : Elaboration.Rules where
  target := t
  declarationStep v s d := Step t v s d.val

/-- The single-clause adapter leaves recursive matches and conditional
chains to other readers. Groups retain the full step judgment. -/
def eligible : Surface.DeclNode → Bool
  | .value (.recursive _ [b]) => !(b.body.val matches .cases .. | .ite ..)
  | _ => true

def rules (t : Surface.Target) : Elaboration.Rules :=
  { reference t with declarationStep := fun w s d p v cs => Step t w s d.val p v cs ∧ eligible d.val }

theorem Rows.eligible (m : Rows s) (ts : Surface.Targets) :
    Clauses.eligible (.value (.recursive ts m.bindings)) := by
  unfold Rows.bindings Position.arrange
  cases m.position <;> rfl

/-- Erase only the search restriction, keeping the same source operands. -/
def forgetSearch (t : Surface.Target) (D : TypeModel) : Component (rules t) (reference t) D :=
  { Component.refl (D := D) (reference t) with declarationStep := fun _ _ _ _ _ _ h => h.1 }

end Silmaril.Logic.Lem.Recursion.Clauses
