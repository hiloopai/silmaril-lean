module

public import Silmaril.Cerberus.Bmc.Cat.Closure.Defs

/-! The finite AST of Cerberus BMC CAT. No C event construction or SMT dependencies. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.Cat

inductive BaseSet where
  | u | r | w | m | a | i | f | kill | na | rlx | rel | acq | acqRel | sc
  | wmb | rmb | mb | rbDep | rcuLock | rcuUnlock | syncRcu | linuxAcquire | linuxRelease
  deriving DecidableEq, Repr

inductive SetExpr where
  | base (s : BaseSet)
  | union (l r : SetExpr)
  | inter (l r : SetExpr)
  | diff (l r : SetExpr)
  | compl (s : SetExpr)
  deriving Repr

/-- Oriented raw primitives. `rf` is write-to-read; `co` is earlier-to-later.
`__bmc_hb` is not a free primitive of a program: it is a reserved binding. -/
inductive BaseRel where
  | rf | rfInv | co | id | asw | po | loc | int | ext | rfi | rfe | poLoc
  | atomicloc | nonatomicloc | scClk | addr | data | ctrl | crit
  deriving DecidableEq, Repr

inductive Name where
  | ordinary (s : String)
  | hb
  deriving DecidableEq, Repr

inductive SimpleExpr (α : Type) where
  | prim (r : BaseRel)
  | ref (name : α)
  | inv (e : SimpleExpr α)
  | union (l r : SimpleExpr α)
  | inter (l r : SimpleExpr α)
  | seq (l r : SimpleExpr α)
  | diff (l r : SimpleExpr α)
  | identity (s : SetExpr)
  | prod (l r : SetExpr)
  | optional (e : SimpleExpr α)
  deriving Repr

/-- As in `CatFile.expr`, closures are outermost; refer to a let-bound closure to
use it in another expression. -/
inductive Expr (α : Type) where
  | simple (e : SimpleExpr α)
  | plus (e : SimpleExpr α)
  | star (e : SimpleExpr α)
  deriving Repr

structure Env (n : Nat) where
  active : Fin n → Bool
  /-- Extraction eligibility before applying `active`: exclude initial-thread events
  and, unless displayed, kills and memory operations. Not a CAT set filter. -/
  visible : Fin n → Bool
  /-- Raw event classifications, independent of guards. `u` and `m` are computed. -/
  set : BaseSet → Fin n → Bool
  /-- Raw primitive matrices. `id` and `rfInv` are computed; the location classifiers
  use only the input diagonal. No consistency of the other interpretations is assumed. -/
  rel : BaseRel → Matrix n

def Env.baseSet {n : Nat} (η : Env n) (s : BaseSet) (a : Fin n) : Bool :=
  match s with
  | .u => true
  | .m => η.set .r a || η.set .w a
  | s => η.set s a

def Env.baseRel {n : Nat} (η : Env n) (r : BaseRel) : Matrix n :=
  match r with
  | .id => fun a b => decide (a = b)
  | .rfInv => fun a b => η.rel .rf b a
  | .atomicloc => fun a b => decide (a = b) && η.rel .atomicloc a a
  | .nonatomicloc => fun a b => decide (a = b) && η.rel .nonatomicloc a a
  | r => η.rel r

def SetExpr.eval {n : Nat} (η : Env n) (s : SetExpr) (a : Fin n) : Bool :=
  match s with
  | .base s => η.baseSet s a
  | .union l r => l.eval η a || r.eval η a
  | .inter l r => l.eval η a && r.eval η a
  | .diff l r => l.eval η a && !(r.eval η a)
  | .compl s => !(s.eval η a)

def Matrix.guard {n : Nat} (r : Matrix n) (active : Fin n → Bool) : Matrix n :=
  fun a b => active a && active b && r a b

/-- Raw expression evaluation: only a composition pivot is guarded here. In
particular `[U]`, `id` and the identity in `?` do not test endpoint activity. -/
def SimpleExpr.eval {n : Nat} {α : Type} (e : SimpleExpr α) (η : Env n)
    (ρ : α → Matrix n) : Matrix n :=
  match e with
  | .prim p => η.baseRel p
  | .ref s => ρ s
  | .inv e => fun a b => e.eval η ρ b a
  | .union l r => fun a b => l.eval η ρ a b || r.eval η ρ a b
  | .inter l r => fun a b => l.eval η ρ a b && r.eval η ρ a b
  | .seq l r => fun a b => (vertices n).any fun k =>
      η.active k && l.eval η ρ a k && r.eval η ρ k b
  | .diff l r => fun a b => l.eval η ρ a b && !(r.eval η ρ a b)
  | .identity s => fun a b => decide (a = b) && s.eval η a
  | .prod l r => fun a b => l.eval η a && r.eval η b
  | .optional e => fun a b => e.eval η ρ a b || decide (a = b)

/-- A binding expression has active endpoints. For `+` and `*` this evaluator
uses the *least* closure of the active edges (not an arbitrary fixed point). -/
def Expr.eval {n : Nat} {α : Type} (e : Expr α) (η : Env n) (ρ : α → Matrix n) : Matrix n :=
  match e with
  | .simple s => (s.eval η ρ).guard η.active
  | .plus s => ((s.eval η ρ).guard η.active).plus
  | .star s =>
      let p := ((s.eval η ρ).guard η.active).plus
      fun a b => (η.active a && decide (a = b)) || p a b

/-- Set semantics over the raw (not active-only) event universe. -/
def SetExpr.denote {n : Nat} (η : Env n) (s : SetExpr) (a : Fin n) : Prop :=
  match s with
  | .base s => η.baseSet s a = true
  | .union l r => l.denote η a ∨ r.denote η a
  | .inter l r => l.denote η a ∧ r.denote η a
  | .diff l r => l.denote η a ∧ ¬ r.denote η a
  | .compl s => ¬ s.denote η a

def SimpleExpr.denote {n : Nat} {α : Type} (e : SimpleExpr α) (η : Env n)
    (ρ : α → Fin n → Fin n → Prop) (a b : Fin n) : Prop :=
  match e with
  | .prim p => (η.baseRel p).Holds a b
  | .ref s => ρ s a b
  | .inv e => e.denote η ρ b a
  | .union l r => l.denote η ρ a b ∨ r.denote η ρ a b
  | .inter l r => l.denote η ρ a b ∧ r.denote η ρ a b
  | .seq l r => ∃ k, η.active k = true ∧ l.denote η ρ a k ∧ r.denote η ρ k b
  | .diff l r => l.denote η ρ a b ∧ ¬ r.denote η ρ a b
  | .identity s => a = b ∧ s.denote η a
  | .prod l r => l.denote η a ∧ r.denote η b
  | .optional e => e.denote η ρ a b ∨ a = b

def Env.guarded {n : Nat} (η : Env n) (r : Fin n → Fin n → Prop) (a b : Fin n) : Prop :=
  η.active a = true ∧ η.active b = true ∧ r a b

def Expr.denote {n : Nat} {α : Type} (e : Expr α) (η : Env n)
    (ρ : α → Fin n → Fin n → Prop) (a b : Fin n) : Prop :=
  match e with
  | .simple s => η.guarded (s.denote η ρ) a b
  | .plus s => Relation.TransGen (η.guarded (s.denote η ρ)) a b
  | .star s => (η.active a = true ∧ a = b) ∨ Relation.TransGen (η.guarded (s.denote η ρ)) a b

inductive CheckKind where
  | empty | irreflexive | acyclic
  deriving DecidableEq, Repr

/-- Test an already endpoint-guarded relation. -/
def CheckKind.test {n : Nat} (k : CheckKind) (r : Matrix n) : Bool :=
  match k with
  | .empty => (vertices n).all fun a => (vertices n).all fun b => !(r a b)
  | .irreflexive => (vertices n).all fun a => !(r a a)
  | .acyclic => r.acyclic

def CheckKind.holds {n : Nat} (k : CheckKind) (r : Fin n → Fin n → Prop) : Prop :=
  match k with
  | .empty => ∀ a b, ¬ r a b
  | .irreflexive => ∀ a, ¬ r a a
  | .acyclic => ∀ a, ¬ Relation.TransGen r a a

structure Binding where
  name : Name
  body : Expr Name
  deriving Repr

structure Constraint where
  kind : CheckKind
  label : Option String
  body : SimpleExpr Name
  deriving Repr

inductive Output where
  | prim (r : BaseRel)
  | ref (name : Name)
  deriving Repr

structure Program where
  bindings : List Binding
  constraints : List Constraint
  /-- Upstream records the ordinary relation name, not the optional `as` label. -/
  undefinedUnlessEmpty : List String
  outputs : List Output := []
  deriving Repr

end Silmaril.Cerberus.Bmc.Cat
