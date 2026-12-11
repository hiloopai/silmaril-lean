module

public import Silmaril.Logic.Lem.Pattern.Linker.Scope.Defs

/-! # Joint type constraints for the input and all arms of a Lem match -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Constraints

open Core Elaboration

abbrev TypeExpr := Inference.Pattern
abbrev Equations (n : Nat) := Inference.Equations (@Inference.Head.arity n)
abbrev Bindings (n : Nat) := List (String × TypeExpr n)

variable {n : Nat} {w : World} {ns : Namespace}

/-- Scope order agrees with the resolver. Each arm starts with exactly the
same inherited locals. Bindings from one arm never enter another. -/
def context (l : Bindings n) (i : Fin (l.map Prod.fst).length) : TypeExpr n :=
  l[i.cast (List.length_map ..)].2

/-- A resolved subtree, with its own interval of fresh type variables. -/
structure Use (w : World) (ns : Namespace) (n : Nat) (e : Surface.Expr) where
  locals : Bindings n
  start : Nat
  expr : Inference.Expr w.frag (locals.map Prod.fst).length
  source : Resolved w ns (locals.map Prod.fst) e.val expr

variable {e : Surface.Expr}

def Use.generate (u : Use w ns n e) := Inference.generate (context u.locals) u.start u.expr

def Use.atType (u : Use w ns n e) (a : TypeExpr n) : Equations n :=
  (u.generate.type, a) :: u.generate.constraints

/-- Reserve two variables for the shared input and result. -/
def input : TypeExpr n := .var 0
def result : TypeExpr n := .var 1

structure Arm (w : World) (ns : Namespace) (n : Nat) where
  row : Surface.Pattern × Surface.Expr
  shape : Equations n
  body : Use w ns n row.2

def Arm.equations (a : Arm w ns n) := a.shape ++ a.body.atType result

/-- The row index includes the original expressions, even for a row
following a wildcard. -/
structure Table (w : World) (ns : Namespace) (n : Nat) (rows : Expression.Rows) where
  arms : List (Arm w ns n)
  original : arms.map Arm.row = rows
  next : Nat

variable {rows : Expression.Rows}

def Table.equations (t : Table w ns n rows) := t.arms.flatMap Arm.equations

/-- Principality here concerns a finite set of equations. Coverage,
resolution of actual pattern views and lowering are separate obligations. -/
structure Solution (t : Table w ns n rows) (extra : Equations n) where
  subst : Inference.Subst (@Inference.Head.arity n)
  principal : Inference.Principal subst (extra ++ t.equations)

def Table.solve (t : Table w ns n rows) (extra : Equations n) : Option (Solution t extra) :=
  match ok : Inference.solve (extra ++ t.equations) with
  | none => none
  | some μ => some ⟨μ, Inference.solve_principal ok⟩

variable {t : Table w ns n rows} {extra : Equations n} {m : Nat}

def Solution.assign (s : Solution t extra) (δ : Fin n → Ty m) (ρ : Nat → Ty m) (x : Nat) :=
  Inference.Pattern.decode δ ρ (s.subst x)

/-- Every residual must occur in the exported type. A hidden type
argument may not silently default to a particular carrier. -/
def Solution.visible (s : Solution t extra) (a : TypeExpr n) : Bool :=
  let vars := (a.subst s.subst).vars
  (List.range t.next).all fun i => (s.subst i).vars.all vars.contains

/-- Under fixed enclosing parameters, interpretations of any two unifiers
that agree on the proposed type must agree on every allocated slot. -/
def Table.DeterminedBy (t : Table w ns n rows) (extra : Equations n) (a : TypeExpr n) : Prop :=
  ∀ (m : Nat) (δ : Fin n → Ty m) (σ τ : Inference.Subst (@Inference.Head.arity n)),
    Inference.Solves σ (extra ++ t.equations) → Inference.Solves τ (extra ++ t.equations) →
    ∀ v u : Nat → Ty m, Inference.Pattern.decode δ v (a.subst σ) = Inference.Pattern.decode δ u (a.subst τ) →
      ∀ i < t.next, Inference.Pattern.decode δ v (σ i) = Inference.Pattern.decode δ u (τ i)

end Silmaril.Logic.Lem.Pattern.Linker.Constraints
