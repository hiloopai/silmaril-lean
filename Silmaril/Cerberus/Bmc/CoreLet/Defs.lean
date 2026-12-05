module

public import Silmaril.Cerberus.Bmc.CoreGuard.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreLet

open Core CoreGuard Preexec

/-- Extend only the body scope, with the same key equality as Core `Env`.
The RHS guard must already have been computed in the outer scope. -/
def extend {σ : Type} (ρ : Bindings Sym σ) (s : Sym) (g : Guard σ) : Bindings Sym σ :=
  fun t => if t.key = s.key then some g else ρ t

/-- One Boolean base-pattern let, with a let-free RHS and body checked in
separate scopes. The middle index forgets only pure base-type annotations. -/
inductive Lowers {M : MemoryModel} {σ : Type} (ρ : Bindings Sym σ) :
    Pexpr M BaseType Sym → Pexpr M Unit Sym → Guard σ → Prop where
  | let_ {ann pann : List Annot} {s : Sym} {rhs body : Pexpr M BaseType Sym}
      {rhs' body' : Pexpr M Unit Sym} {g h : Guard σ} :
      CoreGuard.Lowers ρ rhs rhs' g → CoreGuard.Lowers (extend ρ s g) body body' h →
      Lowers ρ (.mk ann .boolean (.let_ (.mk pann (.base (some s, .boolean))) rhs body))
        (.mk ann () (.let_ (.mk pann (.base (some s, .boolean))) rhs' body')) h

/-- Check one pure Boolean `let` with a named Boolean base pattern. The RHS
and body are in the let-free `CoreGuard` fragment. The RHS is checked in the
outer environment; only the body sees the derived binding. This is not an
expression-body (`ExprNode.let_`) or sequence-result binding pass. -/
def produce {M : MemoryModel} {σ : Type} (ρ : Bindings Sym σ) :
    Pexpr M BaseType Sym → Option (Guard σ)
  | .mk _ .boolean (.let_ (.mk _ (.base (some s, .boolean))) rhs body) =>
    match CoreGuard.produce ρ rhs with
    | some g => CoreGuard.produce (extend ρ s g) body
    | none => none
  | _ => none

end Silmaril.Cerberus.Bmc.CoreLet
