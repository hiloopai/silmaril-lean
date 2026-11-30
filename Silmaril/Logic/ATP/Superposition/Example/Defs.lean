module

public import Silmaril.Logic.ATP.Superposition.Defs

@[expose] public section

namespace Silmaril.Logic.ATP.Superposition.Example

open Silmaril.Consequence Silmaril.Logic.Institution Silmaril.Logic.Institution.Examples

inductive Op : (n : Nat) → (Fin n → Unit) → Unit → Type where
  | a : Op 0 (fun _ => ()) ()
  | f : Op 1 (fun _ => ()) ()

inductive Rel : (n : Nat) → (Fin n → Unit) → Type where
  | p : Rel 1 (fun _ => ())

def signature : FOL.Signature := ⟨⟨Unit, Op⟩, Rel⟩

def a : GroundTerm signature () := .app Op.a Fin.elim0

def f {k : Nat} {Γ : Fin k → signature.S}
    (t : EQ.Term signature.toSignature Γ ()) : EQ.Term signature.toSignature Γ () :=
  .app Op.f (fun _ => t)

def x : EQ.Term signature.toSignature (fun _ : Fin 1 => ()) () := .var 0

/-- The matrix for `fof(identity, axiom, ! [X] : (f(X) = X)).` -/
def identity : FOL.Formula signature (fun _ : Fin 1 => ()) := .eq (f x) x

/-- The matrix of the negated ground conjecture. -/
def counterexample : FOL.Formula signature Fin.elim0 := .not (.eq (f (f a)) (f a))

def presentation : Presentation FOL.institution := ⟨signature, ∅⟩

/-- The goal is `fof(goal, conjecture, f(f(a)) = f(a)).` -/
def problem : Problem presentation :=
  ⟨[universalClosure identity], .theoremhood ⟨Fin.elim0, .eq (f (f a)) (f a)⟩⟩

def unitEquality : ClosedClause signature := ⟨1, _, [.pos (.eq (f x) x)]⟩
def disequality : ClosedClause signature := ground [.neg (.eq (f (f a)) (f a))]
def reflexiveDisequality : ClosedClause signature := ground [.neg (.eq (f a) (f a))]

/-- Symbol count on the ground terms of this particular unary signature. -/
def weight : {s : signature.S} → GroundTerm signature s → Nat
  | _, .var i => i.elim0
  | _, .app Op.a _ => 1
  | _, .app Op.f args => 1 + weight (args 0)

def gt {s : signature.S} (t u : GroundTerm signature s) : Prop := weight t > weight u

def lines : List (Line Rule (ClosedClause signature)) :=
  [.assume unitEquality, .assume disequality,
   .infer .intoDisequality reflexiveDisequality [0, 1], .infer .equalityResolution (ground []) [2]]

def p : Atom signature (fun _ : Fin 1 => ()) := .rel Rel.p fun _ => x

/-- A matrix from `cnf(mixed, axiom, (p(X) | f(X) != X | p(X))).` -/
def mixed : FOL.Formula signature (fun _ : Fin 1 => ()) :=
  disj (disj p.toFormula (.not identity)) p.toFormula

end Silmaril.Logic.ATP.Superposition.Example
