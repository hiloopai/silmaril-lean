module

public import Silmaril.Logic.Isabelle.Logics.CTT.Defs

@[expose] public section

/-! # CTT derivations at a fixed abstraction domain -/

namespace Silmaril.Logic.Isabelle.Logics.CTT.Uniform

/-- An annotation that can be inserted under any binder without capture. -/
structure Domain where
  type : Ty true
  rename_closed : ∀ r, type.rename r = type
  subst_closed : ∀ σ, type.subst σ = type

def naturals : Domain := ⟨.nat, fun _ => rfl, fun _ => rfl⟩

/-- Restore the same domain on every lambda. Existing annotations are
overwritten, so the result depends only on the erased expression. -/
def annotate (D : Domain) {w : Bool} {k : Kind} : Expr w k → Expr true k
  | .var n => .var n
  | .zero => .zero
  | .succ a => .succ (annotate D a)
  | .recN p a b => .recN (annotate D p) (annotate D a) (annotate D b)
  | .inl a => .inl (annotate D a)
  | .inr b => .inr (annotate D b)
  | .casesSum p c d => .casesSum (annotate D p) (annotate D c) (annotate D d)
  | .pair a b => .pair (annotate D a) (annotate D b)
  | .split p c => .split (annotate D p) (annotate D c)
  | .lam b => .abs D.type (annotate D b)
  | .abs _ b => .abs D.type (annotate D b)
  | .app f a => .app (annotate D f) (annotate D a)
  | .eq => .eq
  | .tt => .tt
  | .contr a => .contr (annotate D a)
  | .nat => .nat
  | .empty => .empty
  | .unit => .unit
  | .plus A B => .plus (annotate D A) (annotate D B)
  | .pi A B => .pi (annotate D A) (annotate D B)
  | .sigma A B => .sigma (annotate D A) (annotate D B)
  | .id A a b => .id (annotate D A) (annotate D a) (annotate D b)

variable {w : Bool}

def restore (D : Domain) : Judgment w → Judgment true
  | .form Γ A => .form (Γ.map (annotate D)) (annotate D A)
  | .eqtype Γ A B => .eqtype (Γ.map (annotate D)) (annotate D A) (annotate D B)
  | .elem Γ a A => .elem (Γ.map (annotate D)) (annotate D a) (annotate D A)
  | .eqelem Γ a b A => .eqelem (Γ.map (annotate D)) (annotate D a) (annotate D b) (annotate D A)
  | .reduce Γ a b => .reduce (Γ.map (annotate D)) (annotate D a) (annotate D b)

/-- Only rules which produce or compute with a lambda need a domain
restriction. All product formation and application rules remain available.
The test inspects syntax, including the indices in the domain. -/
def permits (D : Domain) : Rule → List (Judgment w) → Prop
  | .ProdI, .form _ A :: _ | .ProdIL, .form _ A :: _
  | .ProdC, .elem _ _ A :: _ | .ProdC2, .elem _ _ (.pi A _) :: _ => annotate D A = D.type
  | _, _ => True

def system (D : Domain) (w red : Bool) : Silmaril.Consequence.DerivationSystem (Judgment w) where
  Rule := Rule
  Instance r ps j := Step w red r ps j ∧ permits D r ps

def presentation (D : Domain) (w red : Bool) : Axioms :=
  Ground.axioms (system D w red) (code w)

abbrev proves (D : Domain) (w red : Bool) (H : List (Judgment w)) (j : Judgment w) :=
  (Isabelle.logic.{0} (presentation D w red)).Derives Ground.signature
    (sentence '' {a | a ∈ H}) (sentence j)

end Silmaril.Logic.Isabelle.Logics.CTT.Uniform
