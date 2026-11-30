module

public import Silmaril.Calculi.Duoidal.Defs
public import Silmaril.Calculi.Duoidal.Model

/-! # Interpretation of typed duoidal terms and premises -/

@[expose] public section

namespace Silmaril.Calculi.Duoidal

universe u v w x

variable {O : Type w} {S : Signature.{u, v}}

def Model.monoidal (M : Model.{w, x} O) : Tensor → Monoidal M.category
  | .seq => M.seq
  | .par => M.par

/-- Evaluate each unit and tensor node in the corresponding monoidal structure. -/
def Obj.eval (M : Model.{w, x} O) {Atom : Type u} (atom : Atom → O) : Obj Atom → O
  | .atom a => atom a
  | .unit t => (M.monoidal t).unit
  | .tensor t A B => (M.monoidal t).obj (eval M atom A) (eval M atom B)

/-- Assign objects to atoms and homs to arrow generators with the designated
source and target. -/
structure Interpretation (S : Signature.{u, v}) (M : Model.{w, x} O) where
  atom : S.Atom → O
  arrow {A B : Obj S.Atom} : S.Arrow A B → M.category.Hom (A.eval M atom) (B.eval M atom)

namespace Interpretation

variable {M : Model.{w, x} O} (E : Interpretation S M)

abbrev obj (A : Obj S.Atom) : O := A.eval M E.atom

/-- Evaluate terms as homs between the interpretations of their endpoints. -/
def eval {A B : Obj S.Atom} : Term S A B → M.category.Hom (E.obj A) (E.obj B)
  | .gen g => E.arrow g
  | .id A => M.category.id (E.obj A)
  | .comp f g => M.category.comp (eval f) (eval g)
  | .tensor t f g => (M.monoidal t).map (eval f) (eval g)
  | .assoc t A B C => ((M.monoidal t).assoc (E.obj A) (E.obj B) (E.obj C)).hom
  | .assocInv t A B C => ((M.monoidal t).assoc (E.obj A) (E.obj B) (E.obj C)).inv
  | .leftUnitor t A => ((M.monoidal t).leftUnitor (E.obj A)).hom
  | .leftUnitorInv t A => ((M.monoidal t).leftUnitor (E.obj A)).inv
  | .rightUnitor t A => ((M.monoidal t).rightUnitor (E.obj A)).hom
  | .rightUnitorInv t A => ((M.monoidal t).rightUnitor (E.obj A)).inv
  | .chi A B C D => M.duoidal.chi (E.obj A) (E.obj B) (E.obj C) (E.obj D)
  | .mu => M.duoidal.mu
  | .delta => M.duoidal.delta
  | .u => M.duoidal.u

def SatisfiesEquations (Γ : Context S) : Prop :=
  ∀ {A B : Obj S.Atom} {f g : Term S A B}, Γ.equation f g → E.eval f = E.eval g

theorem satisfiesEquations_empty : E.SatisfiesEquations (Context.empty S) :=
  fun h => False.elim h

end Interpretation

/-- Satisfaction of the declared equations and directed premises in a Pos-enriched
model. Each premise is interpreted in the hom shared by its two terms. -/
structure Satisfies (M : PosModel.{w, x} O) (E : Interpretation S M.toModel)
    (Γ : Context S) : Prop where
  equations : E.SatisfiesEquations Γ
  refinements : ∀ {A B : Obj S.Atom} {f g : Term S A B},
    Γ.refinement f g → M.le (E.eval f) (E.eval g)

theorem Satisfies.empty (M : PosModel.{w, x} O) (E : Interpretation S M.toModel) :
    Satisfies M E (Context.empty S) :=
  ⟨E.satisfiesEquations_empty, fun h => False.elim h⟩

end Silmaril.Calculi.Duoidal
