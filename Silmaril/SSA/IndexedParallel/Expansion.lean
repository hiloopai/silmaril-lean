module

public import Silmaril.SSA.IndexedParallel.Syntax
import Silmaril.Proofs.SSA.IndexedParallel.Translate

/-! # Parallel presentations modulo identical typed expansion -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

namespace Term
variable {p : Profile}

theorem expand_unit : (unit : Term p P Γ β Silmaril.unit).expand = ⟨_, .unit⟩ := rfl

theorem expand_pair (a : Term p P Γ β A) (b : Term p P Γ β B) :
    (a.pair b).expand = a.expand.pair b.expand := rfl

theorem expand_let₂ (a : Term p P Γ β (product A B)) (b : Term p P Γ (.snoc (.snoc β A) B) C) :
    (a.let₂ b).expand = a.expand.let₂ b.expand := rfl

theorem expand_inl (a : Term p P Γ β A) :
    (a.inl (B := B)).expand = a.expand.inl (h := LetParIter.hasCase) := rfl

theorem expand_inr (b : Term p P Γ β B) :
    (b.inr (A := A)).expand = b.expand.inr (h := LetParIter.hasCase) := rfl

theorem expand_case (a : Term p P Γ β (coprod A B))
    (l : Term p P Γ (.snoc β A) C) (r : Term p P Γ (.snoc β B) C) :
    (a.case l r).expand = Expr.case (h := LetParIter.hasCase) a.expand l.expand r.expand := rfl

theorem expand_abort (a : Term p P Γ β empty) :
    (a.abort (A := A)).expand = a.expand.abort (h := LetParIter.hasCase) := rfl

theorem expand_quote (p : Profile) (a : Expr P Γ β A) : (Term.quote p a).expand = a :=
  Proofs.expand_quote p a

theorem expand_map (σ : P ⟶ Q) (a : Term p P Γ β A) :
    (a.map σ).expand = a.expand.map σ :=
  Proofs.expand_map σ a

theorem quote_map (p : Profile) (σ : P ⟶ Q) (a : Expr P Γ β A) :
    Term.quote p (a.map σ) = (Term.quote p a).map σ :=
  Proofs.quote_map p σ a

theorem expand_slot (X : Fin k → τ) (i : Fin k) :
    (Term.slot (p := p) (P := P) (Γ := Γ) β X i).expand = field β X i :=
  Proofs.expand_slot X i

theorem expand_get (s : Spelling p k) (X : Fin k → τ) (i : Fin k) (a : Term p P Γ β (result X)) :
    (Term.get s X i a).expand = IndexedParallel.letTuple X a.expand (field β X i) :=
  congrArg (IndexedParallel.letTuple X a.expand) (expand_slot X i)

theorem indexed_not_injective (P : InstrSig τ ε) (Γ : Ctx ν τ) (β : BoundCtx τ n) :
    ¬ Function.Injective (Term.expand : Term .indexed P Γ β Silmaril.unit → Expr P Γ β Silmaril.unit) :=
  Proofs.indexed_not_injective P Γ β

/-- Equate spellings precisely when they lower to the same term *and* derivation. -/
def split (p : Profile) (P : InstrSig τ ε) (Γ : Ctx ν τ) (β : BoundCtx τ n) (A : τ) :
    IndexedProducts.Split (Term p P Γ β A) (Expr P Γ β A) :=
  ⟨expand, quote p, expand_quote p⟩

theorem class_roundTrip (a : Term p P Γ β A) :
    (split p P Γ β A).classOf (quote p a.expand) = (split p P Γ β A).classOf a :=
  (split p P Γ β A).quote_expand_class a

end Term
end Silmaril.SSA.IndexedParallel
