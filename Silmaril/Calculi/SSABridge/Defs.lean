module

public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms
public import Silmaril.SSA.Isotope.LetIter.Defs

/-!
# Neel Krishnaswami's λ_iter in native LetIter

The intrinsic syntax is Neel Krishnaswami's (`ssa-v2`, `80df7ea`).
These translations are new. All variables, including the input context, are
positional. The free-name type is empty.
-/

@[expose] public section

namespace Silmaril.Calculi.SSABridge

open Isotope (BoundCtx)
open Isotope.LetIter

/-- Preserve each type constructor, including the empty type. -/
def typeCode {B : Type} : SSA.Ty B → Silmaril.Ty B
  | .base b => .base b
  | .unit => .unit
  | .prod a b => .product (typeCode a) (typeCode b)
  | .zero => .empty
  | .sum a b => .coprod (typeCode a) (typeCode b)

/-- The inverse on type codes. -/
def sourceType {B : Type} : Silmaril.Ty B → SSA.Ty B
  | .base b => .base b
  | .unit => .unit
  | .product a b => .prod (sourceType a) (sourceType b)
  | .empty => .zero
  | .coprod a b => .sum (sourceType a) (sourceType b)

/-- Keep the two instruction sets disjoint, even if their carriers coincide. -/
inductive Op (S : SSA.Sig) where
  | pure : S.POp → Op S
  | imp : S.EOp → Op S

variable {S : SSA.Sig}

instance : HasTy (Op S) (Silmaril.Ty S.Base) where
  src
    | .pure p => typeCode (S.psrc p)
    | .imp f => typeCode (S.esrc f)
  trg
    | .pure p => typeCode (S.ptrg p)
    | .imp f => typeCode (S.etrg f)

instance : HasEff (Op S) Bool where
  eff
    | .pure _ => false
    | .imp _ => true

/-- List head and last snoc both denote the most recent binder. -/
def context : (Γ : SSA.Ctx S) → BoundCtx (Silmaril.Ty S.Base) Γ.length
  | [] => .nil
  | A :: Γ => .snoc (context Γ) (typeCode A)

variable {Γ Δ : SSA.Ctx S} {A : S.Ty} {ε : SSA.Eff}

/-- Extract the positional part of a typed variable. -/
def index {Γ : SSA.Ctx S} {A : S.Ty} : SSA.Var Γ A → Fin Γ.length
  | .z => 0
  | .s x => (index x).succ

theorem lookup_index (x : SSA.Var Γ A) : (context Γ).get (index x) = typeCode A := by
  induction x with
  | z => rfl
  | s _ ih => exact ih

/-- Tabulate a function of typed variables in positional order. -/
def slots {X : Type} : {Γ : SSA.Ctx S} →
    (∀ ⦃A : S.Ty⦄, SSA.Var Γ A → X) → Fin Γ.length → X
  | [], _ => Fin.elim0
  | _ :: _, f => Fin.cases (f .z) (slots fun _ x => f (.s x))

/-- Translate simultaneous renaming on all in-scope positions. -/
def renMap (ρ : SSA.Ren Γ Δ) : Fin Γ.length → Fin Δ.length :=
  slots fun _ x => index (ρ x)

/-- Erase the typing derivation, retaining all computations and binder scopes. -/
def toIter {ε : SSA.Eff} {Γ : SSA.Ctx S} {A : S.Ty} : SSA.Tm S ε Γ A → LocallyNameless.Tm Empty (Op S) Γ.length
  | .var x => .bv (index x)
  | .pop p a => .op (.pure p) (toIter a)
  | .eop f a => .op (.imp f) (toIter a)
  | .let_ a b => .let₁ (toIter a) (toIter b)
  | .unit => .unit
  | .pair a b => .pair (toIter a) (toIter b)
  | .letpair a b => .let₂ (toIter a) (toIter b)
  | .inl a => .inl (toIter a)
  | .inr a => .inr (toIter a)
  | .case a b c => .case (toIter a) (toIter b) (toIter c)
  | .abort a => .abort (toIter a)
  | .iter a b => .iter (toIter a) (toIter b)

/-- Supply exact native typing as data for proof-relevant interpreters. -/
def derivation {ε : SSA.Eff} {Γ : SSA.Ctx S} {A : S.Ty} : (a : SSA.Tm S ε Γ A) →
    LocallyNameless.Derivation (Op S) .nil (context Γ) (toIter a) (typeCode A)
  | .var x => (lookup_index x) ▸ .bv
  | .pop p a => .op (f := Op.pure p) (derivation a)
  | .eop f a => .op (f := Op.imp f) (derivation a)
  | .let_ a b => .let₁ (derivation a) (derivation b)
  | .unit => .unit
  | .pair a b => .pair (derivation a) (derivation b)
  | .letpair a b => .let₂ (derivation a) (derivation b)
  | .inl a => .inl (derivation a)
  | .inr a => .inr (derivation a)
  | .case a b c => .case (derivation a) (derivation b) (derivation c)
  | .abort a => .abort (derivation a)
  | .iter a b => .iter (derivation a) (derivation b)

/-- Only pure terms may be substituted in the source theory. -/
def substitution (σ : SSA.Subst Γ Δ) : Fin Γ.length → LocallyNameless.Tm Empty (Op S) Δ.length :=
  slots fun _ x => toIter (σ x)

end Silmaril.Calculi.SSABridge
