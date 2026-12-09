module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Defs

/-! # Finite packet normalization

**Retractions** (`Retract pe A B`). A retraction of `A` onto `B` consists of
operation-free terms `enc : A ⊢ B` and `dec : B ⊢ A`, their typings, and a
derivable `let x := enc p; dec x ≡ p`. This is exactly the data
`reparam_equiv'` needs to move a row from `A` to `B`.

**Packets of enumerations.**
- `packL [T₁, …, Tₖ] = T₁ × (T₂ × (… × unit))` is the packet of `k`
  registers.
- A row with a `unit` argument has type `unit × packL Ts` (`regRowTy`). A
  row with an argument of type `P` has type `P × packL Ts` (`argRowTy`).
- `enumMul A E` distributes `A × E` over the sums of `A`:
  `unit ⊗ E = E` and `(A + B) ⊗ E = A ⊗ E + B ⊗ E`.
- `enumL Ts` is the enumeration `T₁ ⊗ (T₂ ⊗ (… ⊗ unit))`.
- `isUC` recognizes the types built from `unit` and `+`, the finite register
  types the normalization covers. `empty` is excluded.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {α Φ : Type} [HasTy Φ (Ty α)]

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

variable (Φ) in
/-- **A retraction of `A` onto `B`.** -/
structure Retract {ε : Type} [HasEff Φ ε] (pe : ε) (A B : Ty α) where
  enc : LetCase.LocallyNameless.Tm Empty Φ 1
  dec : LetCase.LocallyNameless.Tm Empty Φ 1
  encD : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
    ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) enc B
  decD : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
    ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc B) dec A
  encF : opFree enc = true
  decF : opFree dec = true
  ret : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A)
    (Morphism.CaseIter.embed (.let₁ enc (atTop dec))) (.bv 0) A

/-- Types built from `unit` and sums. -/
def isUC : Ty α → Bool
  | .unit => true
  | .coprod A B => isUC A && isUC B
  | _ => false

/-- `A ⊗ E`: the product distributed over the sums of `A`. -/
def enumMul : Ty α → Ty α → Ty α
  | .coprod A B, E => .coprod (enumMul A E) (enumMul B E)
  | .unit, E => E
  | A, E => .product A E

/-- The packet of the register types, in order. -/
def packL : List (Ty α) → Ty α
  | [] => .unit
  | T :: Ts => .product T (packL Ts)

/-- The enumeration of the packet. -/
def enumL : List (Ty α) → Ty α
  | [] => .unit
  | T :: Ts => enumMul T (enumL Ts)

/-- A row with a `unit` argument and the registers' packet. -/
abbrev regRowTy (Ts : List (Ty α)) : Ty α := .product .unit (packL Ts)

/-- A row with an argument of type `P` and the registers' packet. -/
abbrev argRowTy (P : Ty α) (Ts : List (Ty α)) : Ty α := .product P (packL Ts)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
