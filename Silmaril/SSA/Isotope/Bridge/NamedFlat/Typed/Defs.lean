module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Defs
public import Silmaril.SSA.LambdaRTL.Version.Defs

/-! # Inferable typing of named RTL bodies

A typing context `Γ : V → Option (Ty α)` records the registers definitely
initialized at a program point, with their types. Each binder extends it
(`TyCtx.set`).

**Inferable values and operands.**
- `valTy`: variables read from `Γ`, `unit`, and pairs.
- `opTy`: a value, or a primitive applied to a value of its source type.
  Injections and `abort` carry no type annotation and are outside the
  fragment. This is the same operand fragment that `NamedFlat.operand`
  elaborates.

**Bodies** (`bodyTyped jump Γ β`). Bindings extend the context, a `case`
needs a sum-typed scrutinee, and every jump `br ℓ a` is checked by `jump`
at the inferred argument type. Two jump conditions are used:
- `labelJump lty`: the label's type is the argument's. This is how a target
  table is typed.
- `packJump lenv lty`: a jump to a destination with packet layout
  `lenv ℓ = some ys` carries the argument and the packet of `ys` read from
  `Γ`. This is how a source table is typed before versioning.

`packTyOf Γ ys` is the packet's type. It is defined only when every packed
register is definitely initialized.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL

universe w

variable {V K : Type w} {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

/-- Registers definitely initialized, with their types. -/
abbrev TyCtx (V : Type w) (α : Type) := V → Option (Ty α)

/-- Bind a register. -/
def TyCtx.set [DecidableEq V] (Γ : TyCtx V α) (x : V) (A : Ty α) : TyCtx V α :=
  fun k => if k = x then some A else Γ k

/-- Inferred type of a value. -/
def valTy (Γ : TyCtx V α) : Val V → Option (Ty α)
  | .var x => Γ x
  | .unit => some .unit
  | .pair a b => (valTy Γ a).bind fun A => (valTy Γ b).map (.product A)

/-- Inferred type of an operand. -/
def opTy (Γ : TyCtx V α) : Op V Φ → Option (Ty α)
  | .val a => valTy Γ a
  | .app f a => if valTy Γ a = some (instrSrc (τ := Ty α) f) then some (instrTrg (τ := Ty α) f) else none
  | _ => none

/-- **Checking an operand against an expected type.** Values and primitives
synthesize their type as in `opTy`. A raw injection `inl v` (or `inr v`) is
accepted only against a known expected sum type `A + B`, with `v`
synthesizing `A` (or `B`). Without an expected sum type it is rejected: an
unannotated injection does not synthesize its own type. -/
def opCheck (Γ : TyCtx V α) (expected : Option (Ty α)) : Op V Φ → Option (Ty α)
  | .inl v =>
      match expected with
      | some (.coprod A B) => if valTy Γ v = some A then some (.coprod A B) else none
      | _ => none
  | .inr v =>
      match expected with
      | some (.coprod A B) => if valTy Γ v = some B then some (.coprod A B) else none
      | _ => none
  | o => opTy Γ o

/-- **Name resolution agrees with the context**: every typed register
resolves to a slot of that type. -/
def Agree {n : Nat} (names : Names V n) (γ : BoundCtx (Ty α) n) (Γ : TyCtx V α) : Prop :=
  ∀ x A, Γ x = some A → ∃ i, names x = some i ∧ γ.get i = A

/-- **Versioning agrees with the context**: the versioned context holds each
register's type at its current version. -/
def VAgree (cur : V → Nat) (Γ : TyCtx V α) (Γ' : TyCtx (V × Nat) α) : Prop :=
  ∀ x A, Γ x = some A → Γ' (x, cur x) = some A

variable [DecidableEq V]

/-- Typing of a terminator, with jumps checked by `jump`. -/
def termTyped (jump : TyCtx V α → K → Ty α → Bool) : TyCtx V α → CFG.Term V K Φ → Bool
  | Γ, .br ℓ a =>
      match valTy Γ a with
      | some A => jump Γ ℓ A
      | none => false
  | Γ, .case o x t y u =>
      match opTy Γ o with
      | some (.coprod A B) => termTyped jump (Γ.set x A) t && termTyped jump (Γ.set y B) u
      | _ => false

/-- Typing of a body, with jumps checked by `jump`. -/
def bodyTyped (jump : TyCtx V α → K → Ty α → Bool) : TyCtx V α → CFG.Body V K Φ → Bool
  | Γ, .let1 x o β =>
      match opTy Γ o with
      | some A => bodyTyped jump (Γ.set x A) β
      | none => false
  | Γ, .let2 x y o β =>
      match opTy Γ o with
      | some (.product A B) => bodyTyped jump ((Γ.set x A).set y B) β
      | _ => false
  | Γ, .term τ => termTyped jump Γ τ

/-- **Typing with declared binders.** As `bodyTyped`, but each `let1 x o`
checks `o` against the declared type `decl x` (`opCheck`). Declarations are
the explicit typed witnesses for binders whose operand is an injection. -/
def bodyTypedD (decl : V → Option (Ty α)) (jump : TyCtx V α → K → Ty α → Bool) :
    TyCtx V α → CFG.Body V K Φ → Bool
  | Γ, .let1 x o β =>
      match opCheck Γ (decl x) o with
      | some A => bodyTypedD decl jump (Γ.set x A) β
      | none => false
  | Γ, .let2 x y o β =>
      match opTy Γ o with
      | some (.product A B) => bodyTypedD decl jump ((Γ.set x A).set y B) β
      | _ => false
  | Γ, .term τ => termTyped jump Γ τ

/-- Target jumps: the label's type is the argument's. -/
def labelJump (lty : K → Option (Ty α)) : TyCtx V α → K → Ty α → Bool :=
  fun _ ℓ A => decide (lty ℓ = some A)

/-- The type of the packet of `ys`, when every packed register is initialized. -/
def packTyOf (Γ : TyCtx V α) : List V → Option (Ty α)
  | [] => some .unit
  | y :: ys => (Γ y).bind fun A => (packTyOf Γ ys).map (.product A)

/-- Source jumps under versioning: a destination with packet layout `ys` takes
the argument and the packet. -/
def packJump (lenv : K → Option (List V)) (lty : K → Option (Ty α)) : TyCtx V α → K → Ty α → Bool :=
  fun Γ ℓ A =>
    match lenv ℓ with
    | none => decide (lty ℓ = some A)
    | some ys =>
        match packTyOf Γ ys with
        | some P => decide (lty ℓ = some (.product A P))
        | none => false

end Silmaril.Isotope.Bridge.NamedFlat
