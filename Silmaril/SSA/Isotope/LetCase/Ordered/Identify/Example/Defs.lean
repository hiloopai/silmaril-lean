module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Identify.Defs

/-! # Two coin primitives identified

`TwoOp` has two effectful primitives `f, g : unit → unit + unit`. The collapse
`toF` sends both to `f`, so `identTheory toF` relates `op g t` and `op f t`.

Over one bound `y : unit`:
- `swapL := let x = g(y) in f(y)`;
- `swapR := let x = f(y) in g(y)`.

Both collapse to `let x = f(y) in f(y)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Ordered.Identify.Example

open Silmaril.Isotope.LetCase.LocallyNameless (Tm Derivation)

/-- Two primitives with the same type. -/
inductive TwoOp where
  | f
  | g
  deriving DecidableEq

instance : HasTy TwoOp (Ty Empty) :=
  ⟨fun _ => Silmaril.unit, fun _ => Silmaril.coprod Silmaril.unit Silmaril.unit⟩

/-- Identify both primitives with `f`. -/
def toF : Collapse (α := Empty) TwoOp where
  map _ := .f
  idem _ := rfl
  source _ := rfl
  target _ := rfl

local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

/-- One bound `y : unit`. -/
abbrev βy : BoundCtx (Ty Empty) 1 := .snoc .nil Silmaril.unit

/-- `let x = g(y) in f(y)`. -/
abbrev swapL : Tm Empty TwoOp 1 := .let₁ (.op .g (.bv 0)) (.op .f (.bv 1))

/-- `let x = f(y) in g(y)`. -/
abbrev swapR : Tm Empty TwoOp 1 := .let₁ (.op .f (.bv 0)) (.op .g (.bv 1))

def dL : Derivation TwoOp (Ctx.nil : Ctx Empty (Ty Empty)) βy swapL C2 :=
  .let₁ (.op .bv) (.op (.bv (ι := 1)))

def dR : Derivation TwoOp (Ctx.nil : Ctx Empty (Ty Empty)) βy swapR C2 :=
  .let₁ (.op .bv) (.op (.bv (ι := 1)))

end Silmaril.Isotope.LetCase.Ordered.Identify.Example
