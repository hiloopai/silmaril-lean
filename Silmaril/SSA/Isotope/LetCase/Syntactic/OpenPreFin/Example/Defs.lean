module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreFin.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Example.Defs

/-! # A free pair name into a product-input generator

The signature of `PreFinExample` (pure `h : (unit + unit) × (unit + unit) → () + unit`,
pure `g`, primitives `lo ≤ hi : () → unit`) over the free name
`x : (unit + unit) × (unit + unit)`.
- `ouse l` is `case h(x) of inl a => l(a) | inr _ => ()`;
- `olit l` is the same at the literal pair `(b₀, b₁)` in place of `x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreFinExample

open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Tm)
open Structural.Finite.Stop.PureAtom.PreFin (FinSig)
open Structural.Finite.Stop.PureAtom.PreFinExample (Sig hOp R Pair2)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)

/-- The type `(unit + unit) × (unit + unit)`. -/
abbrev P2 : Ty Unit := Pair2.ty

/-- The free name `x : (unit + unit) × (unit + unit)`. -/
abbrev Γx : Ctx String (Ty Unit) := .snoc .nil (some "x") P2

/-- `case h(x) of inl a => l(a) | inr _ => ()`. -/
abbrev ouse (l : Lv) : Tm String Sig 0 :=
  .case (.op hOp (.fv "x")) (.op (FinSig.eprim () l) (.bv 0)) .unit

/-- `case h((b₀, b₁)) of inl a => l(a) | inr _ => ()`. -/
abbrev olit (l : Lv) : Tm String Sig 0 :=
  .case (.op hOp (.pair (.inl .unit) (.inr .unit))) (.op (FinSig.eprim () l) (.bv 0)) .unit

def dOuse (l : Lv) : Derivation Sig Γx (BoundCtx.nil : BoundCtx (Ty Unit) 0) (ouse l) Ty.unit :=
  .case (.op (f := hOp) (.fv (A := P2) rfl)) (.op (f := (FinSig.eprim () l : Sig)) (.bv (ι := 0)))
    .unit

def dOlit (l : Lv) : Derivation Sig Γx (BoundCtx.nil : BoundCtx (Ty Unit) 0) (olit l) Ty.unit :=
  .case (.op (f := hOp) (.pair (.inl .unit) (.inr .unit)))
    (.op (f := (FinSig.eprim () l : Sig)) (.bv (ι := 0))) .unit

end Silmaril.Isotope.LetCase.Syntactic.OpenPreFinExample
