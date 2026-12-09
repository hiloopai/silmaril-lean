module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Directed.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Directed.Example.Defs

/-! # Two branching programs of two requests each

With `lo, hi : unit → unit + unit` and no other primitives, in the empty
context:
- `left := let x = lo() in case x of inl _ => lo() | inr _ => hi()`;
- `right := let x = hi() in case x of inl _ => hi() | inr _ => hi()`.

Over one non-atomic slot `p : unit × (unit + unit)`:
- `leftP := let (a, b) = p in case b of inl _ => lo(a) | inr _ => hi(a)`;
- `rightP := let (a, b) = p in case b of inl _ => hi(a) | inr _ => hi(a)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.DirectedExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open Ordered.Directed (DirSig)

local notation "U" => (Silmaril.unit : Ty Empty)
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit
abbrev Sig := DirSig PEmpty U C2

/-- `let x = lo() in case x of inl _ => lo() | inr _ => hi()`. -/
def dLeft : Derivation Sig Γ₀ .nil
    (.let₁ (.op .lo (Symbol.unit (Δ := (.nil : BoundCtx (Ty Empty) 0))).term)
      (.case (.bv 0) (.op .lo .unit) (.op .hi .unit))) C2 :=
  .let₁ (.op (f := DirSig.lo) (Symbol.unit (Δ := .nil)).derivation)
    (.case (.bv (ι := 0)) (.op (f := DirSig.lo) .unit) (.op (f := DirSig.hi) .unit))

/-- `let x = hi() in case x of inl _ => hi() | inr _ => hi()`. -/
def dRight : Derivation Sig Γ₀ .nil
    (.let₁ (.op .hi (Symbol.unit (Δ := (.nil : BoundCtx (Ty Empty) 0))).term)
      (.case (.bv 0) (.op .hi .unit) (.op .hi .unit))) C2 :=
  .let₁ (.op (f := DirSig.hi) (Symbol.unit (Δ := .nil)).derivation)
    (.case (.bv (ι := 0)) (.op (f := DirSig.hi) .unit) (.op (f := DirSig.hi) .unit))

/-- One bound slot `p : unit × (unit + unit)`, which is not an atom. -/
abbrev βp : BoundCtx (Ty Empty) 1 := .snoc .nil (Silmaril.product U C2)

/-- `let (a, b) = p in case b of inl _ => lo(a) | inr _ => hi(a)`. -/
def dLeftP : Derivation Sig Γ₀ βp
    (.let₂ (.bv 0) (.case (.bv 0) (.op .lo (.bv 2)) (.op .hi (.bv 2)))) C2 :=
  .let₂ (.bv (ι := 0))
    (.case (.bv (ι := 0)) (.op (f := DirSig.lo) (.bv (ι := 2))) (.op (f := DirSig.hi) (.bv (ι := 2))))

/-- `let (a, b) = p in case b of inl _ => hi(a) | inr _ => hi(a)`. -/
def dRightP : Derivation Sig Γ₀ βp
    (.let₂ (.bv 0) (.case (.bv 0) (.op .hi (.bv 2)) (.op .hi (.bv 2)))) C2 :=
  .let₂ (.bv (ι := 0))
    (.case (.bv (ι := 0)) (.op (f := DirSig.hi) (.bv (ι := 2))) (.op (f := DirSig.hi) (.bv (ι := 2))))

/-- The environment `p = ((), inl ())`. -/
def ρp : Isotope.Semantics.BoundEnv (Val Empty) βp :=
  Isotope.Semantics.BoundEnv.snoc (fun i => i.elim0) (PUnit.unit, Sum.inl PUnit.unit)

theorem atomic_nil : Atomic (.nil : BoundCtx (Ty Empty) 0) := fun i => i.elim0

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.DirectedExample
