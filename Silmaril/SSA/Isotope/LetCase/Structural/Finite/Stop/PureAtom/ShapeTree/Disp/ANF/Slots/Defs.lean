module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect.Defs

/-! # Requests over compound input slots

The operations of `EffectExample` (`k1, k2 : atom → atom` requests) over
contexts whose slots are not atoms.
- `slots`: `p : atom × atom`, `x : atom`, `w : unit + (unit + atom)` (`w`
  newest). The two compound slots are separated by an atom, so opening the
  older one exchanges it past `x` and `w`.
- `split12`: `let (a, b) = p in case w of inl _ ⇒ k1(k2(b)) | inr v ⇒
  case v of inl _ ⇒ k1(k2(x)) | inr z ⇒ k1(k2(z))`; `split21` requests in
  the opposite order in every branch.
- `emptySlot`: `x : atom`, `e : empty`; `nest12e = k1(k2(x))` and
  `nest21e = k2(k1(x))` over it.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SlotsExample

open LocallyNameless (Tm)
open EffectExample (EOp)

abbrev P : Ty Unit := .product (.base ()) (.base ())
abbrev W : Ty Unit := .coprod .unit (.coprod .unit (.base ()))

abbrev slots : BoundCtx (Ty Unit) 3 := ((BoundCtx.nil.snoc P).snoc (.base ())).snoc W
abbrev emptySlot : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc (.base ())).snoc .empty

/-- Under `let₂` and the branches: `b` is `#1` in the first branch, `x` is
`#5` and `z` is `#0` in the nested ones. -/
def split (f g : EOp) : Tm Empty EOp 3 :=
  .let₂ (.bv 2) (.case (.bv 2) (.op f (.op g (.bv 1)))
    (.case (.bv 0) (.op f (.op g (.bv 5))) (.op f (.op g (.bv 0)))))

def split12 : Tm Empty EOp 3 := split .k1 .k2
def split21 : Tm Empty EOp 3 := split .k2 .k1

def nest12e : Tm Empty EOp 2 := .op .k1 (.op .k2 (.bv 1))
def nest21e : Tm Empty EOp 2 := .op .k2 (.op .k1 (.bv 1))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SlotsExample
