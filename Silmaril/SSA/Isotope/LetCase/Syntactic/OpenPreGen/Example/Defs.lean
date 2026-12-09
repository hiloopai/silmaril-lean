module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreGen.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # A free atom inside a nested pure application, below a binder

The signature of `PreGenExample`: constants `zero one : unit → ()`, binary
pure generators `mixA mixB : () × () → ()`, and effectful primitives
`lo ≤ hi : () → unit`. The free context is `x : ()`.

`body l m c` is `let y = c() in l(m(x, y))`. Below the binder `y`, the operand
of the effectful primitive `l` is the nested pure application `m(x, y)`,
which holds the free atom `x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreGenExample

open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Tm)
open Structural.Finite.Stop.PureAtom.PreGen (GSig)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lit Mix Gen Lv Sig N)

/-- The free atom `x : ()`. -/
abbrev Γx : Ctx String (Ty Unit) := .snoc .nil (some "x") N

/-- `let y = c() in l(m(x, y))`. -/
abbrev body (l : Lv) (m : Mix) (c : Lit) : Tm String Sig 0 :=
  .let₁ (.op (.gen (.lit c)) .unit) (.op (.prim () l) (.op (.gen (.mix m)) (.pair (.fv "x") (.bv 0))))

def dBody (l : Lv) (m : Mix) (c : Lit) :
    Derivation Sig Γx (BoundCtx.nil : BoundCtx (Ty Unit) 0) (body l m c) Ty.unit :=
  .let₁ (.op (f := (GSig.gen (.lit c) : Sig)) .unit)
    (.op (f := (GSig.prim () l : Sig))
      (.op (f := (GSig.gen (.mix m) : Sig)) (.pair (.fv (A := N) rfl) (.bv (ι := 0)))))

end Silmaril.Isotope.LetCase.Syntactic.OpenPreGenExample
