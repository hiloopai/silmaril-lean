module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreProd.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Example.Defs

/-! # A pure pair result over a free atom

The signature of `PreProdExample` (pure `split : () → () × ()`, primitives
`lo ≤ hi : () × () → unit`) over the free atom `x : ()`.
`oprog l o` is `let (a, b) = split(x) in l(a, b)` (`keep`) or `l(b, a)`
(`swap`): both projections of a pure pair over a free name feed one effectful
operand, below the pair binder.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreProdExample

open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Tm)
open Structural.Finite.Stop.PureAtom.PreProd (PrSig)
open Structural.Finite.Stop.PureAtom.PreProdExample (PG Sig Ord)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)

/-- The free atom `x : ()`. -/
abbrev Γx : Ctx String (Ty Unit) := .snoc .nil (some "x") N

/-- `a, b` after `let (a, b) = …`. -/
abbrev βab : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc N).snoc N

/-- The operand `(a, b)` or `(b, a)`. -/
def argTm : Ord → Tm String Sig 2
  | .keep => .pair (.bv 1) (.bv 0)
  | .swap => .pair (.bv 0) (.bv 1)

def dArg : (o : Ord) → Derivation Sig Γx βab (argTm o) (.product N N)
  | .keep => .pair (.bv (ι := 1)) (.bv (ι := 0))
  | .swap => .pair (.bv (ι := 0)) (.bv (ι := 1))

/-- `let (a, b) = split(x) in l(…)`. -/
abbrev oprog (l : Lv) (o : Ord) : Tm String Sig 0 :=
  .let₂ (.op (.gen .split) (.fv "x")) (.op (.prim () l) (argTm o))

def dOprog (l : Lv) (o : Ord) :
    Derivation Sig Γx (BoundCtx.nil : BoundCtx (Ty Unit) 0) (oprog l o) Ty.unit :=
  .let₂ (.op (f := (PrSig.gen .split : Sig)) (.fv (A := N) rfl))
    (.op (f := (PrSig.prim () l : Sig)) (dArg o))

end Silmaril.Isotope.LetCase.Syntactic.OpenPreProdExample
