module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs

/-! # A pure pair result and a pure unit result around an ordered primitive

One atom sort `()` and one bound atom `x : ()`. The signature has:
- the pure generator `split : () → () × ()`, with two atom leaves;
- the pure generator `note : unit → unit`, with no leaf;
- effectful primitives `lo ≤ hi : () × () → unit`.

`prog l o` is `let (a, b) = split(x) in l(a, b)` (`o = keep`) or
`l(b, a)` (`o = swap`): both projections of the pure pair feed one effectful
operand. `noted l o` is `note(prog l o)`: an effectful argument to a pure
unit-result generator.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy)
open PreGenExample (Lv N Δx)

/-- Two pure generators. -/
inductive PG where
  | split | note
  deriving DecidableEq

/-- Argument types of the pure generators. -/
abbrev PG.src : PG → Ty Unit
  | .split => N
  | .note => .unit

/-- Result trees of the pure generators: a pair of atoms, and unit. -/
abbrev PG.trg : PG → PTy Unit
  | .split => .pair (.atom ()) (.atom ())
  | .note => .unit

/-- Pure `split`, `note`; primitives `() × () → unit`. -/
abbrev Sig := PrSig PG PG.src PG.trg Unit (fun _ => Lv) (fun _ => .product N N) (fun _ => Ty.unit)

/-- The order of the operand pair. -/
inductive Ord where
  | keep | swap
  deriving DecidableEq

/-- `x`. -/
abbrev vX : Free Sig false Δx N := .var 0 () rfl

/-- `a, b` after `let (a, b) = …`. -/
abbrev Δab : BoundCtx (Ty Unit) 3 := (Δx.snoc N).snoc N

/-- The operand `(a, b)` or `(b, a)`. -/
def vArg : Ord → Free Sig false Δab (.product N N)
  | .keep => .pair (.var 1 () rfl) (.var 0 () rfl)
  | .swap => .pair (.var 0 () rfl) (.var 1 () rfl)

/-- `let (a, b) = split(x) in l(…)`. -/
abbrev prog (l : Lv) (o : Ord) : Tm Empty Sig 1 :=
  .let₂ (.op (.gen .split) vX.term) (.op (.prim () l) (vArg o).term)

abbrev dProg (l : Lv) (o : Ord) : Derivation Sig Γ₀ Δx (prog l o) Ty.unit :=
  .let₂ (.op (f := (PrSig.gen .split : Sig)) vX.derivation)
    (.op (f := (PrSig.prim () l : Sig)) (vArg o).derivation)

/-- `note(prog l o)`. -/
abbrev noted (l : Lv) (o : Ord) : Tm Empty Sig 1 := .op (.gen .note) (prog l o)

abbrev dNoted (l : Lv) (o : Ord) : Derivation Sig Γ₀ Δx (noted l o) Ty.unit :=
  .op (f := (PrSig.gen .note : Sig)) (dProg l o)

theorem prog_keep (l : Lv) :
    prog l .keep = .let₂ (.op (.gen .split) (.bv 0)) (.op (.prim () l) (.pair (.bv 1) (.bv 0))) :=
  rfl

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdExample
