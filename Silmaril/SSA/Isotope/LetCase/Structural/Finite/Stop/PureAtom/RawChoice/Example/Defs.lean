module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect.Defs

/-! # Raw choice primitive on erased terms

The operations of `EffectExample` (`k1, k2 : atom → atom` requests,
`s : atom → unit + unit` declared pure) with the total choice `chE`
answering `s` by `inl ()`, over erased terms with input `x` at `var 0`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.RawExample

open EffectExample (EOp)

/-- The answer `inl ()` of `s`. -/
def vs : CVal Unit EOp (instrTrg (τ := Ty Unit) EOp.s) := Sum.inl PUnit.unit

/-- Answer `s` by `inl ()`; the requests are not answered by the choice. -/
def chE : Choice Unit EOp
  | .s, _ => some vs
  | .k1, _ => none
  | .k2, _ => none

/-- The input atom, carrying input code `0`. -/
def x : _root_.Silmaril.Isotope.Value (RAtom Unit EOp) := .atom ⟨(), .input 0⟩

/-- The environment with `x` at every position. -/
def env : LambdaSSA.Semantics.Env (RAtom Unit EOp) := fun _ => x

def nest12 : LambdaSSA.Tm EOp := .op .k1 (.op .k2 (.var 0))
def nest21 : LambdaSSA.Tm EOp := .op .k2 (.op .k1 (.var 0))
def test : LambdaSSA.Tm EOp := .op .s (.var 0)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.RawExample
