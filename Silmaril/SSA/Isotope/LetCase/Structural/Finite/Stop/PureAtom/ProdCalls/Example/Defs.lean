module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Defs

/-! # A Boolean query over leaves that call a pure product primitive

`test : atom → unit + unit` and `split : atom → atom × atom` are declared
pure; `send` is a request. The signature has a pure sum result, so the
signature-wide product condition fails. The leaves call `split` and send one
component of its result.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open _root_.Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool (boolTy QTree ProdLeaf)

inductive MixOp where
  | test
  | split
  | send
  deriving DecidableEq

instance : HasTy MixOp (Ty Unit) where
  src _ := .base ()
  trg
    | .test => boolTy
    | .split => .product (.base ()) (.base ())
    | .send => .unit

instance : HasEff MixOp Bool where
  eff
    | .test => false
    | .split => false
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

def ops : Fin 1 → MixOp := fun _ => .test

def args : (i : Fin 1) → Symbol oneAtom (instrSrc (τ := Ty Unit) (ops i)) := fun _ => .var 0 () rfl

abbrev Leaf := ProdLeaf MixOp false oneAtom (.unit : Ty Unit)

/-- Split the atom and send the given component: slot `1` is the first. -/
def sendPart (j : Fin 3) (hj : ((oneAtom.snoc (.base ())).snoc (.base ())).get j = .base ()) :
    Leaf where
  term := .let₂ (.op .split (.bv 0)) (.op .send (.bv j))
  derivation := .let₂ (A := .base ()) (B := .base ()) (.op (f := MixOp.split) (varDerivation 0 rfl))
    (.op (f := MixOp.send) (varDerivation j hj))
  prodCalls := ⟨⟨fun _ => ⟨True.intro, True.intro⟩, trivial⟩, ⟨(fun h => by cases h), trivial⟩⟩

def sendFirst : Leaf := sendPart 1 rfl
def sendSecond : Leaf := sendPart 0 rfl

/-- Send the first component when the query holds. -/
def firstWhen : QTree 1 Leaf := .node 0 (.leaf sendFirst) (.leaf sendSecond)

/-- The leaves exchanged. -/
def secondWhen : QTree 1 Leaf := .node 0 (.leaf sendSecond) (.leaf sendFirst)

/-- A query whose branches agree. -/
def constant : QTree 1 Leaf := .node 0 (.leaf sendFirst) (.leaf sendFirst)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Example
