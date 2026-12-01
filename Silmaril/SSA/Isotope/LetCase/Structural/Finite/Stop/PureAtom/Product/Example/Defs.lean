module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs

/-! # A declared-pure product result next to a declared-pure unit result -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

/-- `split` returns `atom × (unit × atom)` and `note` returns unit; both are
declared pure. `send` is a request. -/
inductive ProdOp where
  | split
  | note
  | send
  deriving DecidableEq

instance : HasTy ProdOp (Ty Unit) where
  src
    | .split => .base ()
    | .note => .base ()
    | .send => .base ()
  trg
    | .split => .product (.base ()) (.product .unit (.base ()))
    | .note => .unit
    | .send => .unit

/-- `split` and `note` pass the purity test `false`. -/
instance : HasEff ProdOp Bool where
  eff
    | .split => false
    | .note => false
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

abbrev Value := Free ProdOp false oneAtom (.base ())

theorem splitProd : ProdTy (instrTrg (τ := Ty Unit) ProdOp.split) :=
  ⟨prodTy_base (), prodTy_unit, prodTy_base ()⟩

/-- The first atom of `split a`. -/
def leftLeaf : Value := .app ProdOp.split rfl splitProd () (.fst (.here ())) (.var 0 () rfl)

/-- The last atom of `split a`, past the unit component. -/
def rightLeaf : Value :=
  .app ProdOp.split rfl splitProd () (.snd (.snd (.here ()))) (.var 0 () rfl)

def sendDerivation (v : Value) : Derivation ProdOp Γ₀ oneAtom (.op .send v.term) .unit :=
  .op (f := ProdOp.send) v.derivation

/-- Note the atom, discard the unit result, then send a value. -/
def noteThenSend (v : Value) : Tm Empty ProdOp 1 :=
  .let₁ (.op .note (.bv 0)) (Tm.lift (.op .send v.term))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product.Example
