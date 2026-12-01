module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Defs

/-! # A Boolean query choosing between a request and a reply-dependent request -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

/-- `test` is a declared-pure Boolean query; `ask` replies with an atom and
`send` consumes one. -/
inductive LeafOp where
  | test
  | ask
  | send
  deriving DecidableEq

instance : HasTy LeafOp (Ty Unit) where
  src
    | .test => .base ()
    | .ask => .unit
    | .send => .base ()
  trg
    | .test => boolTy
    | .ask => .base ()
    | .send => .unit

instance : HasEff LeafOp Bool where
  eff
    | .test => false
    | .ask => true
    | .send => true

abbrev twoAtoms : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc (.base ())).snoc (.base ())

def ops : Fin 2 → LeafOp := fun _ => .test

def args : (i : Fin 2) → Symbol twoAtoms (instrSrc (τ := Ty Unit) (ops i)) :=
  fun i => .var i () (by fin_cases i <;> rfl)

abbrev Leaf := NativeLeaf LeafOp false twoAtoms (.unit : Ty Unit)

/-- Send atom slot `0`. -/
def sendLeaf : Leaf where
  term := .op .send (.bv 0)
  derivation := .op (f := LeafOp.send) (varDerivation 0 rfl)
  noPure := ⟨(fun h => by cases h), trivial⟩

/-- Ask for an atom, then send the reply. -/
def askLeaf : Leaf where
  term := .let₁ (.op .ask .unit) (.op .send (.bv 0))
  derivation :=
    .let₁ (.op (f := LeafOp.ask) .unit) (.op (f := LeafOp.send) (varDerivation 0 rfl))
  noPure := ⟨⟨(fun h => by cases h), trivial⟩, ⟨(fun h => by cases h), trivial⟩⟩

/-- Reply-dependent request when key `0` holds, otherwise a plain request. -/
def askWhenFirst : QTree 2 Leaf := .node 0 (.leaf askLeaf) (.leaf sendLeaf)

/-- The opposite assignment of leaves. -/
def sendWhenFirst : QTree 2 Leaf := .node 0 (.leaf sendLeaf) (.leaf askLeaf)

/-- Branch on both keys, then on key `0`; independent of key `1`. -/
def bothKeys : QTree 2 Leaf :=
  .node 1 (.node 0 (.leaf askLeaf) (.leaf sendLeaf)) (.node 0 (.leaf askLeaf) (.leaf sendLeaf))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Example
