module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Example.Defs

/-! # An adaptive Boolean query program

Over three atoms `a`, `x`, `y`, the program asks `b = test a`, then
`c = test (if b then x else y)`: the second query's argument is computed from
the first answer. If `c` holds it sends `x`; otherwise it asks `test x`
(again, on the `b` path) and sends `y` or `a`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open Native.Example (LeafOp)

/-- Slots: `y` is `0`, `x` is `1`, `a` is `2`. -/
abbrev threeAtoms : BoundCtx (Ty Unit) 3 :=
  ((BoundCtx.nil.snoc (.base ())).snoc (.base ())).snoc (.base ())

/-- The adaptive surface program. -/
def adaptive : Tm Empty LeafOp 3 :=
  .let₁ (.op .test (.bv 2))
    (.let₁ (.op .test (.case (.bv 0) (.bv 3) (.bv 2)))
      (.case (.bv 0) (.op .send (.bv 4))
        (.case (.op .test (.bv 4)) (.op .send (.bv 4)) (.op .send (.bv 6)))))

def adaptiveDerivation : Derivation LeafOp Γ₀ threeAtoms adaptive (.unit : Ty Unit) :=
  .let₁ (.op (f := LeafOp.test) (varDerivation 2 rfl))
    (.let₁ (.op (f := LeafOp.test) (.case (varDerivation 0 rfl) (varDerivation 3 rfl)
        (varDerivation 2 rfl)))
      (.case (varDerivation 0 rfl) (.op (f := LeafOp.send) (varDerivation 4 rfl))
        (.case (.op (f := LeafOp.test) (varDerivation 4 rfl))
          (.op (f := LeafOp.send) (varDerivation 4 rfl))
          (.op (f := LeafOp.send) (varDerivation 6 rfl)))))

/-- The fixed keys: `test a`, `test x`, `test y`. -/
def ops : Fin 3 → LeafOp := fun _ => .test

def args : (i : Fin 3) → Symbol threeAtoms (instrSrc (τ := Ty Unit) (ops i)) :=
  fun i => .var (Fin.rev i) () (by fin_cases i <;> rfl)

abbrev Leaf := NativeLeaf LeafOp false threeAtoms (.unit : Ty Unit)

def sendAt (j : Fin 3) : Leaf where
  term := .op .send (.bv j)
  derivation := .op (f := LeafOp.send) (varDerivation j (by fin_cases j <;> rfl))
  noPure := ⟨(fun h => by cases h), trivial⟩

/-- Send `x`, `y` or `a`. -/
def sendX : Leaf := sendAt 1
def sendY : Leaf := sendAt 0
def sendA : Leaf := sendAt 2

/-- Cofactoring the program: key `1` repeated on the left path. -/
def cofactored : QTree 3 Leaf :=
  .node 0 (.node 1 (.leaf sendX) (.node 1 (.leaf sendY) (.leaf sendA)))
    (.node 2 (.leaf sendX) (.node 1 (.leaf sendY) (.leaf sendA)))

/-- The same tree with the repeated key specialized away. -/
def merged : QTree 3 Leaf :=
  .node 0 (.node 1 (.leaf sendX) (.leaf sendA))
    (.node 2 (.leaf sendX) (.node 1 (.leaf sendY) (.leaf sendA)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Example
