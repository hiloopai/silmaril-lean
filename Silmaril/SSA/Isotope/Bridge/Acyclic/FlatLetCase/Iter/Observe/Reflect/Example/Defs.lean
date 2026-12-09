module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Example.Defs

/-! # Examples for the converse of cyclic observational soundness

- `VOp`: one declared-pure primitive `f : atom → empty`. Its result type is
  uninhabited, so no choice is total and `PureInhabited` fails.
- `loopD`, `nest12D`, `nest21D`: exact typings of `LoopExample.loop k1 k2`
  (a loop that iterates twice and exits with `k1(k2(x))`) and of the
  straight-line LetCase terms `k1(k2(x))` and `k2(k1(x))`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ReflectExample

/-- A single pure primitive with an empty result. -/
inductive VOp : Type
  | f

instance : HasTy VOp (Ty Unit) := ⟨fun _ => .base (), fun _ => .empty⟩

/-- `f` is declared pure at `false`. -/
instance : HasEff VOp Bool := ⟨fun _ => false⟩

open LetCase.Structural.Finite.Stop.PureAtom.EffectExample (EOp oneAtom nest12 nest21)
open LetCase.Structural.Finite.Stop.PureAtom.LoopExample (S body loop)

/-- The exact typing of `loop k1 k2`. -/
def loopD : LetIter.LocallyNameless.Derivation EOp (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom (loop .k1 .k2)
    (.base ()) :=
  .iter (A := S) (.inl .unit)
    (.case (A := .unit) (B := .unit) .bv (.inr (.inr .unit))
      (.inl (.op (f := EOp.k1) (.op (f := EOp.k2) (.bv (ι := 2))))))

/-- The exact typing of `k1(k2(x))`. -/
def nest12D : LetCase.LocallyNameless.Derivation EOp (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom nest12 (.base ()) :=
  .op (f := EOp.k1) (.op (f := EOp.k2) (.bv (ι := 0)))

/-- The exact typing of `k2(k1(x))`. -/
def nest21D : LetCase.LocallyNameless.Derivation EOp (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom nest21 (.base ()) :=
  .op (f := EOp.k2) (.op (f := EOp.k1) (.bv (ι := 0)))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ReflectExample
