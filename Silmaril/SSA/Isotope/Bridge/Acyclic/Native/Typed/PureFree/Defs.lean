module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs

/-! # A pure-free outward ΛSSA pair at an `empty` input

`k : unit → unit` is a request over the structural types; there is no
declared-pure primitive. Over an input slot of type `empty`:
- `once`: `k(())`, a single branch region;
- `twice`: `let y = k(()) in k(y)`, whose request is bound by a join, so its
  region is a one-block CFG.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.PureFreeExample

open LetCase.LocallyNameless (Derivation)
open scoped LetCase.Structural.Finite

inductive VOp where
  | k
  deriving DecidableEq

instance : LetCase.Structural.Finite.Signature VOp := ⟨fun _ => .unit, fun _ => .unit⟩

instance : HasEff VOp Bool := ⟨fun _ => true⟩

abbrev emptyIn : LetCase.Structural.Finite.Context 1 := BoundCtx.nil.snoc .empty

def onceTm : LetCase.LocallyNameless.Tm Empty VOp 1 := .op .k .unit
def twiceTm : LetCase.LocallyNameless.Tm Empty VOp 1 := .let₁ (.op .k .unit) (.op .k (.bv 0))

def dOnce : Derivation VOp (.nil : Ctx Empty (Ty Empty)) emptyIn onceTm .unit := .op .unit
def dTwice : Derivation VOp (.nil : Ctx Empty (Ty Empty)) emptyIn twiceTm .unit :=
  .let₁ (.op .unit) (.op (.bv (ι := 0)))

/-- The written ΛSSA endpoints. -/
def onceE : Endpoint VOp emptyIn .unit := (Code.ofLetCase dOnce).endpoint
def twiceE : Endpoint VOp emptyIn .unit := (Code.ofLetCase dTwice).endpoint

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.PureFreeExample
