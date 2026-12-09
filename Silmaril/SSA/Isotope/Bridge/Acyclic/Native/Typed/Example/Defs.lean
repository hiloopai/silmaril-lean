module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Shaped.Defs

/-! # Outward ΛSSA programs with a sum inside a pure product result

The programs of `ShapedExample` (`p : atom → atom × (unit + atom)` declared
pure, `k` a request), written as structured acyclic ΛSSA by the existing
reification `Code.ofLetCase` and read as outward endpoints. In `retest` the
request `k(a)` is bound by a join: its region is a one-block CFG.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.TypedExample

open LetCase.LocallyNameless (Derivation)
open LetCase.Structural.Finite.Stop.PureAtom.ShapedExample (SOp oneAtom fwd fwdA retest retestSame)

abbrev B : Ty Unit := .base ()

def dFwd : Derivation SOp (.nil : Ctx Empty (Ty Unit)) oneAtom fwd B :=
  .let₂ (.op .bv) (.case (A := Ty.unit) (B := B) (.bv (ι := 0)) (.op (f := SOp.k) (.bv (ι := 2)))
    (.op (f := SOp.k) (.bv (ι := 0))))

def dFwdA : Derivation SOp (.nil : Ctx Empty (Ty Unit)) oneAtom fwdA B :=
  .let₂ (.op .bv) (.case (A := Ty.unit) (B := B) (.bv (ι := 0)) (.op (f := SOp.k) (.bv (ι := 2)))
    (.op (f := SOp.k) (.bv (ι := 2))))

def dRetest : Derivation SOp (.nil : Ctx Empty (Ty Unit)) oneAtom retest B :=
  .let₂ (.op .bv) (.let₁ (.op (f := SOp.k) (.bv (ι := 1)))
    (.let₂ (.op (f := SOp.p) (.bv (ι := 3)))
      (.case (A := Ty.unit) (B := B) (.bv (ι := 0)) (.op (f := SOp.k) (.bv (ι := 2)))
        (.op (f := SOp.k) (.bv (ι := 0))))))

def dRetestSame : Derivation SOp (.nil : Ctx Empty (Ty Unit)) oneAtom retestSame B :=
  .let₂ (.op .bv) (.let₁ (.op (f := SOp.k) (.bv (ι := 1)))
    (.case (A := Ty.unit) (B := B) (.bv (ι := 1)) (.op (f := SOp.k) (.bv (ι := 3)))
      (.op (f := SOp.k) (.bv (ι := 0)))))

/-- The written ΛSSA endpoints. -/
def fwdE : Endpoint SOp oneAtom B := (Code.ofLetCase dFwd).endpoint
def fwdAE : Endpoint SOp oneAtom B := (Code.ofLetCase dFwdA).endpoint
def retestE : Endpoint SOp oneAtom B := (Code.ofLetCase dRetest).endpoint
def retestSameE : Endpoint SOp oneAtom B := (Code.ofLetCase dRetestSame).endpoint

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.TypedExample
