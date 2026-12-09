module

public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Control.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Methods.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Calls.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Handlers.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Memory.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Simd.Defs

@[expose] public section

/-! # The registered lowering lanes

The lanes the lowering uses, in the order they are tried. The integrator owns this
file. A lane in `Compile/Lower/<Lane>/Defs.lean` is wired in here with one line. The
order matches `Elab.Registry`, with the calls lane last. A lane written against a
`lower? typing recur i` signature is wired through a one-line adapter:
`⟨"x", fun h i => do X.lower? (← read) h.lowerInstr i⟩`.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

/-- The lowering lanes for one module; the gc lane reads the element-segment names and
the `describes` clauses (`Lower.GC.LEnv`). -/
def lanesWith (L : GC.LEnv) : List LowerLane :=
  [Control.lane, Methods.lane, Memory.lane, Simd.lane, GC.lane L, Handlers.lane, Calls.lane]

def lanes : List LowerLane := lanesWith {}

/-- Lower a function with the registered lanes. -/
def lowerFunc (t : Typing) (name : Ident) (typ : Option Ident) (sign : Option FuncType)
    (body : List TypedInstr) (attrs : List Attribute) (label : Option Label := none) :
    Except String Target.Text.ModuleField :=
  lowerFuncWith lanes t name typ sign body attrs label

end Silmaril.Wasm.Wax.Full.Lower
