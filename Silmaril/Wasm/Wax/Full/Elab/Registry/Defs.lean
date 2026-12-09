module

public import Silmaril.Wasm.Wax.Full.Elab.Body.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Control.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Methods.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Calls.Defs
public import Silmaril.Wasm.Wax.Full.Elab.GC.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Handlers.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Memory.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Simd.Defs

@[expose] public section

/-! # The registered lanes

The integrator owns this file. It lists the lanes the elaborator uses, in the order they
are tried, and the reference operations. A lane implemented in
`Elab/<Lane>/Defs.lean` is wired in here with one line, without editing the dispatcher.

Order, as agreed on #7730:
1. control;
2. numeric methods;
3. memory, then SIMD values;
4. gc (array methods before struct-field calls; also the reference operations);
5. handlers;
6. calls, last.

The calls lane treats any remaining `recv.m(…)` as a struct-field call, so it must come
after every lane that owns a method. Until a lane is wired, its instructions are
reported with their owner (`laneOf`).
-/

namespace Silmaril.Wasm.Wax.Full.Elab

/-- The configuration for one module.
* `funcRefs` gives each function's reference type (name, declared or synthesized
  `<func:f>` type name, exactness), so the calls lane can type a function used as a value.
* `customDescriptors` is `-X custom-descriptors`.
* The gc lane supplies the reference operations (`RefOps`: join, subtyping, `ref.eq`) and
  its check mode. -/
def configWith (funcRefs : List (String × String × Bool)) (customDescriptors : Bool := false) : Config where
  lanes := [Control.lane, Methods.lane, Memory.lane, Simd.lane, GC.lane customDescriptors,
    Handlers.laneWith (customDescriptors := customDescriptors), Calls.laneWith funcRefs]
  refs := GC.refOps customDescriptors
  checked := [Control.checked, GC.checkedMode customDescriptors, Handlers.checked]

def config : Config := configWith []

def lanes : List ElabLane := config.lanes

def configFor (funcRefs : List (String × String × Bool)) : Config := configWith funcRefs

/-- Elaborate a function body with the registered lanes. -/
def elabFunc (params : List (Option Ident × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (loc : Loc) (label : Option Label := none) : ElabM (List TypedInstr) :=
  elabFuncWith config params results body loc label

end Silmaril.Wasm.Wax.Full.Elab
