module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Defs

@[expose] public section

/-! # The resolver's full output for multi-function modules

`MultiFnResolve` (#9867) states the resolver's **payload** for `multiLowered fs`. This topic
states the resolver's whole `Output`: the payload, the metadata and the encoding. The form follows
`OneFuncWriter.oneFuncNames`/`oneFuncOut` (#9563).

* `multiNames fs`: the `name` maps the resolver derives from the text identifiers. They are
  function `i` as `f_i`, the locals of function `i` as `x_0 … x_(1 + nl)`, and the types `t_0`
  and `t_1`. Every other map is empty: no module name, no labels, no fields.
* `multiOutput fs R`: the payload `multiPayload fs R`, metadata with exactly these names and no
  target features or code metadata, and the default encoding (no import groups).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The `name` maps of `multiLowered fs`: functions `f_i`, each function's locals
`x_0 … x_(1 + nl)`, and types `t_0`, `t_1`. -/
def multiNames (fs : List (String × MFn)) : Target.Names :=
  { functions := (List.range fs.length).map fun i => (i, Convert.funcName i)
    locals := fs.zipIdx.map fun (p, i) =>
      (i, (List.range (2 + p.2.nl)).map fun k => (k, Convert.localName k))
    types := [(0, Convert.typeName 0), (1, Convert.typeName 1)] }

/-- The resolver's output for `multiLowered fs`, given each function's resolved body `R f`. -/
def multiOutput (fs : List (String × MFn)) (R : MFn → List Target.BInstr) : Target.Output :=
  { payload := multiPayload fs R, metadata := { names := multiNames fs } }

end Silmaril.Wasm.Wax.Full.Decompile.Param
