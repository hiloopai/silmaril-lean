module

public import Silmaril.Wasm.Wax.Full.Fragment.Lower.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

/-! # Lowering commutation, per source: checker against the real full pipeline

`fullLowerCore` is the full lowering to Core, as `Fragment.Lower` specifies:
`Lower.lowerModule` (#7730), then `Resolve.module_` (#7744/#7834), then `Bridge.toCoreModule`
(#7760). It keeps the Core module and drops the `Layout`.

`checkSourceLower s` runs both pipelines on one source. Its soundness (`Thms`) gives an
end-to-end certificate: the fragment parses and lowers `s` to a valid Core module `w`, the full
parser accepts `s` with a result retracting to the fragment's, and the full lowering of that
parse is the same `w`.

Core modules are compared through the certified encoder (`sameCore`): equal encodings mean
equal modules (`Binary.Core.functional`). The checker is evidence per source. It proves no
universal lowering law.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm

/-- The full lowering to Core: `lowerModule`, then the T3 resolver, then the bridge. -/
def fullLowerCore (y : Full.Module Loc) : Except String Wasm.Module := do
  let t ← Lower.lowerModule y
  let o ← Resolve.module_ {} t
  match Bridge.toCoreModule o.payload with
  | .ok (w, _) => pure w
  | .error _ => throw "the resolved module has no Core form"

/-- Decide equality of Core modules through the certified encoder. -/
def sameCore (a b : Wasm.Module) : Bool :=
  match Binaryen.Exe.encodeModule? a, Binaryen.Exe.encodeModule? b with
  | .ok x, .ok y => x == y
  | _, _ => false

/-- End-to-end per-source check: parsing commutes, and both lowerings give one Core module. -/
def checkSourceLower (s : String) : Bool :=
  match Wax.parseString s with
  | .error _ => true
  | .ok m =>
    match Wax.lowerValid m with
    | .error _ => true
    | .ok w =>
      match Full.parseString s with
      | .error _ => false
      | .ok y =>
        decide (retractModule y = some (normModule m)) &&
          match fullLowerCore y with
          | .ok w' => sameCore w w'
          | .error _ => false

end Silmaril.Wasm.Wax.Full.Fragment
