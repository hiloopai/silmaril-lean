module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Defs

/-! # The `KTree` family's resolved payload, written out

`ktreesPayload fs` is the payload that production resolution produces for the `KTree` family
(`resolve_ktreesLowered_bcode`): the multi-function payload of `kfs fs`, with each member's body
its explicit postorder `KTree.bcode`. It names no resolver function `R`. The source → bytes →
decode corollary (`SourceKTreesBytes.Thms`) states its `u32` section-size premises on it.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The family as multi-function entries. -/
def kfs (fs : List (String × KFn)) : List (String × MFn) := fs.map fun p => (p.1, kmfn p.2)

/-- The resolved payload: `multiPayload (kfs fs)`'s types, functions and exports, and each
member's code entry with no locals and body `KTree.bcode`. -/
def ktreesPayload (fs : List (String × KFn)) : Target.Module :=
  { multiPayload (kfs fs) (fun _ => []) with
    code := fs.map fun p => { locals := [], body := p.2.2.bcode } }

end Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes
