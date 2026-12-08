module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallAst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

/-! # Direct-call families and their WAX source bytes -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallImage

open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame

/-- Every call targets a function of the caller's width. Export names are distinct.
`LCFn.bounded` already bounds parameters plus declared locals by `2 + nl < 2 ^ 32`.
The decoder's separate local limit and the writer's section sizes are explicit here. -/
structure Admissible (fs : List (String × LCFn)) : Prop where
  typed : LCTyped fs
  names : (fs.map Prod.fst).Nodup
  count : fs.length < 2 ^ 32
  locals : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals
  funcSize : (funcContent (lcPayload fs)).length < 2 ^ 32
  exportSize : (exportContent (lcPayload fs)).length < 2 ^ 32
  codeSize : ∀ bbs, List.Forall₂ (fun c bb => Binary.Decode.Emits (Binary.expr c.body) bb)
    (lcPayload fs).code bbs → (codeContent (lcPayload fs) bbs).length < 2 ^ 32
  nameSize : (nameContentBytes (multiNames (lcFns fs)) true).length + 5 < 2 ^ 32

/-- Source membership uses the production parser and compares ASTs after location erasure. -/
def Source (src : ByteArray) (fs : List (String × LCFn)) : Prop :=
  Admissible fs ∧ ∃ p, parseBytes src = .ok p ∧ SameUpToLoc p (lcAst fs)

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallImage
