module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
public import Silmaril.Wasm.Binary.Core.Readback.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame

/-! # The production writer's frame around several function bodies

Statements about **`Binary.moduleBytes`**, the production writer with no metadata, on a clean
Core shell payload `P` (`Shell P`). The payload can have any number of types, functions, exports
and code entries, and any numeric declared locals. The body bytes are a premise: `bbs` lists the
expression bytes the writer emits for each body (`Emits (Binary.expr c.body) bb`), and the Core
expression grammar on those bytes is a premise too (`hb`). The structured instruction lane proves
these per body, so this topic only contributes the module frame.

Size premises are the Wasm format's own limits, collected in `Fits P bbs`: every count, index,
name length, entry size and section size below `2 ^ 32`. The decoder's local limit
`Core.Decode.maxLocals` is a premise of the read-back. No fuel is involved.

1. **Writer equation** (`moduleBytes_shell`): `Binary.moduleBytes P` is exactly
   `shellBytes P bbs`. Bodies must be hint-free and fixed by empty hint attachment.
2. **Core grammar** (`shell_encodes`): when `Bridge.toCoreModule P = .ok (m, L)`, the frame is in
   `Binary.Core.Encodes` at `m`, provided each body's bytes are in the Core expression grammar
   at its bridged instructions and no body mentions a data index. Indices are written with the
   signed writer (`sleb`), so they are generally not the minimal `u32` encoding (64 is written
   `[0xC0, 0x00]`). The grammar's `U32` is not just a length bound. It also requires the encoding
   to terminate within five bytes, with the final byte's unused high bits zero, and to denote the
   index. The proof module's `sleb_U32` proves all of this for the signed writer on every
   `n < 2 ^ 32`.
3. **Read-back** (`decode_shell`, `decode_moduleBytes_shell`): the certified Core decoder returns
   exactly `m` on those bytes, and therefore on whatever `Binary.moduleBytes P` returns.

The optional `name` section (written from metadata by `Binary.outputBytes`) is not covered here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)
open Silmaril.Wasm.Binary

theorem moduleBytes_shell {P : Target.Module} (hs : Shell P) {bbs : List (List UInt8)}
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) P.code bbs)
    (hh : ∀ c ∈ P.code, Binary.hasHints c.body = false ∧ Target.attachHints [] c.body = .ok c.body)
    (hf : Fits P bbs) :
    Binary.moduleBytes P = .ok ⟨(shellBytes P bbs).toArray⟩ :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.moduleBytes_shell hs he hh hf

theorem shell_encodes {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P) (hf : Fits P bbs)
    {m : Silmaril.Wasm.Module} {L : Bridge.Layout} (hm : Bridge.toCoreModule P = .ok (m, L))
    (hb : List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
      Core.Expr Core.Forms.all bb e) P.code bbs)
    (hd : ∀ f ∈ m.funcs, Core.Expr.dataIdxs f.body = []) :
    Core.Encodes (shellBytes P bbs) m :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.shell_encodes hs hf hm hb hd

theorem decode_shell {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P) (hf : Fits P bbs)
    {m : Silmaril.Wasm.Module} {L : Bridge.Layout} (hm : Bridge.toCoreModule P = .ok (m, L))
    (hb : List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
      Core.Expr Core.Forms.all bb e) P.code bbs)
    (hd : ∀ f ∈ m.funcs, Core.Expr.dataIdxs f.body = [])
    (hmax : ∀ c ∈ P.code, c.locals.length ≤ Core.Decode.maxLocals) :
    Core.Decode.decodeModule ⟨(shellBytes P bbs).toArray⟩ = .ok m :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.decode_shell hs hf hm hb hd hmax

theorem decode_moduleBytes_shell {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P)
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) P.code bbs)
    (hh : ∀ c ∈ P.code, Binary.hasHints c.body = false ∧ Target.attachHints [] c.body = .ok c.body)
    (hf : Fits P bbs) {m : Silmaril.Wasm.Module} {L : Bridge.Layout}
    (hm : Bridge.toCoreModule P = .ok (m, L))
    (hb : List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
      Core.Expr Core.Forms.all bb e) P.code bbs)
    (hd : ∀ f ∈ m.funcs, Core.Expr.dataIdxs f.body = [])
    (hmax : ∀ c ∈ P.code, c.locals.length ≤ Core.Decode.maxLocals) {b : ByteArray}
    (hw : Binary.moduleBytes P = .ok b) :
    Core.Decode.decodeModule b = .ok m :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.decode_moduleBytes_shell hs he hh hf hm hb hd
    hmax hw

end Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
