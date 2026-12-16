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

Two kinds of size premise are kept apart. The binary format's own limits are collected in
`Fits P bbs`: every count, index, name length, entry size and section size is below `2 ^ 32`;
the named frame adds the `name` section's size. The certified decoder's implementation limit
`Core.Decode.maxLocals` (50000 locals per function, as in `wasm-tools` and V8) is not a format
limit. It is a separate premise, `hmax`, of the read-back theorems only. No fuel is involved.

1. **Writer equation** (`moduleBytes_shell`): `Binary.moduleBytes P` is exactly
   `shellBytes P bbs`. Bodies must be hint-free and fixed by empty hint attachment.
2. **Core grammar** (`shell_encodes`): when `Bridge.toCoreModule P = .ok (m, L)`, the frame is in
   `Binary.Core.Encodes` at `m`, provided each body's bytes are in the Core expression grammar
   at its bridged instructions and no body mentions a data index. Indices are written with the
   signed writer (`sleb`), so they are generally not the minimal `u32` encoding (64 is written
   `[0xC0, 0x00]`). The grammar's `U32` is not just a length bound. It also requires the encoding
   to terminate within five bytes, with the final byte's unused high bits zero, and to denote the
   index. `Binary.sleb_U32` in `CoreGrammar.IndexThms` derives these facts from `S33.u32` for
   `n < 2 ^ 32`.
3. **Read-back** (`decode_shell`, `decode_moduleBytes_shell`): the certified Core decoder returns
   exactly `m` on those bytes, and therefore on whatever `Binary.moduleBytes P` returns.

4. **Names** (`outputBytes_named_shell`, `named_encodes`, `decode_outputBytes_named_shell`): with
   metadata `{ names := N }` and nothing else, `Binary.outputBytes` writes the same shell followed
   by the `name` section's bytes. When the section's content writer `nameBody N labels` emits
   `c`, those bytes are `nameSecBytes c` (`emits_nameSection`). The Core grammar takes them in
   its trailing `Customs` slot (`customs_nameSec`), and the decoder still returns exactly `m`,
   because custom sections carry no Core content.
5. **Direct name maps** (`emits_nameSubsection`, `emits_nameBody_direct`): for names with only
   direct maps (functions, types, tables, memories, globals, elements, data, tags) with strictly
   increasing indices and sizes within the format's limits (`NameMapOk`), the content writer
   emits `directNameBytes n`. The writer's sort then leaves each map unchanged and finds no
   duplicate index.
6. **Indirect name maps** (`emits_indirectSubsection`, `emits_nameBody`): local, label and field
   names (`IndirectMapOk`: strictly increasing outer indices, each inner map `NameMapOk`, sizes
   within the format's limits) are written by `indirectNameSubsection`. With every map accepted
   (`NamesOk`) and no module name, the content writer emits `nameContentBytes n labels`; label
   names are written only when `labels` is set. The module name is not covered.

The named output is the shell followed by `nameSecBytes c`. When `c` is empty the writer
emits no `name` section (`nameSecBytes [] = []`), so the named output is then the shell's bytes
again. Only an actually emitted, nonempty section adds bytes after the shell. No other relation
between the named output and `Binary.moduleBytes P` is claimed. Code metadata and
`target_features` sections are not covered.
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

/-- `Binary.nameSection` is `nameBody` in a sub-encoder, wrapped in the custom section `name`. -/
theorem nameSection_eq (n : Target.Names) (labels : Bool) :
    Binary.nameSection n labels = (do
      let o ← Binary.sub (nameBody n labels)
      unless o.bytes.isEmpty do Binary.customSection "name" (Binary.bytes o.bytes.toList)) := rfl

theorem emits_nameSection {n : Target.Names} {labels : Bool} {c : List UInt8}
    (h : Emits (nameBody n labels) c) (hl : c.length + 5 < 2 ^ 32) :
    Emits (Binary.nameSection n labels) (nameSecBytes c) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.emits_nameSection h hl

theorem outputBytes_named_shell {P : Target.Module} (hs : Shell P) {bbs : List (List UInt8)}
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) P.code bbs)
    (hh : ∀ c ∈ P.code, Binary.hasHints c.body = false ∧ Target.attachHints [] c.body = .ok c.body)
    (hf : Fits P bbs) {N : Target.Names} {labels : Bool} {nb : List UInt8}
    (hn : Emits (Binary.nameSection N labels) nb) :
    Binary.outputBytes { payload := P, metadata := { names := N }, encoding := { labelNames := labels } } =
      .ok ⟨(shellBytes P bbs ++ nb).toArray⟩ :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.outputBytes_named_shell hs he hh hf hn

theorem customs_nameSec {c : List UInt8} (hl : c.length + 5 < 2 ^ 32) : Customs (nameSecBytes c) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.customs_nameSec hl

theorem named_encodes {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P) (hf : Fits P bbs)
    {m : Silmaril.Wasm.Module} {L : Bridge.Layout} (hm : Bridge.toCoreModule P = .ok (m, L))
    (hb : List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
      Core.Expr Core.Forms.all bb e) P.code bbs)
    (hd : ∀ f ∈ m.funcs, Core.Expr.dataIdxs f.body = []) {c : List UInt8}
    (hl : c.length + 5 < 2 ^ 32) :
    Core.Encodes (shellBytes P bbs ++ nameSecBytes c) m :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.named_encodes hs hf hm hb hd hl

theorem decode_outputBytes_named_shell {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P)
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) P.code bbs)
    (hh : ∀ c ∈ P.code, Binary.hasHints c.body = false ∧ Target.attachHints [] c.body = .ok c.body)
    (hf : Fits P bbs) {m : Silmaril.Wasm.Module} {L : Bridge.Layout}
    (hm : Bridge.toCoreModule P = .ok (m, L))
    (hb : List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
      Core.Expr Core.Forms.all bb e) P.code bbs)
    (hd : ∀ f ∈ m.funcs, Core.Expr.dataIdxs f.body = [])
    (hmax : ∀ c ∈ P.code, c.locals.length ≤ Core.Decode.maxLocals)
    {N : Target.Names} {labels : Bool} {c : List UInt8} (hn : Emits (nameBody N labels) c)
    (hl : c.length + 5 < 2 ^ 32) {b : ByteArray}
    (hw : Binary.outputBytes { payload := P, metadata := { names := N }, encoding := { labelNames := labels } } = .ok b) :
    Core.Decode.decodeModule b = .ok m :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.decode_outputBytes_named_shell hs he hh hf hm hb
    hd hmax hn hl hw

theorem emits_nameSubsection {id : Nat} {l : List (Nat × String)} (h : NameMapOk l) :
    Emits (Binary.nameSubsection id l) (nameSubBytes id.toUInt8 l) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.emits_nameSubsection h

theorem emits_nameBody_direct {n : Target.Names} {labels : Bool} (hm : n.module = none)
    (hloc : n.locals = []) (hlab : n.labels = []) (hfld : n.fields = [])
    (hok : ∀ l ∈ [n.functions, n.types, n.tables, n.memories, n.globals, n.elem, n.data, n.tags],
      NameMapOk l) :
    Emits (nameBody n labels) (directNameBytes n) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.emits_nameBody_direct hm hloc hlab hfld hok

theorem emits_indirectSubsection {id : Nat} {l : List (Nat × List (Nat × String))}
    (h : IndirectMapOk l) :
    Emits (Binary.indirectNameSubsection id l) (indirectSubBytes id.toUInt8 l) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.emits_indirectSubsection h

theorem emits_nameBody {n : Target.Names} {labels : Bool} (hm : n.module = none) (h : NamesOk n) :
    Emits (nameBody n labels) (nameContentBytes n labels) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.emits_nameBody hm h

end Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
