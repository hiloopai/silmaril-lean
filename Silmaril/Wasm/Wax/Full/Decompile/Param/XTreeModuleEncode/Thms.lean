module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode
public import Silmaril.Wasm.Binary.Core.Modules
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreeModuleEncode

@[expose] public section

/-! # The production encoder succeeds on the whole module `xtreesModL fs`

The framing bounds (`xModTypeBound`, `xModFuncBound`, `xModExportBound`, `xModCodeBound`,
`localsBound`) and their per-entry constants are in `XTreeModuleEncode.Defs`.

**Envelope** (independent of `XTrees`; production `EncodeBase.lean`):
* `encSection n c body` is `[]` when `c = 0` (the existing `encSection_zero`,
  `ConstFixedSectionsThms`) and `[n] ++ encU body.length ++ body` when `c ≠ 0` and
  `body.length < 2 ^ 32` (`encSection_eq_of_ne`);
* `encVec f xs` is `encU xs.length ++ encList f xs` when `xs.length < 2 ^ 32`, within the count
  (5 bytes) and the sum of the element bounds (`encVec_ok_le`);
* `encName s` is `encU s.utf8ByteSize ++` its UTF-8 bytes when `s.utf8ByteSize < 2 ^ 32`, at most
  `s.utf8ByteSize + 5` bytes (`encName_eq_of_lt`).

**Sections of `xtreesModL fs`.** The type section (`xtreesModL_typeSection`) needs each parameter
count below `2 ^ 32` (`encFuncType`'s `encVec`); the function section (`xtreesModL_funcSection`)
needs nothing beyond the count; the export section (`xtreesModL_exportSection`) needs each name's
`utf8ByteSize` below `2 ^ 32` (`encName`); the code section (`xtreesModL_codeSection`) needs, per
function, production's `locals.length < 2 ^ 32` guard of `encCode`, the locals premise, the
encoder guard of `XTreeEncode` (`xModEncOk`) and the `encU32` payload guard.

**The module** (`xtreesModL_encodeModule_ok`). The size hypotheses are the three section bounds
below `2 ^ 32`; every other `u32` guard is derived from them:
* `htype : xModTypeBound fs < 2 ^ 32` gives the type-section frame, `fs.length < 2 ^ 32` (every
  vector count: types, functions, exports, code), every parameter count, and the
  function-section frame (`xModFuncBound fs ≤ xModTypeBound fs`);
* `hexport : xModExportBound fs < 2 ^ 32` gives the export-section frame and every name guard;
* `hcode : xModCodeBound fs < 2 ^ 32` gives the code-section frame, every `locals.length` guard
  and every code-entry payload guard.
The data-count branch is admitted because no `XTree` code mentions a data index
(`xtreesModL_encode_admitted`). There is no decompile or typing premise; the encoder guard
`xModEncOk fs` follows from `xtypesOkL fs = true` (`xModEncOk_of_xtypesOkL`).

**The locals premise `hloc`.** Encoding the declared locals of an arbitrary `List NumType`
(mixed runs, `groupLocals`) is not proved here: the theorem takes
`∀ p ∈ fs, ∃ lb, encLocals (p.2.locals.map .num) = .ok lb ∧ lb.length ≤ localsBound p.2.locals`
as an explicit premise. It is to be discharged by the separate mixed-locals lemma; for a uniform
run it already follows from `encLocals_replicate` (`DEncode.Thms`, used in the tests). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe

/-! ## Envelope -/

/-- A section with entries: its id, the `u32` size of the body, then the body. -/
theorem encSection_eq_of_ne {n : UInt8} {c : Nat} {body : List UInt8} (hc : c ≠ 0)
    (h : body.length < 2 ^ 32) :
    encSection n c body = .ok ([n] ++ encU body.length ++ body) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.encSection_ok hc h

/-- A section succeeds for every count once its body fits in `u32`. -/
theorem encSection_ok_of_lt {n : UInt8} {c : Nat} {body : List UInt8}
    (h : body.length < 2 ^ 32) : ∃ out, encSection n c body = .ok out :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.encSection_ok_any h

/-- The concatenated elements, within the sum of the element bounds. -/
theorem encList_ok_le {α : Type} (f : α → Except String (List UInt8)) (g : α → Nat)
    (xs : List α) (h : ∀ a ∈ xs, ∃ b, f a = .ok b ∧ b.length ≤ g a) :
    ∃ bs, encList f xs = .ok bs ∧ bs.length ≤ (xs.map g).sum :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.encList_le f g xs h

/-- **A vector**: the `u32` count, then the elements. -/
theorem encVec_ok_le {α : Type} (f : α → Except String (List UInt8)) (g : α → Nat)
    (xs : List α) (hlen : xs.length < 2 ^ 32)
    (h : ∀ a ∈ xs, ∃ b, f a = .ok b ∧ b.length ≤ g a) :
    ∃ bs, encList f xs = .ok bs ∧ encVec f xs = .ok (encU xs.length ++ bs) ∧
      bs.length ≤ (xs.map g).sum ∧ (encU xs.length ++ bs).length ≤ 5 + (xs.map g).sum :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.encVec_le f g xs hlen h

/-- **A name**: the `u32` byte count, then the UTF-8 bytes. -/
theorem encName_eq_of_lt (s : String) (h : s.utf8ByteSize < 2 ^ 32) :
    encName s = .ok (encU s.utf8ByteSize ++ s.toUTF8.data.toList) ∧
      (encU s.utf8ByteSize ++ s.toUTF8.data.toList).length ≤ s.utf8ByteSize + 5 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.encName_eq s h

/-- An index is at most five bytes. -/
theorem encIdx_length_le_five {k : IndexKind} (x : Idx k) : (encIdx x).length ≤ 5 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.encIdx_length_le x

/-! ## Entries -/

/-- A signature's type entry: `0x60`, the parameter vector, the one-result vector. -/
theorem encRecType_sigRec_eq (s : NumSig) (h : s.1.length < 2 ^ 32) :
    encRecType (sigRec s) =
      .ok ([0x60] ++ (encU s.1.length ++ s.1.map numTypeByte) ++
        (encU 1 ++ [numTypeByte s.2])) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.encRecType_sigRec s h

theorem encRecType_sigRec_le (s : NumSig) (h : s.1.length < 2 ^ 32) :
    ∃ b, encRecType (sigRec s) = .ok b ∧ b.length ≤ xTypeEntryBound s :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.encRecType_sigRec_le s h

/-- A function export: the name, `0x00`, the index. -/
theorem encExport_func_le (nm : String) (x : FuncIdx) (h : nm.utf8ByteSize < 2 ^ 32) :
    ∃ b, encExport ⟨nm, .func x⟩ = .ok b ∧ b.length ≤ xExportEntryBound nm :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.encExport_func_le nm x h

/-- A code entry: production's locals-count guard, the locals premise, the expression bound of
`XTreeEncode` under its encoder guard, and the `encU32` payload guard. -/
theorem encCode_xfn_le (f : XFnL) (ti : TypeIdx) (hlen : f.locals.length < 2 ^ 32)
    (hloc : ∃ lb, encLocals (f.locals.map ValType.num) = .ok lb ∧ lb.length ≤ localsBound f.locals)
    (hws : xsetsEncOk f.sets = true) (hb : f.body.encOk = true)
    (hsize : localsBound f.locals + xsetsBound f.sets + xBound f.body + 1 < 2 ^ 32) :
    ∃ b, encCode (Func.mk ti (f.locals.map ValType.num) f.toB.code) = .ok b ∧
      b.length ≤ xCodeEntryBound f :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.encCode_xfn_le f ti hlen hloc hws hb
    hsize

/-! ## The sections of `xtreesModL fs` -/

theorem xtreesModL_typeSection (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32)
    (hsig : ∀ p ∈ fs, p.2.sig.1.length < 2 ^ 32) :
    ∃ bs, encVec encRecType (xtreesModL fs).types = .ok bs ∧ bs.length ≤ xModTypeBound fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.typeSection fs hlen hsig

theorem xtreesModL_funcSection (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32) :
    ∃ bs, encVec (fun f : Func => pure (encIdx f.type)) (xtreesModL fs).funcs = .ok bs ∧
      bs.length ≤ xModFuncBound fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.funcSection fs hlen

theorem xtreesModL_exportSection (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32)
    (hnames : ∀ p ∈ fs, p.1.utf8ByteSize < 2 ^ 32) :
    ∃ bs, encVec encExport (xtreesModL fs).exports = .ok bs ∧ bs.length ≤ xModExportBound fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.exportSection fs hlen hnames

theorem xtreesModL_codeSection (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32)
    (hlocs : ∀ p ∈ fs, p.2.locals.length < 2 ^ 32)
    (hloc : ∀ p ∈ fs, ∃ lb, encLocals (p.2.locals.map .num) = .ok lb ∧
      lb.length ≤ localsBound p.2.locals)
    (henc : xModEncOk fs = true)
    (hsize : ∀ p ∈ fs,
      localsBound p.2.locals + xsetsBound p.2.sets + xBound p.2.body + 1 < 2 ^ 32) :
    ∃ bs, encVec encCode (xtreesModL fs).funcs = .ok bs ∧ bs.length ≤ xModCodeBound fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.codeSection fs hlen hlocs hloc henc
    hsize

/-- The data-count admission: no code of `xtreesModL fs` mentions a data index. -/
theorem xtreesModL_encode_admitted (fs : List (String × XFnL)) :
    ((true && !(xtreesModL fs).data.isEmpty) ||
      (Binary.Core.codesDataIdxs ((xtreesModL fs).funcs.map fun f => (f.locals, f.body))).isEmpty)
      = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.xtreesModL_encode_admitted fs

/-! ## Guards derived from the section bounds -/

theorem xModTypeBound_length_lt (fs : List (String × XFnL)) (h : xModTypeBound fs < 2 ^ 32) :
    fs.length < 2 ^ 32 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.length_lt_of_type fs h

theorem xModTypeBound_params_lt (fs : List (String × XFnL)) (h : xModTypeBound fs < 2 ^ 32) :
    ∀ p ∈ fs, p.2.sig.1.length < 2 ^ 32 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.sig_lt_of_type fs h

theorem xModFuncBound_le_type (fs : List (String × XFnL)) :
    xModFuncBound fs ≤ xModTypeBound fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.func_le_type fs

theorem xModExportBound_names_lt (fs : List (String × XFnL))
    (h : xModExportBound fs < 2 ^ 32) : ∀ p ∈ fs, p.1.utf8ByteSize < 2 ^ 32 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.names_lt_of_export fs h

theorem xModCodeBound_entry_lt (fs : List (String × XFnL)) (h : xModCodeBound fs < 2 ^ 32) :
    ∀ p ∈ fs, xCodeEntryBound p.2 < 2 ^ 32 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.entry_lt_of_code fs h

/-! ## The module -/

/-- **The production encoder succeeds on `xtreesModL fs`**, under the three section-size
guards, the encoder guard of every set and body, and the locals premise `hloc` (to be
discharged by the separate mixed-locals lemma). -/
theorem xtreesModL_encodeModule_ok (fs : List (String × XFnL))
    (htype : xModTypeBound fs < 2 ^ 32) (hexport : xModExportBound fs < 2 ^ 32)
    (henc : xModEncOk fs = true)
    (hloc : ∀ p ∈ fs, ∃ lb, encLocals (p.2.locals.map .num) = .ok lb ∧
      lb.length ≤ localsBound p.2.locals)
    (hcode : xModCodeBound fs < 2 ^ 32) :
    ∃ bs, encodeModule? (xtreesModL fs) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.encodeModule_ok fs htype hexport henc
    hloc hcode

/-- The encoder guard follows from the typing check. -/
theorem xModEncOk_of_xtypesOkL (fs : List (String × XFnL)) (h : xtypesOkL fs = true) :
    xModEncOk fs = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.xModEncOk_of_xtypesOkL fs h

/-- **The module of a well-typed function list encodes**, under the size guards and `hloc`. -/
theorem xtreesModL_encodeModule_ok_of_xtypesOkL (fs : List (String × XFnL))
    (htypes : xtypesOkL fs = true)
    (htype : xModTypeBound fs < 2 ^ 32) (hexport : xModExportBound fs < 2 ^ 32)
    (hloc : ∀ p ∈ fs, ∃ lb, encLocals (p.2.locals.map .num) = .ok lb ∧
      lb.length ≤ localsBound p.2.locals)
    (hcode : xModCodeBound fs < 2 ^ 32) :
    ∃ bs, encodeModule? (xtreesModL fs) = .ok bs :=
  xtreesModL_encodeModule_ok fs htype hexport (xModEncOk_of_xtypesOkL fs htypes) hloc hcode

end Silmaril.Wasm.Wax.Full.Decompile.Param
