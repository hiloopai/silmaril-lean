module

public import Silmaril.Wasm.Binaryen.Exe.EncodeExportsDefs
import Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeExports

@[expose] public section

/-! # The production encoder on names, exports and the export section

Exact success criteria, as `iff`s with the exact output, for the production encoder
(`EncodeBase.lean`, `Encode.lean`):
* `encU32 n` succeeds iff `n < 2^32`, writing `encU n` (`encU32_eq_ok`);
* `encName s` succeeds iff `s.utf8ByteSize < 2^32`, writing `nameBytes s` (`encName_eq_ok`);
* `encExport e` succeeds iff its name fits, writing `exportBytes e` (`encExport_eq_ok`). The
  target index never fails: every `Idx` is below `2^32` by its type (`externIdxNat_lt`), and
  `encIdx` is total;
* `encVec encExport es` succeeds iff `es.length < 2^32` and every name fits, writing
  `exportVecBytes es` (`encVec_encExport_eq_ok`);
* `encSection n c body` succeeds iff `c = 0` (writing nothing) or `body.length < 2^32`
  (`encSection_eq_ok`);
* the export section, as `encodeModuleWith?` writes it (`encVec encExport es`, then
  `encSection 7 es.length`), succeeds iff every name fits and the vector's byte length
  `(exportVecBytes es).length` is below `2^32`, writing `exportSectionBytes es`
  (`exportSection_eq_ok`). The count condition `es.length < 2^32` follows, since every export
  takes at least one byte.

Lengths: `exportBytes_length` and `exportVecBytes_length` give the byte counts in terms of the
names' UTF-8 sizes and the LEB128 lengths, and `encU_length_pos`/`encU_length_le_five` bound the
LEB128 of a `u32` between 1 and 5 bytes.

For the whole module only necessity is stated: if `encodeModuleWith? dc m` succeeds, every
export name fits, the export vector's length fits, and `exportSectionBytes m.exports` occurs in
the output (`exports_of_encodeModuleWith`). Success of the whole module depends on every other
section too. -/

namespace Silmaril.Wasm.Binaryen.Exe

open Silmaril.Wasm

/-! ## LEB128 -/

/-- A `u32` takes at most five LEB128 bytes. -/
theorem encU_length_le_five {n : Nat} (h : n < 2 ^ 32) : (encU n).length ≤ 5 :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.encU_length_le_five h

theorem encU_length_pos (n : Nat) : 1 ≤ (encU n).length :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.encU_length_pos n

theorem encU32_eq_ok (n : Nat) (b : List UInt8) :
    encU32 n = .ok b ↔ n < 2 ^ 32 ∧ b = encU n :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.encU32_eq_ok n b

/-! ## Names and exports -/

theorem encName_eq_ok (s : String) (b : List UInt8) :
    encName s = .ok b ↔ s.utf8ByteSize < 2 ^ 32 ∧ b = nameBytes s :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.encName_eq_ok s b

theorem externIdxNat_lt (x : ExternIdx) : externIdxNat x < 2 ^ 32 :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.externIdxNat_lt x

theorem encExport_eq_ok (e : Export) (b : List UInt8) :
    encExport e = .ok b ↔ e.name.utf8ByteSize < 2 ^ 32 ∧ b = exportBytes e :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.encExport_eq_ok e b

theorem encList_encExport_eq_ok (es : List Export) (b : List UInt8) :
    encList encExport es = .ok b ↔
      (∀ e ∈ es, e.name.utf8ByteSize < 2 ^ 32) ∧ b = es.flatMap exportBytes :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.encList_encExport_eq_ok es b

theorem encVec_encExport_eq_ok (es : List Export) (b : List UInt8) :
    encVec encExport es = .ok b ↔ es.length < 2 ^ 32 ∧
      (∀ e ∈ es, e.name.utf8ByteSize < 2 ^ 32) ∧ b = exportVecBytes es :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.encVec_encExport_eq_ok es b

/-! ## Sections -/

theorem encSection_eq_ok (n : UInt8) (c : Nat) (body out : List UInt8) :
    encSection n c body = .ok out ↔
      (c = 0 ∧ out = []) ∨
        (c ≠ 0 ∧ body.length < 2 ^ 32 ∧ out = [n] ++ encU body.length ++ body) :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.encSection_eq_ok n c body out

/-- **The export section**, as `encodeModuleWith?` writes it. -/
theorem exportSection_eq_ok (es : List Export) (out : List UInt8) :
    (encVec encExport es >>= encSection 7 es.length) = .ok out ↔
      (∀ e ∈ es, e.name.utf8ByteSize < 2 ^ 32) ∧ (exportVecBytes es).length < 2 ^ 32 ∧
        out = exportSectionBytes es :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.exportSection_eq_ok es out

/-! ## Lengths -/

theorem nameBytes_length (s : String) :
    (nameBytes s).length = (encU s.utf8ByteSize).length + s.utf8ByteSize :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.nameBytes_length s

theorem exportBytes_length (e : Export) :
    (exportBytes e).length = (encU e.name.utf8ByteSize).length + e.name.utf8ByteSize + 1 +
      (encU (externIdxNat e.index)).length :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.exportBytes_length e

theorem exportVecBytes_length (es : List Export) :
    (exportVecBytes es).length =
      (encU es.length).length + (es.map fun e => (exportBytes e).length).sum :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.exportVecBytes_length es

/-! ## The module encoder (necessity) -/

theorem exports_of_encodeModuleWith {dc : Bool} {m : Module} {bs : List UInt8}
    (h : encodeModuleWith? dc m = .ok bs) :
    (∀ e ∈ m.exports, e.name.utf8ByteSize < 2 ^ 32) ∧
      (exportVecBytes m.exports).length < 2 ^ 32 ∧
      exportSectionBytes m.exports <:+: bs :=
  Proofs.Wasm.Binaryen.Exe.EncodeExports.exports_of_encodeModuleWith h

end Silmaril.Wasm.Binaryen.Exe
