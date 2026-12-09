module

public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

/-! # The bytes production writes for names, exports and the export section

Closed forms of what `encName`, `encExport`, `encVec encExport` and the export section of
`encodeModuleWith?` write when they succeed (`EncodeExportsThms` proves they do exactly when the
`u32` guards pass):
* `nameBytes s`: the `u32` UTF-8 length of `s` then its UTF-8 bytes;
* `exportKindByte x`: the export descriptor byte (`func` `0x00`, `table` `0x01`, `memory` `0x02`,
  `global` `0x03`, `tag` `0x04`);
* `externIdxNat x`: the index of the target, as a natural number (always below `2^32`);
* `exportBytes e`: the name, the descriptor byte, then the index (unsigned LEB128);
* `exportVecBytes es`: the vector: the count, then each export;
* `exportSectionBytes es`: section id `7`, the body size, then the vector; empty if there are no
  exports (production omits empty sections). -/

namespace Silmaril.Wasm.Binaryen.Exe

open Silmaril.Wasm

/-- A name as production writes it. -/
def nameBytes (s : String) : List UInt8 := encU s.utf8ByteSize ++ s.toUTF8.data.toList

/-- The export descriptor byte. -/
def exportKindByte : ExternIdx → UInt8
  | .func _ => 0x00
  | .table _ => 0x01
  | .memory _ => 0x02
  | .global _ => 0x03
  | .tag _ => 0x04

/-- The target index. -/
def externIdxNat : ExternIdx → Nat
  | .func x => x.toNat
  | .table x => x.toNat
  | .memory x => x.toNat
  | .global x => x.toNat
  | .tag x => x.toNat

/-- One export as production writes it. -/
def exportBytes (e : Export) : List UInt8 :=
  nameBytes e.name ++ ([exportKindByte e.index] ++ encU (externIdxNat e.index))

/-- An export vector as production writes it. -/
def exportVecBytes (es : List Export) : List UInt8 := encU es.length ++ es.flatMap exportBytes

/-- The export section as production writes it (omitted when there are no exports). -/
def exportSectionBytes (es : List Export) : List UInt8 :=
  if es.length = 0 then [] else [7] ++ encU (exportVecBytes es).length ++ exportVecBytes es

end Silmaril.Wasm.Binaryen.Exe
