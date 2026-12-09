module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Defs

@[expose] public section

/-! # Framing bounds for the production encoder on the whole module `xtreesModL fs`

`xtreesModL fs` (`XTrees.Defs`) is `bfnMod` (`Bodies.Defs`) of the functions: one type
`sigRec p.2.sig` per function, function `i` of type `i` with its declared numeric locals and the
code `p.2.toB.code`, and every function exported under its name. Production
`encodeModule?` (`Silmaril/Wasm/Binaryen/Exe/Encode.lean`) writes the type (1), function (3),
export (7) and code (10) sections; every other section is empty and omitted.

Each section body is framed by `encSection`, whose `encU32` needs the body length below
`2 ^ 32`. The bounds below are upper bounds on those bodies; every constant is read off the
encoder:
* **vector count**: `encU32 xs.length`, at most 5 bytes (a `u32` LEB128);
* **type entry** (`xTypeEntryBound`): `sigRec s` is one final sub type without supertypes, so
  `encRecType` writes the bare `encFuncType`: `0x60`, the parameter vector (count of at most 5
  bytes, one byte per numeric type) and the one-result vector (`[1, byte]`):
  `|params| + 8`;
* **function entry**: `encIdx` of a type index, at most **5**;
* **export entry** (`xExportEntryBound`): `encName` (count of at most 5 bytes, then the UTF-8
  bytes), the kind byte `0x00` and `encIdx` (at most 5): `utf8ByteSize + 11`;
* **code entry** (`xCodeEntryBound`): `encCode` writes `encU32` of the payload size (at most
  5 bytes), the locals (`localsBound`), and the expression: the instructions (at most
  `xsetsBound f.sets + xBound f.body`, from `XTreeEncode`) and `end` (1):
  `localsBound + xsetsBound + xBound + 6`.

**`localsBound`.** `5 + 7 * ls.length` bounds the encoded locals of any numeric list: a vector
count (at most 5 bytes) and at most one group per local (a count of at most 5 bytes and one type
byte). This file does not prove that bound for mixed lists; the module theorem takes it as the
explicit premise `hloc`, to be discharged by the separate mixed-locals lemma. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Upper bound on the encoded locals vector of `ls`: the count and one group per local. -/
def localsBound (ls : List Silmaril.Wasm.NumType) : Nat := 5 + 7 * ls.length

/-- Upper bound on the type-section entry of signature `s`: `0x60`, the parameter vector and
the one-result vector. -/
def xTypeEntryBound (s : NumSig) : Nat := s.1.length + 8

/-- Upper bound on the export entry named `name`: the name vector, `0x00` and the index. -/
def xExportEntryBound (name : String) : Nat := name.utf8ByteSize + 11

/-- Upper bound on the code entry of `f`: the size prefix, the locals, the instructions and
`end`. -/
def xCodeEntryBound (f : XFnL) : Nat :=
  localsBound f.locals + xsetsBound f.sets + xBound f.body + 6

/-- Upper bound on the type-section body: the count and the entries. -/
def xModTypeBound (fs : List (String × XFnL)) : Nat :=
  5 + (fs.map fun p => xTypeEntryBound p.2.sig).sum

/-- Upper bound on the function-section body: the count and one index per function. -/
def xModFuncBound (fs : List (String × XFnL)) : Nat := 5 + 5 * fs.length

/-- Upper bound on the export-section body: the count and the entries. -/
def xModExportBound (fs : List (String × XFnL)) : Nat :=
  5 + (fs.map fun p => xExportEntryBound p.1).sum

/-- Upper bound on the code-section body: the count and the entries. -/
def xModCodeBound (fs : List (String × XFnL)) : Nat :=
  5 + (fs.map fun p => xCodeEntryBound p.2).sum

/-- The encoder guard on every function's writes and body (`XTreeEncode.Defs`). -/
def xModEncOk (fs : List (String × XFnL)) : Bool :=
  fs.all fun p => xsetsEncOk p.2.sets && p.2.body.encOk

end Silmaril.Wasm.Wax.Full.Decompile.Param
