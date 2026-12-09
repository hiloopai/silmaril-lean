module

public import Silmaril.Elf.SymbolCode.Window.Defs
public import Silmaril.Elf.Staged.Pinned.HelloGcc.Bytes
import Silmaril.Prelude.Bytes.Thms

/-! # Edge producer: opaque root and window edges for `examples/dyn/pinned/hello-gcc`

15960 bytes, SHA-256 `6964f3f23e27cfd2b6c26bd469cb210ff000dd359fc9988138cadc96683065c7`; the bytes
are those of the landed `Silmaril.Elf.Staged.Pinned.HelloGcc` (`raw`, `K`).

`myElfRaw` and `myElfFile` are **public but not exposed**: a `module` that imports this one sees
them as axioms, so its kernel cannot unfold them. Their relation to the landed root is exported as
theorems. The edges `main_0`, `main_1` are the only bounded `decide` over the root, and they run
here. They are two **adjacent certificate edges** inside one 4 KiB leaf of the root (`main` lies in
0x1000–0x1fff); the split at 0x1068 is a certificate boundary, not a leaf crossing.
-/

namespace Silmaril.Elf.SymbolCode.Examples.HelloGcc

open Silmaril Silmaril.Elf.Staged.Pinned
open Silmaril.Elf.SymbolCode (Win)

/-- The file (opaque to importers). -/
public noncomputable def myElfRaw : ByteArray := HelloGcc.raw

/-- Its kernel bytes (opaque to importers). -/
public noncomputable def myElfFile : KBytes := HelloGcc.K

public theorem myElfRaw_eq : myElfRaw = HelloGcc.raw := by rfl
public theorem myElfFile_eq : myElfFile = HelloGcc.K := by rfl
public theorem myElfFile_toByteArray : myElfFile.toByteArray = myElfRaw := HelloGcc.K.toByteArray_eq
public theorem myElfFile_len : myElfFile.len = 15960 := HelloGcc.K.len_eq

/-- Bytes `[0x1060, 0x1068)`. -/
@[expose] public def main_0_bytes : List UInt8 := [243, 15, 30, 250, 72, 131, 236, 8]
/-- Bytes `[0x1068, 0x107b)`. -/
@[expose] public def main_1_bytes : List UInt8 := [72, 141, 61, 149, 15, 0, 0, 232, 220, 255, 255, 255, 49, 192, 72, 131, 196, 8, 195]

set_option maxRecDepth 100000 in
public theorem main_0 : Win myElfFile 0x1060 0x1068 main_0_bytes :=
  ⟨HelloGcc.K.wf_true, by decide, by rw [myElfFile_len]; decide, by
    rw [myElfFile_eq, ← KBytes.toList_slice HelloGcc.K _ _ HelloGcc.K.wf_true
      (by rw [HelloGcc.K.len_eq]; decide)]
    decide +kernel⟩

set_option maxRecDepth 100000 in
public theorem main_1 : Win myElfFile 0x1068 0x107b main_1_bytes :=
  ⟨HelloGcc.K.wf_true, by decide, by rw [myElfFile_len]; decide, by
    rw [myElfFile_eq, ← KBytes.toList_slice HelloGcc.K _ _ HelloGcc.K.wf_true
      (by rw [HelloGcc.K.len_eq]; decide)]
    decide +kernel⟩

end Silmaril.Elf.SymbolCode.Examples.HelloGcc
