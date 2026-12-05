module

public import Silmaril.Elf.SymbolCode.Window.Defs
public import Silmaril.Elf.Staged.Pinned.HelloClang.Bytes
import Silmaril.Prelude.Bytes.Thms

/-! # Independent second-fixture edge producer (`examples/dyn/pinned/hello-clang`)

16008 bytes, pinned in `Silmaril.Elf.Staged.Pinned.HelloClang` (`raw`, `K`).

Deliberately reuses the same short local root and edge identifiers (`myElfRaw`, `myElfFile`,
`main_0`, `main_1`) as `Silmaril.Elf.SymbolCode.Examples.HelloGcc.Edges`, inside the distinct
namespace `Silmaril.Elf.SymbolCodeCaller.HelloClang`, so caller checks can exercise simultaneous
`.olean` import of two opaque roots with distinct qualified Lean `Name`s.

Both edges (`[0x1140, 0x1148)` and `[0x1148, 0x1151)`) lie inside one physical 4 KiB leaf
(`0x1000`–`0x1fff`); this is a certificate-edge split, not a physical leaf crossing.
-/

namespace Silmaril.Elf.SymbolCodeCaller.HelloClang

open Silmaril Silmaril.Elf.Staged.Pinned
open Silmaril.Elf.SymbolCode (Win)

/-- The file (public, not exposed: opaque to importers). -/
public noncomputable def myElfRaw : ByteArray := HelloClang.raw

/-- Its kernel bytes (public, not exposed: opaque to importers). -/
public noncomputable def myElfFile : KBytes := HelloClang.K

public theorem myElfRaw_eq : myElfRaw = HelloClang.raw := by rfl
public theorem myElfFile_eq : myElfFile = HelloClang.K := by rfl
public theorem myElfFile_toByteArray : myElfFile.toByteArray = myElfRaw := HelloClang.K.toByteArray_eq
public theorem myElfFile_len : myElfFile.len = 16008 := HelloClang.K.len_eq

/-- Bytes `[0x1140, 0x1148)`. -/
@[expose] public def main_0_bytes : List UInt8 := [0x50, 0x48, 0x8d, 0x3d, 0xbc, 0x0e, 0x00, 0x00]
/-- Bytes `[0x1148, 0x1151)`. -/
@[expose] public def main_1_bytes : List UInt8 := [0xe8, 0xe3, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0x59, 0xc3]

set_option maxRecDepth 100000 in
public theorem main_0 : Win myElfFile 0x1140 0x1148 main_0_bytes :=
  ⟨HelloClang.K.wf_true, by decide, by rw [myElfFile_len]; decide, by
    rw [myElfFile_eq, ← KBytes.toList_slice HelloClang.K _ _ HelloClang.K.wf_true
      (by rw [HelloClang.K.len_eq]; decide)]
    decide +kernel⟩

set_option maxRecDepth 100000 in
public theorem main_1 : Win myElfFile 0x1148 0x1151 main_1_bytes :=
  ⟨HelloClang.K.wf_true, by decide, by rw [myElfFile_len]; decide, by
    rw [myElfFile_eq, ← KBytes.toList_slice HelloClang.K _ _ HelloClang.K.wf_true
      (by rw [HelloClang.K.len_eq]; decide)]
    decide +kernel⟩

end Silmaril.Elf.SymbolCodeCaller.HelloClang
