module

public import Silmaril.Data.IncludeBytes.Kernel
public import Silmaril.Elf.BufferLeaf.Defs
public import Silmaril.Elf.Parse.Defs

/-! # SQLite 3.54.1 corpus buffer leaves

The GCC `-Og` artifact has SHA-256
`2b814a220b3efbee1e00954ff6dc8e932e49297aeca0b9edce95d7bc5d7517a6`.
The GCC `-O0` artifact used for a rejection has SHA-256
`0b067388f3f4f5c644dbebd9b832ec18b16fcfa0e857b0b7fa558fb3549bd4f4`.
-/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteBufferLeaves

open Silmaril.Elf.BufferLeaf (Function)
open Silmaril.X86.BufferLeaf (Rule)

namespace Og

noncomputable def raw : ByteArray :=
  include_bytes "../../../../corpus/variants/sqlite/3.54.1/default/x86_64/Og/unstripped/libsqlite3.so"

kbytes_def bytes of_include raw

noncomputable abbrev file : Silmaril.X86.Link.Blob := blobOf ⟨raw⟩

def get4 : Function :=
  ⟨"sqlite3Get4byte".toList.map Char.toNat, 1294, 0x29c41, Rule.get4.bytes⟩

def put4 : Function :=
  ⟨"sqlite3Put4byte".toList.map Char.toNat, 1288, 0x299bb, Rule.put4.bytes⟩

end Og

namespace O0

noncomputable def raw : ByteArray :=
  include_bytes "../../../../corpus/variants/sqlite/3.54.1/default/x86_64/O0/unstripped/libsqlite3.so"

kbytes_def bytes of_include raw

noncomputable abbrev file : Silmaril.X86.Link.Blob := blobOf ⟨raw⟩

def get4 : Function :=
  ⟨"sqlite3Get4byte".toList.map Char.toNat, 296, 0x1f8c7,
   [0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0x7d, 0xe8, 0x48, 0x8b, 0x45, 0xe8,
    0x8b, 0x00, 0x89, 0x45, 0xfc, 0x8b, 0x45, 0xfc, 0x0f, 0xc8, 0x5d, 0xc3]⟩

end O0

end Silmaril.Elf.Corpus.SqliteBufferLeaves
