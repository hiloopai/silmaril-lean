module

public import Silmaril.Elf.Corpus.SqliteBufferLeaves.Defs
public import Silmaril.Elf.BufferLeaf.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteBufferLeaves.Replay

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteBufferLeaves

open Silmaril.Elf.BufferLeaf

/-- The GCC `-Og` image contains this exact local symbol and implements the get contract. -/
theorem og_get4 : Verified Og.file Og.get4 .get4 :=
  Silmaril.Proofs.Elf.Corpus.SqliteBufferLeaves.og_get4

/-- The GCC `-Og` image contains this exact local symbol and implements the put contract. -/
theorem og_put4 : Verified Og.file Og.put4 .put4 :=
  Silmaril.Proofs.Elf.Corpus.SqliteBufferLeaves.og_put4

/-- The pinned file's PT_LOAD sizes and bounds admit load bias zero. -/
theorem og_placement_zero : Silmaril.Elf.Link.ElfBind.Placement Og.file 0 :=
  Silmaril.Proofs.Elf.Corpus.SqliteBufferLeaves.og_placement_zero

/-- The eager loader's modeled relocation writes miss the read-only segments. -/
theorem og_eager_relocs : Silmaril.Elf.Exe.NoTextRelD Og.file false :=
  Silmaril.Proofs.Elf.Corpus.SqliteBufferLeaves.og_eager_relocs

/-- The unsupported GCC `-O0` body is still tied to its actual symbol and image. -/
theorem o0_get4_layout : Layout O0.file O0.get4 :=
  Silmaril.Proofs.Elf.Corpus.SqliteBufferLeaves.o0_get4_layout

end Silmaril.Elf.Corpus.SqliteBufferLeaves
