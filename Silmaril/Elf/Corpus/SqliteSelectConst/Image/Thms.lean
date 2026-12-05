module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Image.Defs
public import Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So.Bytes
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Image

public section

namespace Silmaril.Elf.Corpus.SqliteSelectConst.Image

open Silmaril.Elf.Link
open Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So (F)
open Silmaril.Process (Memory)

theorem text_code {span : Span} (member : span ∈ text) :
    ElfBind.CodeAt F span.address span.bytes :=
  Proofs.Elf.Corpus.SqliteSelectConst.text_code member

theorem text_loaded {memory : Memory} (placement : ElfBind.Placement F 0)
    (loaded : ElfBind.RoLoaded F 0 memory) {span : Span} (member : span ∈ text) :
    memory.fetchBytes span.address span.bytes.length = some span.bytes :=
  Proofs.Elf.Corpus.SqliteSelectConst.text_loaded placement loaded member

theorem dispatch_loaded {memory : Memory} (loaded : ElfBind.RoLoaded F 0 memory)
    {span : Span} (member : span ∈ dispatch) :
    memory.readBytes span.address span.width = some span.bytes :=
  Proofs.Elf.Corpus.SqliteSelectConst.dispatch_loaded loaded member

end Silmaril.Elf.Corpus.SqliteSelectConst.Image
