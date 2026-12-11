module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.File.Header.Paged.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.File.Header.Paged.Defs

namespace Silmaril.Formats.Sqlite.File.Header

private def bytes : ByteArray := include_bytes "../../../Integrity/Ownership/data/owned.db"

private def atOffset (i : Nat) : Option UInt8 :=
  if 12 ≤ i ∧ i < 112 then bytes[i-12]? else none

#guard (Raw.readFrom? atOffset 12).bind Raw.project? == parseHeader? ⟨bytes⟩
#guard (Raw.readFrom? (fun i => if i = 111 then none else atOffset i) 12).isNone
#guard readPageOne? 512 (PageRead.ofByteArray 512 bytes) == parseHeader? ⟨bytes⟩
#guard (readPageOne? 512 (PageRead.ofByteArray 100 bytes)).isNone
#guard (readPageOne? 1024 (PageRead.ofByteArray 1024 bytes)).isNone
#guard (readPageOne? 512 (fun _ => none)).isNone

end Silmaril.Formats.Sqlite.File.Header
