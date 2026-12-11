module

import Silmaril.Formats.Sqlite.File.Header.Raw.Thms
meta import Silmaril.Formats.Sqlite.File.Header.Raw.Defs

namespace Silmaril.Formats.Sqlite.File.Header.Raw

-- SQLite 3.46.1 on a new file:
-- PRAGMA page_size=512; PRAGMA auto_vacuum=INCREMENTAL; CREATE TABLE t(x);
private def fixture : ByteArray := ⟨#[
  83, 81, 76, 105, 116, 101, 32, 102, 111, 114, 109, 97, 116, 32, 51, 0, 2, 0, 1, 1,
  0, 64, 32, 32, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 46, 122, 113]⟩

private def fields : List Field :=
  [.magic, .pageSize, .writeVersion, .readVersion, .reserved, .maxPayload, .minPayload,
   .leafPayload, .changeCounter, .pageCount, .freelistTrunk, .freelistCount, .schemaCookie,
   .schemaFormat, .cacheSize, .largestRoot, .encoding, .userVersion, .incrementalVacuum,
   .applicationId, .expansion, .versionValidFor, .sqliteVersion]

example (f : Field) : f ∈ fields := by cases f <;> decide
example : fields.flatMap (fun f => (List.range f.width).map (f.offset + ·)) =
    List.range 100 := by decide +kernel

#guard (decode? fixture).map (fun h => h.value .sqliteVersion) == some 3046001
#guard ((decode? fixture).bind project?).map Header.pageSize == some 512
#guard ((decode? fixture).bind validate?).map (fun v => v.raw.encode) == some fixture
#guard ((decode? fixture).bind (fun h => ofNat? h.toNat)).map encode == some fixture
#guard (ofNat? (256^100)).isNone
#guard (ofNat? 1).map (fun h => (h.value .magic, h.value .sqliteVersion)) == some (0, 1)
#guard (decode? (fixture.push 0)).isNone
#guard (Raw.read? (View.ofByteArray (fixture.push 0))).map encode == some fixture
#guard (Raw.read? (View.ofByteArray (fixture.extract 0 99))).isNone

-- The validated projection forgets which nonzero flag was stored.
private def other := fixture.set! 67 2
#guard other != fixture
#guard (decode? other).bind project? == (decode? fixture).bind project?

private def malformed := (fixture.set! 0 0).set! 91 255
#guard (decode? malformed).map encode == some malformed
#guard ((decode? malformed).bind project?).isNone

end Silmaril.Formats.Sqlite.File.Header.Raw
