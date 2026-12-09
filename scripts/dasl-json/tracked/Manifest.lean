module

import all Snapshot

open Silmaril.Formats.Dasl.Json

private def expected : String := "{\"flag\":null}\n"

-- Exact bytes of this small fixture, including its final LF.
example : Snapshot.source.len = expected.utf8ByteSize := Snapshot.sourceSize
example : Source.TextAt Snapshot.source 0 expected := rfl
