module

import Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip.Defs

namespace Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip.Tests

open Arrow.TimestampStream.Ordered (Stream)

private def source : Stream :=
  ⟨[⟨"utc", true, ⟨.millisecond, some "UTC"⟩⟩, ⟨"local", false, ⟨.nanosecond, none⟩⟩],
    [⟨3, [[none, some (-5), some 7], [some (-2^63), some 0, some (2^63 - 1)]]⟩,
     ⟨1, [[some 0], [some (-1)]]⟩]⟩

private def expectError (expected : Error) (result : Except Error Bytes) : IO Unit :=
  match result with
  | .error actual => unless actual = expected do
      throw (IO.userError s!"Ordered TIMESTAMP GZIP expected {repr expected}, got {repr actual}")
  | .ok _ => throw (IO.userError s!"Ordered TIMESTAMP GZIP accepted {repr expected}")

public def run : IO Unit := do
  let limits : Limits := { maxPages := 4, maxExpandedBytes := 72 }
  let wire ← match emit limits source with
    | .ok wire => pure wire
    | .error cause => throw (IO.userError s!"Ordered TIMESTAMP GZIP rejected exact limits: {repr cause}")
  expectError (.pageCount 3 4) (emit { limits with maxPages := 3 } source)
  expectError (.expandedBytes 71 72) (emit { limits with maxExpandedBytes := 71 } source)
  expectError (.ordered (.page 0 1 (.requiredNull 0))) (emit limits
    { source with batches := [⟨1, [[some 0], [none]]⟩] })
  expectError (.ordered (.annotation 0 .seconds)) (emit limits
    { fields := [⟨"seconds", true, ⟨.second, none⟩⟩], batches := [] })
  match emit { limits with ordered.writer.leaf.page.compressedBytes := 0 } source with
  | .error (.storedPageBytes 0 0 0 actual) =>
    unless actual > 0 do throw (IO.userError "GZIP member was empty")
  | _ => throw (IO.userError "Ordered TIMESTAMP GZIP missed the stored-byte cap")
  expectError (.ordered (.annotation 0 (.timezone "Europe/Berlin"))) (emit limits
    { fields := [⟨"named", true, ⟨.millisecond, some "Europe/Berlin"⟩⟩], batches := [] })
  expectError (.ordered (.page 0 0 (.pageLimit 0)))
    (emit { limits with ordered.writer.leaf.framing.maxHeaderBytes := 0 } source)
  match emit { limits with ordered.writer.maxFileBytes := wire.length } source with
  | .ok exactWire =>
    unless exactWire = wire do throw (IO.userError "Exact file cap changed GZIP emission")
  | .error cause => throw (IO.userError s!"Exact GZIP file cap was rejected: {repr cause}")
  match emit { limits with ordered.writer.maxFileBytes := wire.length - 1 } source with
  | .error (.ordered (.footer _)) => pure ()
  | _ => throw (IO.userError "Ordered TIMESTAMP GZIP missed the file-byte cap")
  IO.println "Ordered TIMESTAMP GZIP: signed ticks, nullable groups, typed refusals and exact limits passed"

end Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip.Tests
