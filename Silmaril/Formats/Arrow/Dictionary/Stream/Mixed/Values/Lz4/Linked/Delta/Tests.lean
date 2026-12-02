module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Delta.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Delta.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def wire : KBytes :=
  pack (include_bytes
    "../../../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-deltas-lz4.arrows")

public def run : IO Unit := do
  let strict ← match Lz4.Delta.read {} wire with
    | .ok trace => pure trace
    | .error cause => throw (IO.userError s!"strict delta reader: {repr cause}")
  let linked ← match read {} wire with
    | .ok trace => pure trace
    | .error cause => throw (IO.userError s!"linked delta reader: {repr cause}")
  check "linked delta preserves fields, bases and ordered lifecycle events"
    (linked.fields == strict.fields && linked.bases == strict.bases && linked.events == strict.events)
  check "linked delta reaches exact EOS" (linked.termination == .eos 4656)
  let quota ← match read { lz4.body.quota := ⟨0, 0⟩ } wire with
    | .ok trace => pure trace
    | .error cause => throw (IO.userError s!"opening linked delta quota fixture: {repr cause}")
  check "linked delta charges dictionary and record buffers"
    (match quota.termination with
    | .failed _ _ (.codec (.buffer (.workLimit 0 _ 0))) => true
    | _ => false)
  IO.println "Arrow IPC typed linked LZ4 delta: active lifecycle parity, EOS and aggregate quota passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Delta.Tests
