module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Replacement.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Replacement.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def wire : KBytes :=
  pack (include_bytes
    "../../../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-replacements-lz4-advertised.arrows")

public def run : IO Unit := do
  let strict ← match Lz4.Replacement.read {} wire with
    | .ok trace => pure trace
    | .error cause => throw (IO.userError s!"strict replacement reader: {repr cause}")
  let linked ← match read {} wire with
    | .ok trace => pure trace
    | .error cause => throw (IO.userError s!"linked replacement reader: {repr cause}")
  check "linked replacement preserves bases and lifecycle events"
    (linked.fields == strict.fields && linked.bases == strict.bases && linked.events == strict.events)
  check "linked replacement reaches exact EOS"
    (match strict.termination, linked.termination with
    | .eos left, .eos right => left == right
    | _, _ => false)
  let quota ← match read { lz4.body.quota := ⟨0, 0⟩ } wire with
    | .ok trace => pure trace
    | .error cause => throw (IO.userError s!"opening linked replacement quota fixture: {repr cause}")
  check "linked replacement charges replacement and record buffers"
    (match quota.termination with
    | .failed _ _ (.codec (.buffer (.workLimit 0 _ 0))) => true
    | _ => false)
  IO.println "Arrow IPC typed linked LZ4 replacement: active lifecycle parity, EOS and aggregate quota passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Replacement.Tests
