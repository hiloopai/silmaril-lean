module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def wire : KBytes :=
  pack (include_bytes
    "../../../../../../../../../tests/formats/arrow-ipc/lz4-frame/mixed-values-lz4.arrows")

public def run : IO Unit := do
  let strict ← match Lz4.read {} wire with
    | .ok trace => pure trace
    | .error cause => throw (IO.userError s!"strict typed LZ4 reader: {repr cause}")
  let linked ← match read {} wire with
    | .ok trace => pure trace
    | .error cause => throw (IO.userError s!"linked typed LZ4 reader: {repr cause}")
  check "linked opt-in preserves fields, bases and batches"
    (linked.fields == strict.fields && linked.bases == strict.bases && linked.batches == strict.batches)
  check "linked opt-in reaches exact EOS" (linked.termination == .eos 2640)
  check "strict reader remains independent profile" (strict.termination == .eos 2640)
  let refused ← match read { body.quota := ⟨0, 0⟩ } wire with
    | .ok trace => pure trace
    | .error cause => throw (IO.userError s!"opening linked quota fixture: {repr cause}")
  check "linked typed reader charges aggregate quota"
    (match refused.termination with
    | .failed 0 384 (.buffer (.workLimit 0 _ 0)) => true
    | _ => false)
  IO.println "Arrow IPC typed linked LZ4 stream: opt-in readback, strict parity, EOS and aggregate quota passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Tests
