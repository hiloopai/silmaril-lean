module

import Silmaril.Formats.Arrow.BodyCompression.Stream.Defs
import Batteries.Data.Except
meta import Silmaril.Formats.Arrow.BodyCompression.Stream.Defs
meta import Batteries.Data.Except

open Silmaril Silmaril.Formats.Arrow.BodyCompression.Stream

private def eos : KBytes := .leaf 8 0xffffffff
private def after := eos ++ KBytes.leaf 1 0
private def budget := Budget.ofLimits {}

#guard (read {} eos).map (·.termination) = .error (.envelope (.malformed .schemaOrder))
#guard (read { wireBytes := 7 } eos).map (·.termination) = .error (.wireLimit 8 7)
#guard (Internal.readSuffix {} eos [] 0 0 0 budget).2 = .eos 0
#guard (Internal.readSuffix {} after [] 0 0 0 budget).2 = .failed 0 0 .trailingBytes
#guard (Internal.readSuffix {} (.leaf 7 0xffffffff) [] 0 0 0 budget).2 =
  .failed 0 0 (.envelope (.malformed .truncated))
