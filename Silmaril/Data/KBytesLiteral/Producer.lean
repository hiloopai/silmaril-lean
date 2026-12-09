module

public import Silmaril.Prelude.Bytes.Literal.Window.Elab
public import Silmaril.Prelude.SliceCert.Elab

namespace Silmaril.Data.KBytesLiteral.Examples

-- 18 logical bytes in four full blocks and a two-byte tail.
kbytes_def sampleBytes of_chunks 4 18 [0x04030201, 0x08070605, 0x0c0b0a09, 0x100f0e0d, 0x1211]
kbytes_literal sample of_kbytes sampleBytes
  blocks [3, 4] windows [(4, 8), (7, 11), (18, 18)]

/-- Express the start of a window using a block index and a byte offset. -/
@[expose] public def windowFromBlock (source : KBytes.Literal) (block offset length : Nat) :
    Option KBytes :=
  let start := block * source.blockSize + offset
  source.window? start (start + length)

public theorem sample_windowFromBlock_eq :
    windowFromBlock sample 1 3 4 = sample.window? 7 11 := by rfl

register_lookup sample_windowFromBlock_eq for
  (Silmaril.KBytes.Literal.checked @ 1 composition windowFromBlock sample 1 3 4) as sample.window? 7 11

end Silmaril.Data.KBytesLiteral.Examples
