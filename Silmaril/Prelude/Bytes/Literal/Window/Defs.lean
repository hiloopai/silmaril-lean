module

public import Silmaril.Prelude.Span.KBytes.Defs

@[expose] public section

namespace Silmaril.KBytes

/-- A dense byte literal with a positive, fixed block size. `bytes.len` is the logical byte
length and exclusive end of the addressable extent. The last block can be short. -/
structure Literal where
  bytes : KBytes
  blockSize : Nat
  blockSize_pos : 0 < blockSize
  wf : bytes.wf = true

namespace Literal

/-- The logical byte extent of the dense literal. -/
def logicalLen (source : Literal) : Nat := source.bytes.len

/-- Validate the block size and the source's cached lengths at the input boundary. -/
def ofKBytes? (bytes : KBytes) (blockSize : Nat) : Option Literal :=
  if h : 0 < blockSize then
    if wf : bytes.wf = true then some ⟨bytes, blockSize, h, wf⟩ else none
  else none

/-- Check the zero-based half-open byte bounds and slice this particular source tree.
The result can retain a node at a crossed child boundary. Empty windows at the end fit. -/
def window? (source : Literal) (start stop : Nat) : Option KBytes := do
  let span ← Span.ofBounds start stop
  source.bytes.sliceSpan? span

/-- Select a zero-based block by index. The final block gives exactly its logical bytes. -/
def block? (source : Literal) (index : Nat) : Option KBytes :=
  let start := index * source.blockSize
  if start < source.bytes.len then
    source.window? start (min (start + source.blockSize) source.bytes.len)
  else none

end Literal
end Silmaril.KBytes
