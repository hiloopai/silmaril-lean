module

import Silmaril.Formats.Compression.Lz4Raw.History.Thms

namespace Silmaril.Formats.Compression.Lz4Raw.History.Tests

open Silmaril.Formats.Compression.Lz4Raw

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

public def run : IO Unit := do
  let history := [97]
  let block : Block :=
    .more ⟨[], 1, 4⟩ (.final [98, 99, 100, 101, 102])
  let decoded ← match expand history block with
    | .ok bytes => pure bytes
    | .error cause => throw (IO.userError s!"linked raw block failed: {repr cause}")
  require "cross-block overlap uses prior history" (decoded == [97, 97, 97, 97, 98, 99, 100, 101, 102])
  let next := advance history decoded
  require "history is bounded" (next.length ≤ limit)
  require "short history is retained" (next == history ++ decoded)
  let repeated ← match expand next (.more ⟨[], 1, 3⟩ (.final [120, 121, 122, 123, 124])) with
    | .ok bytes => pure bytes
    | .error cause => throw (IO.userError s!"second linked raw block failed: {repr cause}")
  require "second block reads evolved history" (repeated.take 3 == [102, 102, 102])
  IO.println "LZ4 linked raw history: cross-block match, overlap and bounded evolution passed"

end Silmaril.Formats.Compression.Lz4Raw.History.Tests
