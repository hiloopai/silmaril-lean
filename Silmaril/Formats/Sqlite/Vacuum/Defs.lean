module

public import Silmaril.Formats.Sqlite.Vacuum.Rebuild

/-! # Native SQLite VACUUM slice

This module is the pure verification seam for the executable SQLite VACUUM
slice. It decodes an admitted source, plans a compact rebuild, decodes the
rebuilt bytes, and returns only after the normalized logical observation is
unchanged. IO and publication live in `tools/sqlite-vacuum-lean`.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

open Silmaril.Formats

structure Result where
  bytes : Bytes
  sourceObservation : Observation
  outputObservation : Observation
  verified : outputObservation = sourceObservation

def compactInto (source : Bytes) (opt : Options := {}) : Except Error Result := do
  let input ← decodeSupported source
  let sourceObservation := input.observation
  let outputBytes ← encodeSupported input opt
  let output ← decodeSupported outputBytes
  let outputObservation := output.observation
  if h : outputObservation = sourceObservation then
    pure ⟨outputBytes, sourceObservation, outputObservation, h⟩
  else
    throw .verification

end Silmaril.Formats.Sqlite.Vacuum
