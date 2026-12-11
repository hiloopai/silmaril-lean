module

import Silmaril.Machine.SQLite.Spec.Vacuum.Playback.Defs
meta import Silmaril.Machine.SQLite.Spec.Vacuum.Playback.Defs

open Silmaril.Formats Silmaril.Machine.SQLite.Spec.Vacuum

/-- Read scratch inputs and compare the pure result. A dash expects refusal.
The driver cannot publish the returned bytes. -/
public def main : List String → IO UInt32
  | [] => pure 0
  | journal :: working :: expected :: rest => do
    let undo ← IO.FS.readBinFile journal
    let initial ← IO.FS.readBinFile working
    let want : Option Bytes ←
      if expected == "-" then pure none else do
        let data ← IO.FS.readBinFile expected
        pure (some ⟨data⟩)
    unless Playback.run? ⟨undo⟩ ⟨initial⟩ == want do
      IO.eprintln s!"Playback model mismatch for {working}"
      return 1
    main rest
  | _ => pure 2
