module

import all Silmaril.Elf.CAbi.Header.Reflect.Thms
import all Silmaril.Elf.CAbi.Header.Reflect.Pointers
import all Silmaril.Formats.Sqlite.File.Header.Reflect.Thms
import all Silmaril.Formats.Sqlite.File.Header.Reflect.Pointers
import all Silmaril.Elf.CAbi.EntryHeader.Reflect.Thms
import all Silmaril.Elf.CAbi.EntryHeader.Reflect.Pointers
import all Silmaril.Formats.Sqlite.Wal.Header.Reflect.Thms
import all Silmaril.Formats.Sqlite.Wal.Header.Reflect.Pointers
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  for topic in [`Silmaril.Elf.CAbi.Header.Reflect, `Silmaril.Formats.Sqlite.File.Header.Reflect,
      `Silmaril.Elf.CAbi.EntryHeader.Reflect, `Silmaril.Formats.Sqlite.Wal.Header.Reflect] do
    let mut count : Nat := 0
    for (name, _) in env.constants do
      let some i := env.getModuleIdxFor? name | continue
      unless topic.isPrefixOf env.header.moduleNames[i.toNat]! do continue
      for ax in ← collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      count := count + 1
    if count == 0 then throwError "No declarations found for {topic}"
    logInfo m!"Checked {count} declarations in {topic}"
