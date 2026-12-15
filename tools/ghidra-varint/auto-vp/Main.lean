module
public meta import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVPIO.Defs

open Silmaril.Machine.Ghidra.Varint.VexGhidra

public meta def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  match Lean.Json.parse line >>= AutoVPIO.translate with
  | .error msg => throw (IO.userError msg)
  | .ok j => IO.println j.compress
