module

import Silmaril.Machine.MachineIR.Dispatch.Defs
import Silmaril.Machine.MachineIR.Leaves.Defs
import Silmaril.Machine.MachineIR.External.Defs
meta import Silmaril.Machine.MachineIR.Dispatch.Defs
meta import Silmaril.Machine.MachineIR.Leaves.Defs
meta import Silmaril.Machine.MachineIR.External.Defs

/-! Executable census driver. Each input line gives the length assigned
by the disassembler followed by up to 15 bytes of executable memory. -/

open Silmaril.Machine.MachineIR

def classify : Op → String
  | .bir _ => "bir"
  | .prim (.int _) _ => "integer"
  | .prim (.simd _) _ => "simd"
  | .prim (.scalar _) _ => "scalar"
  | .prim (.sse2 _) _ => "sse2"
  | .prim (.packed _) _ => "packed"
  | .prim (.relative _) _ => "relative"
  | .prim (.baseInt _) _ => "baseInt"
  | .prim (.small _) _ => "small"
  | .prim (.stringOp _) _ => "string"

/-- Run the public dispatcher. Cross-check *all* candidate backends,
including lanes that a first-success dispatcher would skip. -/
def laneOf (bs : List Silmaril.X86.Byte) (op : Op) : IO String := do
  let lane := match Dispatch.fromBytes bs with
    | some (.bir _) => "bir"
    | some (.integer _) => "integer"
    | some (.simd _) => "simd"
    | some (.scalar _) => "scalar"
    | none => "concrete"
  let candidates := [
    ("bir", classify op == "bir"),
    ("integer", (Silmaril.Machine.SQLiteInt.summarize op).isSome),
    ("simd", (Silmaril.Machine.SQLiteSIMD.summarize op).isSome),
    ("scalar", (Silmaril.Machine.SQLiteFP.summarize? op).isSome)]
  let names := (candidates.filter (·.2)).map (·.1)
  if names != (if lane == "concrete" then [] else [lane]) then
    throw (IO.userError s!"dispatcher or lane overlap mismatch for {repr bs}")
  return lane

public def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  for (pc, sym) in External.plt do
    output.putStrLn s!"plt {pc.toNat} {sym.linkName}"
  for (name, t) in [("sqlite3_str_length", SQLite.lengthTest),
      ("sqlite3_libversion_number", Leaves.versionTable), ("memjrnlFileSize", Leaves.sizeTable),
      ("pthreadMutexEnter", [(0x15590, SQLite.mutexEnter)])] do
    for (pc, row) in t do
      let raw := String.intercalate " " (row.bytes.map fun b => toString b.toNat)
      output.putStrLn s!"symbol {name} {pc.toNat} {raw}"
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let bytes ← (line.trimAscii.toString.splitOn " ").mapM fun field => do
      let some n := field.toNat? | throw (IO.userError "invalid byte")
      if n ≥ 256 then throw (IO.userError "byte out of range")
      pure (BitVec.ofNat 8 n)
    let size :: window := bytes | throw (IO.userError "missing length")
    let n := size.toNat
    if n == 0 || n > window.length || window.length > 15 then
      throw (IO.userError "invalid window")
    let bs := window.take n
    match compile bs with
    | none => output.putStrLn "unsupported undecoded"
    | some op =>
      if !validate bs op then throw (IO.userError "candidate failed validation")
      if decode window ≠ (decodeExact bs).map (·, n) then
        throw (IO.userError s!"window disagrees with slice {repr bs}")
      let path := classify op
      if ["bir", "integer", "simd"].contains path && !legacyRow ⟨bs, op⟩ then
        throw (IO.userError "open-machine replay mismatch")
      let lane ← laneOf bs op
      output.putStrLn s!"{path} {lane}"
