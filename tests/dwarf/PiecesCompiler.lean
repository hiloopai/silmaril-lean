module

import Silmaril.Dwarf.Location.Defs
meta import Silmaril.Dwarf.Location.Defs

/-! Check two-field source objects against stripped Linux x86-64 register snapshots. -/

open Silmaril.Dwarf Silmaril.Dwarf.Location

private def number (x : String) : IO Nat := do
  let some n := x.toNat? | throw (IO.userError "expected unsigned decimal")
  return n

private def bytes (text : String) : IO (List UInt8) :=
  (text.splitOn ",").mapM fun x => do
    let n ← number x
    if n ≥ 256 then throw (IO.userError "expected a byte")
    return UInt8.ofNat n

private def baseType (text : String) : IO IntegerType := do
  let [off, width, enc] := text.splitOn "," | throw (IO.userError "expected base type DIE")
  let size ← match width with
    | "1" => pure Size.byte
    | "2" => pure Size.half
    | "4" => pure Size.word
    | "8" => pure Size.double
    | _ => throw (IO.userError "unsupported integer width")
  let signed ← match enc with
    | "5" | "6" => pure true
    | "7" | "8" => pure false
    | _ => throw (IO.userError "unsupported base type")
  return ⟨← number off, size, signed⟩

private def result {ε α : Type} [Repr ε] (name : String) : Except ε α → IO α
  | .error err => throw (IO.userError s!"{name} failed with {reprStr err}")
  | .ok x => pure x

public def main (args : List String) : IO Unit := do
  let [dir, cc, v, start, stop, low, frame, types, regs] := args.take 9
    | throw (IO.userError "expected CU, function, frame, types and registers")
  let version ← match v with
    | "4" => pure Version.v4
    | "5" => pure Version.v5
    | _ => throw (IO.userError "unsupported version")
  let tys ← (types.splitOn ";").mapM baseType
  let ctx : Context := { version, size := .double, typeAt := fun n => tys.find? (·.die == n) }
  let rs ← (regs.splitOn ",").mapM number
  unless rs.length == 16 && args.length == 12 do throw (IO.userError "missing registers or locals")
  let sp := rs[7]!
  let m : Machine :=
    { size := .double, pc := ← number start, cfa := some (sp + 8),
      reg := fun n => rs[n]?, mem := fun _ => none }
  let scope : List Span := [⟨m.pc, ← number stop⟩]
  let base := if cc == "gcc" then sp + 8 else sp
  let frames := Locations.single (← result "frame" (decodeExpression ctx (← bytes frame)))
  for row in args.drop 9 do
    let [name, a, b, ref, text] := row.splitOn ";" | throw (IO.userError "bad pair")
    let x ← number a
    let y ← number b
    let block ← bytes text
    let mut ls : Pieces.Locals := ⟨ctx, [], some (Wire.Cursor.ofBytes ⟨block.toArray⟩)⟩
    if ref != "-" then
      let src := Wire.Cursor.ofBytes (← IO.FS.readBinFile (System.FilePath.mk dir / "locations"))
      let sectionId := ListKind.locations.sectionId version
      let target ← match ref.splitOn "," with
        | [off] => pure (ListRef.direct ⟨sectionId, ← number off⟩)
        | [off, index] => pure (ListRef.indexed ⟨sectionId, ← number off⟩ (← number index))
        | _ => throw (IO.userError "invalid list reference")
      ls ← result name (Pieces.readList ctx src target (some (← number low)))
      unless (ls.select m.pc).map Wire.Cursor.bytes == [block] do
        throw (IO.userError s!"{name} disagrees with independent list selection")
    let hole := cc == "clang" && name == "values"
    let places : List Place := if name == "nums" then [.register 5, .register 4]
      else [if hole then .absent else .value, .value]
    let layout := places.map (fun p => Slice.mk p 64 0)
    let e : Expected := ⟨128, x + 2^64 * y, some layout⟩
    let valid ← result name (Pieces.checkAtPC ls frames scope m base 64 e)
    if valid == hole then throw (IO.userError s!"{name} reported unexpected availability or value")
    let l ← result name (Pieces.decode ctx block)
    let ps ← result name (Pieces.observe l m (some base) 64 128)
    unless ps.map Part.slice == layout && ps.map Part.value == [if hole then none else some x, some y] do
      throw (IO.userError s!"{name} incorrect parts {reprStr ps}")
    for wrong in [{ e with value := e.value ^^^ 1 }, { e with value := e.value ^^^ (2 ^ 64) },
        { e with layout := some [] }] do
      if ← result name (Pieces.checkAtPC ls frames scope m base 64 wrong) then
        throw (IO.userError s!"{name} accepted a changed value or layout")
