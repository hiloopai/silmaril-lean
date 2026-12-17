module

import Silmaril.Dwarf.Location.GnuViews.Defs
meta import Silmaril.Dwarf.Location.GnuViews.Defs

/-! Compare one stripped machine snapshot and three independent source expectations. -/

open Silmaril.Dwarf Silmaril.Dwarf.Location

private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "expected unsigned decimal")
  return n

private def result {ε α : Type} [Repr ε] : Except ε α → IO α
  | .error err => throw (IO.userError (reprStr err))
  | .ok x => pure x

public def main (args : List String) : IO Unit := do
  let dir :: args := args | throw (IO.userError "expected fixture directory")
  let width :: low :: vo :: lo :: pc :: stop :: arg :: a :: b :: c :: regs ← args.mapM number
    | throw (IO.userError "expected CU, offsets, symbol, argument, views and registers")
  unless regs.length == 16 && (width == 32 || width == 64) do
    throw (IO.userError "wrong register count or DWARF format")
  let ctx : Context := { version := .v5, size := .double }
  let data ← IO.FS.readBinFile (System.FilePath.mk dir / "lists")
  let input : GnuViews.Input :=
    { ctx, format := if width == 32 then .dwarf32 else .dwarf64,
      src := .ofBytes data, views := ⟨.loclists, vo⟩,
      locations := ⟨.loclists, lo⟩, initial := some low }
  let (ls, rest) ← result (GnuViews.decode input)
  let expectedPoints : List (GnuViews.Point × GnuViews.Point) :=
    [(⟨pc, a⟩, ⟨pc, b⟩), (⟨pc, b⟩, ⟨pc, c⟩), (⟨pc, c⟩, ⟨stop, 0⟩)]
  unless rest.pos == data.size && ls.rows.map (fun r => (r.first, r.stop)) == expectedPoints do
    throw (IO.userError "list disagrees with independent statement views and symbol extent")
  let frame ← IO.FS.readBinFile (System.FilePath.mk dir / "frame")
  let frames := Locations.single (← result (decodeExpression ctx frame.data.toList))
  let base := regs[7]! + 8
  let m : Machine :=
    { size := .double, pc, reg := fun i => regs[i]?, mem := fun _ => none, cfa := some base }
  let scope : List Span := [⟨pc, stop⟩]
  let cases : List (Nat × Nat × Place) := [(a, 7, .value), (b, 19, .value), (c, arg, .register 5)]
  for (view, value, place) in cases do
    let e : Expected := ⟨32, value, some [⟨place, 32, 0⟩]⟩
    for v in [a, b, c] do
      let ok ← result (ls.check (some ⟨pc, v⟩) frames scope m base 16 e)
      unless ok == (view == v) do throw (IO.userError "wrong local at the same PC")
    let .error .missingView := ls.check none frames scope m base 16 e
      | throw (IO.userError "missing context accepted")
  -- Exchange two complete pairs. This still satisfies the grammar but
  -- changes which expression belongs to the first independently known view.
  unless lo == vo + 6 do throw (IO.userError "fixture expects single-byte view digits")
  let bytes := data.data.toList
  let tail := bytes.drop vo
  let changed := bytes.take vo ++ (tail.drop 2).take 2 ++ tail.take 2 ++ tail.drop 4
  let (wrong, _) ← result (GnuViews.decode { input with src := .ofBytes ⟨changed.toArray⟩ })
  if ← result (wrong.check (some ⟨pc, a⟩) frames scope m base 16 ⟨32, 7, none⟩) then
    throw (IO.userError "a changed pair binding passed independent verification")
