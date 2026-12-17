module

import Silmaril.Dwarf.Location.GnuClient.Defs
meta import Silmaril.Dwarf.Location.GnuClient.Defs

/-! Locate two locals and their parent using only the three section images.
GDB registers, statement views and the function symbol arrive separately. -/

open Silmaril.Dwarf Silmaril.Dwarf.Location

private def result {ε α : Type} [Repr ε] : Except ε α → IO α
  | .error err => throw (IO.userError (reprStr err))
  | .ok x => pure x

private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "expected unsigned decimal")
  return n

private def named (idx : GnuClient.Index) (tag : Nat) (name : String) : IO Info.Die := do
  let attr : Info.Attribute := ⟨3, 8, .octets name.toUTF8.data.toList⟩
  let [d] := idx.unit.entries.filter (fun d => d.tag == tag && d.attribute 3 == some attr)
    | throw (IO.userError s!"expected unique inline name {name}")
  return d

private def localOf (idx : GnuClient.Index) (parent : Info.Die) (name : String) :
    IO GnuClient.Binding := do
  let d ← named idx 0x34 name
  let some b := idx.lookup d.pos | throw (IO.userError s!"missing binding for {name}")
  unless b.owner.die == d && d.parent == some parent.pos && (idx.lookup (d.pos + 1)).isNone do
    throw (IO.userError "wrong owner or DIE start")
  return b

private def endpoints (b : GnuClient.Binding) : List (GnuViews.Point × GnuViews.Point) :=
  b.locals.rows.map (fun r => (r.first, r.stop))

public def main (args : List String) : IO Unit := do
  let path :: args := args | throw (IO.userError "expected directory")
  let width :: pc :: stop :: arg :: a :: b :: c :: d :: e :: regs ← args.mapM number
    | throw (IO.userError "expected format, symbol, input, views and registers")
  unless a < b && b < c && c < d && d < e && regs.length == 16 do
    throw (IO.userError "unexpected views or registers")
  let dir := System.FilePath.mk path
  let abbr ← IO.FS.readBinFile (dir / "abbrev")
  let lists ← IO.FS.readBinFile (dir / "loclists")
  let sections : ByteArray → Info.Sections := fun info k => match k with
    | .info => some info
    | .abbrev => some abbr
    | .loclists => some lists
    | _ => none
  let idx ← result (GnuClient.decode (sections (← IO.FS.readBinFile (dir / "info"))) 0)
  unless idx.unit.header.format.offsetSize * 8 == width && idx.bindings.length == 2 do
    throw (IO.userError "wrong format or packet count")
  let f ← named idx 0x2e "f"
  unless f.attribute 0x11 == some ⟨0x11, 1, .unsigned pc⟩ &&
      f.attribute 0x12 == some ⟨0x12, 7, .unsigned (stop - pc)⟩ do
    throw (IO.userError "function disagrees with symbol")
  let some ⟨_, 0x18, .octets fb⟩ := f.attribute 0x40 | throw (IO.userError "missing frame")
  let frames := Locations.single (← result (decodeExpression (GnuClient.context .double) fb))
  let n ← localOf idx f "n"
  let m ← localOf idx f "m"
  let pt := fun v => GnuViews.Point.mk pc v
  let last := GnuViews.Point.mk stop 0
  unless endpoints n == [(pt a, pt c), (pt c, pt e), (pt e, last)] &&
      endpoints m == [(pt b, pt d), (pt d, last)] do
    throw (IO.userError "range endpoints disagree with statement rows or function end")
  let base := regs[7]! + 8
  let machine : Machine :=
    { size := .double, pc, reg := fun i => regs[i]?, mem := fun _ => none, cfa := some base }
  let check := fun (x : GnuClient.Binding) view value =>
    x.locals.check view frames [⟨pc, stop⟩] machine base 16 ⟨32, value, none⟩
  for (view, nv, mv) in [(b, 7, 13), (c, 19, 13), (d, 19, 33), (e, arg, 33)] do
    unless (← result (check n (some (pt view)) nv)) && (← result (check m (some (pt view)) mv)) do
      throw (IO.userError "local disagrees with source")
  let .error .missingView := check n none 7 | throw (IO.userError "guessed a view")
  let swapped ← result (GnuClient.decode (sections (← IO.FS.readBinFile (dir / "swap"))) 0)
  let ns ← localOf swapped f "n"
  let ms ← localOf swapped f "m"
  unless ns.owner.pair == m.owner.pair && ms.owner.pair == n.owner.pair do
    throw (IO.userError "expected a structural swap")
  -- Both swapped owners are live at b. Only the independent values expose the mistake.
  if (← result (check ns (some (pt b)) 7)) || (← result (check ms (some (pt b)) 13)) then
    throw (IO.userError "swapped owner passed semantic check")
  let alias := sections (← IO.FS.readBinFile (dir / "alias"))
  let _ ← result (Info.GnuViews.decode .little alias 0 .info)
  let .error .badStart := GnuClient.decode alias 0 | throw (IO.userError "alias accepted")
