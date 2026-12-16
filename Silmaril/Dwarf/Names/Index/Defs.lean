module

public import Silmaril.Dwarf.Names.Index.Grammar
public import Silmaril.Dwarf.Names.Defs
public import Silmaril.Dwarf.Info.Schema

/-! # DWARF 4 public sets and DWARF 5 name indexes (§§6.1.1 and 7.19) -/

@[expose] public section
namespace Silmaril.Dwarf.Names.Index
open Wire

def requireThat (ok : Bool) (err : Issue) : Rule Unit :=
  if ok then pure () else .fail err

structure PublicSet where
  format : Format
  unit : Nat
  size : Nat
  symbols : List Symbol
  deriving DecidableEq, Repr

def publicBody (e : Endian) (f : Format) : Rule PublicSet := do
  requireThat ((← .fixed e 2) == 2) (.unsupported "public set version")
  let unit ← .fixed e f.offsetSize
  let size ← .fixed e f.offsetSize
  let symbols ← Rule.series do
    let pos ← .fixed e f.offsetSize
    if pos == 0 then return none
    requireThat (pos < size) (.malformed "public DIE outside CU")
    let name ← .cstring
    return some (Symbol.mk name unit pos)
  return ⟨f, unit, size, symbols⟩

/-- Both .debug_pubnames and .debug_pubtypes use version 2 headers. -/
def readPublic (e : Endian) : Parser PublicSet := (framed e (publicBody e)).parser

end Silmaril.Dwarf.Names.Index
end
