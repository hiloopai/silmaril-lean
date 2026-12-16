module

import Silmaril.Dwarf.Names.Folding.Thms
meta import Silmaril.Dwarf.Names.Folding.Defs

open Silmaril.Dwarf.Names.Folding

example : simple 'İ' = 'i' := by decide +kernel
example : simple 'ı' = 'i' := by decide +kernel

#guard fold "AΣςσİıIẞK" == "aσσσiiißk"
#guard fold "ßﬀ" == "ßﬀ"  -- full folding would expand these
#guard fold "𐐀" == "𐐨"
#guard simple (Char.ofNat 0x1c90) == Char.ofNat 0x1c90  -- added after Unicode 9
#guard hash? [] == some 5381
#guard hash? "Σ".toUTF8.data.toList == some 0x598577
#guard hash? "σ".toUTF8.data.toList == some 0x598577
#guard hash? [65, 0, 66] == none
#guard hash? [0xc0, 0x80] == none
#guard hash? [0xed, 0xa0, 0x80] == none
#guard hash? [0xc2] == none
#guard hash? [0xf4, 0x90, 0x80, 0x80] == none
