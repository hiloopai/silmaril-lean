module

public import Silmaril.Automata.Cellular.Elementary.Defs

@[expose] public section

namespace Silmaril.Automata.Cellular.Elementary.Rule110

/-- A nonempty finite word, in increasing site order. -/
structure PeriodicWord where
  cells : List Bool
  nonempty : 0 < cells.length

/-- Repeat the word on ℤ, with its first cell at `origin`. Reduce the signed
offset modulo the positive period before converting the residue to a list index. -/
def PeriodicWord.repeatFrom (word : PeriodicWord) (origin : Int) : Config := fun site =>
  word.cells[((site - origin) % (word.cells.length : Int)).toNat]'(by
    exact (Int.toNat_lt' word.nonempty).2 (Int.emod_lt_of_pos _ (Int.ofNat_lt.2 word.nonempty)))

/-- Two independently periodic tails and a finite, possibly empty core. -/
structure InitialRow where
  coreStart : Int
  leftTail : PeriodicWord
  core : List Bool
  rightTail : PeriodicWord

/-- The first site in the right tail. -/
def InitialRow.rightStart (row : InitialRow) : Int := row.coreStart + (row.core.length : Int)

/-- The preceding copy of the left word ends just before `coreStart`. The first
copy of the right word starts at `rightStart`. -/
def InitialRow.toConfig (row : InitialRow) : Config := fun site =>
  if hleft : site < row.coreStart then row.leftTail.repeatFrom row.coreStart site
  else if hright : site < row.rightStart then
    row.core[(site - row.coreStart).toNat]'(by
      simp only [rightStart] at hright
      omega)
  else row.rightTail.repeatFrom row.rightStart site

/-- One phase of the standard pure ether, written as `00010011011111`. -/
def etherWord : PeriodicWord :=
  ⟨[false, false, false, true, false, false, true, true, false, true, true, true, true, true],
    by decide⟩

/-- The pure ether on the whole integer line. -/
def ether : Config := etherWord.repeatFrom 0

end Silmaril.Automata.Cellular.Elementary.Rule110
