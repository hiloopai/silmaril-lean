module

public import Silmaril.Computability.Pds.Raw.Thms
public import Silmaril.Computability.Pds.Integrate.Examples

set_option maxRecDepth 20000

@[expose] public section

namespace Silmaril.Computability.Pds.Raw.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Checker
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Integrate.Examples
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Raw
open Silmaril.Computability.Pds.Store

def trailer : List WSym := [.hmark, .tok Tok.s]

def qValid : Query := { q1 with rules := [⟨0, 0, [⟨0, [0]⟩]⟩] }

example : valid qValid = true := by decide

example : rawFrame (tokensBits (encQuery qValid)) trailer =
    some (queryFrame qValid.states qValid.system qValid.automaton qValid.letters qValid.queryState
      qValid.stack trailer) := by
  exact rawFrame_encQuery (by decide)

example : rawFrame (tokensBits (encQuery qValid) ++ [false]) trailer = none := by
  decide

example : rawFrame (tokensBits (encQuery qValid) ++ [false, true]) trailer = none := by
  decide

example : rawFrame (tokensBits (encQuery q2)) trailer = none := by
  decide

example : rawFrame ((tokensBits (encQuery qValid)).take 70) trailer = none := by
  decide

end Silmaril.Computability.Pds.Raw.Examples

end
