module

public import Silmaril.Computability.Pds.Raw.ReaderThms
public import Silmaril.Computability.Pds.Integrate.Examples

set_option maxRecDepth 20000

@[expose] public section

namespace Silmaril.Computability.Pds.Raw.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Integrate.Examples
open Silmaril.Computability.Pds.Raw
open Silmaril.Computability.Pds.Stage

def stateRecordBits : List Bool := tokensBits (encListWith encState q1.states)

def stateTrailerBits : List Bool :=
  tokensBits (encListWith encNat q1.letters) ++
    tokensBits (encListWith encRule q1.rules) ++
    tokensBits (encListWith encEdge q1.edges) ++
    tokensBits (encListWith encState q1.final) ++
    tokensBits (encState q1.queryState) ++
    tokensBits (encListWith encNat q1.stack)

def rawProbe (bs : List Bool) : Option (Nat × St) :=
  (List.range 500).findSome? fun k =>
    match runSteps rawProgram k
      (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr) with
    | none => none
    | some c => if c.l = none then some (k, c.var) else none

example : rawProbe (tokensBits (encQuery q1)) = some (98, St.start) := by decide

example : rawProbe ((tokensBits (encQuery q1)).take 70) = some (88, St.reject) := by decide

example : fQStates.spec (stateRecordBits ++ stateTrailerBits) =
    some (q1.states, stateTrailerBits) := by decide

example : ((runSteps rawProgram (fQStates.cost q1.states)
    (cfg .start (QLbl.lst ListSite.states LPos.l1)
      (stateRecordBits ++ stateTrailerBits) [] noCtr)).map fun c =>
      (c.l, c.stk Stk.inp == stateTrailerBits,
        c.stk Stk.out == stateRecordBits.reverse)) =
    some (some (QLbl.lst ListSite.letters LPos.l1), true, true) := by decide

example : ((runSteps rawProgram 98
    (cfg .start (QLbl.lst ListSite.states LPos.l1)
      (tokensBits (encQuery q1)) [] noCtr)).map fun c =>
      (c.stk Stk.inp, c.stk Stk.out == (tokensBits (encQuery q1)).reverse))
    = some ([], true) := by decide

end Silmaril.Computability.Pds.Raw.Examples

end
