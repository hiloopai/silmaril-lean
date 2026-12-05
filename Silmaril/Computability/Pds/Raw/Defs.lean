module

public import Silmaril.Computability.Pds.Integrate.Thms
public import Silmaril.Computability.Pds.Store.Defs
public import Silmaril.Computability.Pds.Checker.Defs

/-!
# Raw query packing

This module is the typed boundary between the bit encoding and the prepared store machine.
`rawQuery` uses the bit-pair decoder followed by the query decoder, so a bit string is accepted
only when it decodes completely. `rawFrame` then applies the checker validity predicate and
serializes every decoded region with the same encoders used by `Store.queryFrame`.

The finite-stack implementation that performs these moves in the `wProgram` machine is a
separate continuation task. Keeping this boundary typed makes that task consume one parser and
one frame specification instead of reimplementing field routing.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Raw

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Checker
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Store

/-- Decode a complete Boolean encoding into the query it denotes. -/
def rawQuery (bs : List Bool) : Option Query :=
  (bitsToken bs).bind decQuery

/-- The regions consumed by the prepared query machine, derived from one decoded query. -/
def preparedRegions (q : Query) (trailer : List WSym) : List WSym :=
  queryFrame q.states q.system q.automaton q.letters q.queryState q.stack trailer

/-- Decode, validate, and pack a raw bit string for the prepared query machine. -/
def rawFrame (bs : List Bool) (trailer : List WSym) : Option (List WSym) :=
  match rawQuery bs with
  | some q => if valid q then some (preparedRegions q trailer) else none
  | none => none

end Silmaril.Computability.Pds.Raw

end
