module

import Batteries.Data.Except
import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Thms
meta import Batteries.Data.Except
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Defs

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning

open Silmaril.Relational Silmaril.Formats.Arrow
open Footer.Statistics.Int32 (Bounds)

private def fixture : Bytes :=
  ⟨include_bytes "../../../../../../data/parquet-int32-row-group-pruning/nullable.parquet"⟩

private def annotated : Bytes :=
  ⟨include_bytes "../../../../../../data/parquet-footer-column-order/two-leaves.parquet"⟩

private def schema : Scan.Schema String Unit :=
  ⟨2, fun i => (if i.val = 0 then "payload" else "number", ())⟩

private def onlyPayload (s : Scan.Schema String Unit) : Scan.Projection s :=
  if h : 0 < s.width then Scan.Projection.ofArray #[⟨0, h⟩] else Scan.Projection.id s

private def less : Query := ⟨1, .lt, 0⟩
private def equal : Query := ⟨1, .eq, -8⟩
private def greater : Query := ⟨1, .gt, 0⟩

private def replace (bytes : Bytes) (start stop : Nat) (withBytes : List UInt8) : Bytes :=
  (Footer.fileBytes bytes 0 start).append
    ((Bytes.ofList withBytes).append (Footer.fileBytes bytes stop bytes.length))

-- Offsets in the pinned PyArrow fixture are checked by the interoperability oracle.
private def replaceFooter (start stop : Nat) (withBytes : List UInt8) : Bytes :=
  let footerEnd := fixture.length - 8
  let body := replace (Footer.fileBytes fixture 0 footerEnd) start stop withBytes
  body.append (Bytes.ofList (KBytes.unpack 4 (body.length - 482) ++ [80, 65, 82, 49]))

private def missingMin := replaceFooter 664 672 []
private def shortMin := replaceFooter 665 670 [3, 7, 0, 0]
private def missingNullCount := replaceFooter 656 659 [0x38]
private def inverted := replace fixture 666 667 [12]
private def invalidNullCount := replace fixture 657 658 [8]
private def inexact := replace fixture 670 671 [0x12]
private def missingOrder := replaceFooter 1232 1240 []
private def lateError := replace fixture 352 353 [0]
private def damagedRejected := replace fixture 4 5 [0]

private def bounds (bytes : Bytes) (column : Nat := 1) : Option (Array (Option Bounds)) :=
  (Snapshot.check (Failure := Unit) {} bytes).toOption.map fun snapshot =>
    Footer.Statistics.Int32.read {} snapshot column

private def remainingBounds : Array (Option Bounds) :=
  #[none, some ⟨-8, -3⟩, none, some ⟨-4, 0⟩]

#guard bounds fixture = some (remainingBounds.set! 0 (some ⟨7, 11⟩))
#guard bounds missingNullCount = bounds fixture
#guard bounds fixture 0 = some #[some ⟨100, 102⟩, some ⟨11, 13⟩, some ⟨21, 23⟩, some ⟨31, 33⟩]
#guard bounds fixture 2 = some #[]
#guard bounds annotated = some #[]
#guard bounds missingOrder = some #[]
#guard [missingMin, shortMin, inverted, invalidNullCount, inexact].all
  (fun bytes => bounds bytes == some remainingBounds)

private abbrev ReadError := Snapshot.Error (Error Unit)

private structure Observed where
  batchSizes : List Nat
  names : List String
  rows : List (List (Option Int32))
  termination : Events.Termination ReadError
  deriving DecidableEq

private def observe (events : Events.EventStream String Cell ReadError) :
    Except ReadError Observed :=
  events.map fun ⟨s, trace⟩ =>
    ⟨trace.batches.map (·.rowCount), List.ofFn (fun i => (s.kind i).1), trace.rows.map List.ofFn,
      trace.termination⟩

private def run (query : Query) (bytes : Bytes) :=
  observe (query.readAllPruned {} schema bytes onlyPayload)

private def unpruned (query : Query) (bytes : Bytes) :=
  observe ((FlatInt32.readAll {} schema bytes).scan onlyPayload query.predicate)

private def payloadRows (values : List Int32) : List (List (Option Int32)) :=
  values.map fun value => [some value]

#guard unpruned less fixture = .ok ⟨[0, 2, 0, 2], ["payload"], payloadRows [11, 13, 31, 31], .eos⟩
#guard run less fixture = .ok ⟨[2, 0, 2], ["payload"], payloadRows [11, 13, 31, 31], .eos⟩
#guard run less missingNullCount = run less fixture
#guard run equal fixture = .ok ⟨[1, 0], ["payload"], payloadRows [11], .eos⟩
#guard run greater fixture = .ok ⟨[3, 0], ["payload"], payloadRows [100, 101, 102], .eos⟩
#guard [missingMin, shortMin, inverted, invalidNullCount, inexact, missingOrder].all
  (fun bytes => decide (run less bytes = unpruned less fixture))
#guard observe (less.readAllPruned {} schema fixture (fun _ => Scan.Projection.ofArray #[])) =
  .ok ⟨[2, 0, 2], [], [[], [], [], []], .eos⟩
#guard run less (Bytes.ofList []) = unpruned less (Bytes.ofList [])

private def failureAtThree : Events.Termination ReadError :=
  .readError (.decode 3 (.profile (.page (.header (.missingField 1)))))

#guard unpruned less lateError = .ok ⟨[0, 2, 0], ["payload"], payloadRows [11, 13], failureAtThree⟩
#guard run less lateError = .ok ⟨[2, 0], ["payload"], payloadRows [11, 13], failureAtThree⟩

-- A damaged group with excluding bounds falls outside the successful-read premise.
#guard unpruned less damagedRejected = .ok ⟨[], ["payload"], [],
  .readError (.decode 0 (.profile (.page (.header (.missingField 1)))))⟩
#guard run less damagedRejected = run less fixture
#guard run less (replace missingMin 4 5 [0]) = unpruned less damagedRejected

#print axioms Reader.scan_readAll_filterGroups
#print axioms Query.predicate_rejected
#print axioms Query.scanPruned_equivalent
#print axioms Query.readAllPruned_equivalent

end Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning
