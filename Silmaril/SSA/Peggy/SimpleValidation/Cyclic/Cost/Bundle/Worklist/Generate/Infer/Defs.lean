module

public import Silmaril.SSA.Peggy.SimpleValidation.Cyclic.Cost.Bundle.Worklist.Generate.Multi.Defs

/-! # Layouts from a checked primitive loop update and return slice -/

@[expose] public section

namespace Silmaril.SSA.Peggy.SimpleValidation.Cyclic.Cost.Bundle.Worklist.Generate.Infer

open PEG
open PEG.Simple.Revert.While
open PEG.Simple.Revert.While.Region (Schedule)
open PEG.Reindex.Automatic (refIds)
open EPEG (Classes)
open EPEG.Saturation
open EPEG.Saturation.Extension
open RVSDG (Tuple)

universe u v w

variable {Data : Type u} {P : InstructionSet.{u,v} Data}
variable {params rest : List (Ty Data)} {result : Ty Data} {n : Nat}
variable {g : Graph P params (result :: rest) n 1}

/-- Read exactly the primitive binding rows of a checked schedule. -/
def scheduledRows {graph : Graph P params [result] n 1} :
    {outs : List (Ty Data)} → {roots : Tuple (Ref graph.sort) outs} →
    {vars : List (Ty Data)} → {scope : Tuple (Ref graph.sort) vars} →
    Schedule graph false roots scope → List (Fin n)
  | _, _, _, _, .done _ => []
  | _, _, _, _, .bind i _ _ _ _ _ tail => i :: scheduledRows tail

/-- Keep each source address just once in the ordered return, loop
boundary and checked guard/update schedules, in first-occurrence order. -/
def sharedRows (cert : Region.Bundle.Certificate g) : List (Fin n) :=
  let d := cert.scalar.descriptor
  (refIds g.roots ++ [d.pass.id, d.negated.id, d.guard.id] ++
    refIds d.initial ++ refIds d.theta ++ refIds d.next ++
    scheduledRows cert.scalar.guard ++ scheduledRows cert.scalar.update).eraseDups

def shared (g : Graph P params (result :: rest) n 1) (rows : List (Fin n)) : Multi.Layout g :=
  ⟨rows.length, rows.get, []⟩

/-- A typed source operand position, before translating row addresses. -/
abbrev Use (g : Graph P params (result :: rest) n 1) :=
  (row : Fin n) × Fin (g.node row).inputs.length

def uses (g : Graph P params (result :: rest) n 1)
    (body : List (Fin n)) (leaf : Fin n) : List (Use g) :=
  body.flatMap fun row =>
    let node := g.node row
    (List.finRange node.inputs.length).filterMap fun slot =>
      if (node.arg slot).id = leaf then some ⟨row, slot⟩ else none

def primitive (g : Graph P params (result :: rest) n 1) (producer : Fin n) : Bool :=
  match (g.node producer).label with
  | .op _ => true
  | _ => false

/-- Use the second update occurrence in schedule and operand order. -/
def copySite (g : Graph P params (result :: rest) n 1) (body : List (Fin n))
    (leaf : Fin n) : Option (Use g) :=
  if primitive g leaf then (uses g body leaf)[1]? else none

/-- Append one representative and translate a source operand position
to the first retained address of its consumer. -/
def duplicateAt (g : Graph P params (result :: rest) n 1)
    (rows : List (Fin n)) (leaf : Fin n) (site : Use g) : Option (Multi.Layout g) :=
  let base := shared g (rows ++ [leaf])
  (List.finRange base.size).findSome? fun i =>
    if same : base.rep i = site.1 then
      some { base with vary := [⟨i, same.symm ▸ site.2⟩] }
    else none

variable [DecidableEq Data]

/-- Check each ordered dependency against the scope before the producer's
update binding and against the actual default binding in the copied layout.
An equal-class representative at another source address cannot stand in for
the original dependency in this check. -/
def dependenciesReady (classes : Classes n) (layout : Multi.Layout g)
    (prior : List (Fin n)) (producer : Fin n) : Bool :=
  let node := g.node producer
  (List.finRange node.inputs.length).all fun slot =>
    let required := node.arg slot
    prior.contains required.id &&
      ((bindFirst classes layout.skeleton required).map fun r => layout.rep r.id) == some required.id

/-- Check a single-copy shape before the wiring enumerator sees it. The
varied consumer is distinct from the producer, so both producer instances
use default bindings for all their operands. -/
def copyAt (classes : Classes n) (rows prior : List (Fin n)) (producer : Fin n) (site : Use g) :
    Option (Multi.Layout g) :=
  (duplicateAt g rows producer site).bind fun layout =>
    if site.1 ≠ producer ∧ dependenciesReady classes layout prior producer = true then
      some layout
    else none

def fromSlice (g : Graph P params (result :: rest) n 1) (classes : Classes n)
    (rows carried body : List (Fin n)) : List (Multi.Layout g) :=
  shared g rows :: body.filterMap fun producer =>
    (copySite g body producer).bind
      (copyAt classes rows (carried ++ body.takeWhile (· != producer)) producer)

variable [∀ ins out, DecidableEq (P ins out)]

/-- Check the ordered primitive-loop boundary first, then infer layouts
from its actual schedules. Failure of the seed check yields an empty pool. -/
def layouts (g : Graph P params (result :: rest) n 1) (classes : Classes n) : List (Multi.Layout g) :=
  match Region.Bundle.extract (Reindex.Automatic.cacheRows g) with
  | none => []
  | some cert => fromSlice g classes (sharedRows cert) (refIds cert.scalar.descriptor.theta)
      (scheduledRows cert.scalar.update)

variable {Action : Type w} {fuel : Nat}
variable {source : Output P params (result :: rest) 1}
variable {driver : Extension.Worklist.Driver (Output P params (result :: rest) 1) Action}

def select (receipt : CheckedReplay driver fuel source)
    (cost : Candidate receipt.endpoint.2.graph → Nat) :
    Option (Bundle.Accepted receipt.endpoint.2.graph receipt.endpoint.2.classes) :=
  Multi.select receipt cost (layouts receipt.endpoint.2.graph receipt.endpoint.2.classes)

end Silmaril.SSA.Peggy.SimpleValidation.Cyclic.Cost.Bundle.Worklist.Generate.Infer
