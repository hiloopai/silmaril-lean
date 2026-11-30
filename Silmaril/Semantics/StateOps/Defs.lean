module

public import Silmaril.Semantics.CallComponent.Defs
public import Silmaril.Semantics.Function.Effects.Defs

/-! A local syntax overlay shared by IRs. An adapter supplies coordinates and
an instruction footprint at each covered site. Contract interpretation belongs
to the execution model. -/

@[expose] public section
namespace Silmaril.Semantics.StateOps

open Function.Effects (Summary Refines)

inductive Direction where
  | read | write
  deriving DecidableEq, Repr

inductive Transfer where
  | call | tail
  deriving DecidableEq, Repr

/-- A declaration key is scoped by its inventory. Offsets and widths are in bytes. -/
structure Access where
  declaration : String
  offset : Nat
  width : Nat
  direction : Direction
  deriving DecidableEq, Repr

structure Layout (Place : Type) where
  size : String → Option Nat
  storage : String → Option Place

structure PlacedAccess (Location : Type) where
  location : Location
  width : Nat
  direction : Direction
  deriving DecidableEq, Repr

structure Footprint (Location : Type) where
  accesses : List (PlacedAccess Location)
  /-- An outgoing operation whose implementation is open at this site. -/
  transfer : Option Transfer
  deriving DecidableEq, Repr

structure Operation (ABI Effect : Type) where
  name : String
  abi : ABI
  effects : List Effect
  contract : String
  capability : String

structure Site (Node ABI Effect : Type) where
  caller : Node
  address : Nat
  callerABI : ABI
  accesses : List Access
  imported : Option (Transfer × Operation ABI Effect)

variable {Node ABI Effect Place Location : Type}

/-- The inventory supplies a port name unique to this origin. One operation
may be imported at several sites. -/
def Site.openPort (site : Site Node ABI Effect) (portName : String) :
    Option (CallComponent.Import Node Nat) :=
  site.imported.map fun _ => ⟨portName, (site.caller, site.address), none⟩

def Access.place (access : Access) (layout : Layout Place)
    (locate : Place → Nat → Location) : Option (PlacedAccess Location) := do
  let size ← layout.size access.declaration
  let base ← layout.storage access.declaration
  if 0 < access.width ∧ access.offset + access.width ≤ size then
    some ⟨locate base access.offset, access.width, access.direction⟩
  else none

def Site.footprint (site : Site Node ABI Effect) (layout : Layout Place)
    (locate : Place → Nat → Location) : Option (Footprint Location) := do
  let accesses ← site.accesses.mapM fun access => access.place layout locate
  return ⟨accesses, site.imported.map Prod.fst⟩

/-- Match the projected accesses and transfer kind at one instruction site.
An unavailable observation leaves the claim unchecked. -/
def Site.check [DecidableEq Location] (site : Site Node ABI Effect) (layout : Layout Place)
    (locate : Place → Nat → Location) (recognize : Node → Nat → Option (Footprint Location)) :
    Option (Footprint Location) := do
  let expected ← site.footprint layout locate
  if recognize site.caller site.address = some expected then some expected else none

/-- Independent obligations whose content is chosen by the model and its
entry state. For example, a sequential adapter may discharge concurrency by
restricting its admitted executions to a single thread. -/
structure Obligations where
  placement : Prop
  aliasing : Prop
  synchronization : Prop
  reentrancy : Prop
  concurrency : Prop
  resolution : Prop
  ownership : Prop
  abi : Prop
  capability : Prop

def Obligations.Hold (o : Obligations) : Prop :=
  o.placement ∧ o.aliasing ∧ o.synchronization ∧ o.reentrancy ∧ o.concurrency ∧
    o.resolution ∧ o.ownership ∧ o.abi ∧ o.capability

/-- An adapter relates executable observations to footprints and interprets
footprints against independent contracts. The observation domain determines
which outcomes are covered. -/
structure Model (Node ABI Effect Place Location State Observation : Type)
    (layout : Layout Place) (locate : Place → Nat → Location)
    (recognize : Node → Nat → Option (Footprint Location)) (site : Site Node ABI Effect) where
  obligations : State → Obligations
  execute : Summary State State Observation
  interpret : Footprint Location → Summary State State Observation
  contract : Summary State State Observation
  recognizeSound : ∀ footprint, recognize site.caller site.address = some footprint →
    Refines (fun before after obs =>
      (obligations before).Hold ∧ execute before after obs) (interpret footprint)
  contractSound : ∀ footprint, site.footprint layout locate = some footprint →
    Refines (fun before after obs =>
      (obligations before).Hold ∧ interpret footprint before after obs) contract

end Silmaril.Semantics.StateOps
