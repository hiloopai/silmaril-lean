module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.InstalledOrder.Thms

/-! Interpret the fields of the seven-Event certificate. This adapter
checks the aid permutation used here and rejects missing applications.
No expected RF edges, sample observation table or CAT verdict as input. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order

open Packet WitnessSmt InstalledOrder

abbrev Rank := Fin 7

def symbol (i : Rank) : Event := #[Event.e0,.e1,.e2,.e3,.e4,.e5,.e6][i.val]

def rank : Event → Rank
  | .e0 => 0 | .e1 => 1 | .e2 => 2 | .e3 => 3 | .e4 => 4 | .e5 => 5 | .e6 => 6

structure Vertex where
  event : ConcreteRC11.Event
  live : Bool
  clock : Int
  source : Rank
  payload : Loaded Int

structure Edge where
  po : Bool
  asw : Bool
  loc : Bool
  sb : Bool
  sw : Bool
  hb : Bool
  mo : Bool
  fr : Bool
  eco : Bool

structure View where
  row : Rank → Vertex
  edge : Rank → Rank → Edge

def vertex (fs : Table) (c : Extension) (i : Rank) : Option Vertex := do
  let e := ev (symbol i)
  let get := fun ty name => value fs c ty (un name e)
  guard ((← get .int "aid!164") == Int.ofNat i.val && (← get .order "memord!160") == 0)
  let tid ← get .int "tid!163"
  guard (tid == -1 || tid == 0)
  let (form,op) ← match ← get .kind "etype!161" with
    | .load => some (ConcreteRC11.Form.load .na,"rval!157")
    | .store => some (ConcreteRC11.Form.store .na,"wval!156")
    | _ => none
  let .base (.integer v) ← get .payload op | none
  return ⟨⟨if tid == -1 then .initial else .ordinary 0,form⟩,← get .bool "guard!162",
    ← get .int "co_clk!153",rank (← get .event "rf_inv!155"),v⟩

def edge (fs : Table) (c : Extension) (i j : Rank) : Option Edge := do
  let rel := fun name => value fs c .bool (bin name (ev (symbol i)) (ev (symbol j)))
  return ⟨← rel "po!152",← rel "asw!151",← rel "same_loc!154",← rel "sb!183",
    ← rel "sw!178",← rel "hb!177",← rel "mo!176",← rel "fr!175",← rel "eco!174"⟩

def project (fs : Table) (c : Extension) : Option View :=
  if h : ∀ i, (vertex fs c i).isSome = true ∧ ∀ j, (edge fs c i j).isSome = true then
    some ⟨fun i => (vertex fs c i).get (h i).1,fun i j => (edge fs c i j).get ((h i).2 j)⟩
  else none

/-- Base integer specialization. Indexing a base payload returns the
whole scalar. The equality check is on Loaded, including specifiedness. -/
def View.fixed (v : View) : Fixed 7 where
  event i := (v.row i).event
  active i := (v.row i).live
  sameLoc i j := (v.edge i j).loc
  structural r i j := match r with
    | .po => (v.edge i j).po
    | .asw => (v.edge i j).asw
    | _ => false
  value := {
    wholeWriteUnspecified := fun i => !(v.row i).payload.spec
    indexedWriteUnspecified := fun _ i => !(v.row i).payload.spec
    readSpecified := fun i => (v.row i).payload.spec
    integerRange := fun i =>
      let n := (v.row i).payload.payload 0
      some (decide (-2147483648 ≤ n ∧ n ≤ 2147483647))
    readEqIndexed := fun i j => decide ((v.row i).payload = (v.row j).payload) }

def View.choices (v : View) : Choices 7 :=
  ⟨fun i => (v.row i).source,fun i => (v.row i).clock⟩

def View.layers (v : View) : Layers 7 :=
  ⟨fun i j => (v.edge i j).sb,fun i j => (v.edge i j).sw,fun i j => (v.edge i j).hb,
   fun i j => (v.edge i j).mo,fun i j => (v.edge i j).fr,fun i j => (v.edge i j).eco⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order
