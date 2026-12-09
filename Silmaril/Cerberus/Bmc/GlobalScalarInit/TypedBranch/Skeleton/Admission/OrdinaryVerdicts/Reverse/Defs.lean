module

public import Silmaril.Cerberus.Bmc.Cat.Closure.Rank.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Transport.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse

open Cat
open ExactRf.Semantics (Value)
open GuardBinding.Semantics.Decision (wireName)

/-- A source-driven local interpretation, deliberately not an admitted table
or a total model of the installed solver. -/
structure Extension where
  active : V → Bool
  read : V → Bool
  inverse : V → V
  loc : Matrix Branch.Rows
  ordinary : String → Option (Matrix Branch.Rows)
  po : Matrix Branch.Rows
  asw : Matrix Branch.Rows
  hbExport : Matrix Branch.Rows
  threadLabel : V → Int
  noThinAirClock : V → Int
  /-- Supplied separately by a source CO-clock interpretation, never by the readout. -/
  coClock : V → Option Int := fun _ => none

/-- Two source partition labels. Only equality of labels is used in the
race slice; these are not observations of the solver's numeric TIDs. -/
def threadLabel (initial : Bool) : Int := if initial then -1 else 0

/-- Neither the term table nor an observed clock/relation cell is an input.
`inverse` is the source witness's selector, not the installed selector. -/
def build {n : Nat} (η : Env n) (e : V ≃ Fin n) (inverse : Fin n → Fin n) : Option Extension := do
  let bs ← (Cached.evalBindings η RC11.program).toOption
  let sb ← bs.lookup (.ordinary "sb")
  if !emptyScFence η then none else
  let step : Matrix n := fun a b => sb a b || η.rel .rf a b
  let rank := (step.guard η.active).predecessorRank
  return {
    active := fun a => η.active (e a)
    read := fun a => η.set .r (e a)
    inverse := fun a => e.symm (inverse (e a))
    loc := fun a b => η.rel .loc (e a) (e b)
    ordinary := fun key => (bs.lookup (.ordinary key)).map (fun m a b => m (e a) (e b))
    po := fun a b => η.rel .po (e a) (e b)
    asw := fun a b => η.rel .asw (e a) (e b)
    hbExport := fun a b => ((bs.lookup .hb).getD (fun _ _ => false)) (e a) (e b)
    threadLabel := fun a => threadLabel (η.set .i (e a))
    noThinAirClock := fun a => rank (e a) }

def bindingNames : List (String × String) :=
  [("hb!177","hb"), ("eco!174","eco"), ("sb!183","sb"), ("fr!175","fr"), ("mo!176","mo"),
    ("fhb!173","fhb"), ("hbf!172","hbf"), ("scb!170","scb"), ("sb_neq_loc!171","sb_neq_loc"),
    ("sw!178","sw"), ("sw_prime!179","sw_prime"), ("rs!180","rs"),
    ("rs_prime!181","rs_prime"), ("rfstar!182","rfstar"),
    ("race!165","race"), ("conflict!166","conflict")]

def eventOf (i : Nat) : Option V := if h : i < Branch.Rows then some ⟨i,h⟩ else none

def sortIs : MemoryAssertions.AstSort → MemoryAssertions.AstSort → Bool
  | .bool,.bool | .int,.int => true
  | .datatype a,.datatype b => a == b
  | _,_ => false

/-- Only ordinary-fragment leaves are interpreted. The three PSC helper
cells are false for this SC cut; their actual defining roots are still tested.
An unused SC clock is given a total value, not imported from the model. -/
def algebra (x : Extension) : PointerSupport.Semantics.Algebra Value := fun op nm s args =>
  match op,args with
  | "uninterpreted", [.event i] => do
    let a ← eventOf i
    if nm == wireName "guard!162" && sortIs s .bool then return .bool (x.active a)
    else if nm == wireName "etype!161" && sortIs s ExactRf.eventType then
      return .eventType (if x.read a then .load else .store)
    else if nm == wireName "rf_inv!155" && sortIs s ExactRf.event then return .event (x.inverse a).val
    else if nm == wireName "sb_rf!184" && sortIs s .int then return .int (x.noThinAirClock a)
    else if nm == wireName "sc!185" && sortIs s .int then return .int 0
    else if nm == wireName "co_clk!153" && sortIs s .int then .int <$> x.coClock a
    else if nm == wireName "tid!163" && sortIs s .int then return .int (x.threadLabel a)
    else none
  | "uninterpreted", [.event i,.event j] => do
    if !sortIs s .bool then none else
    let a ← eventOf i
    let b ← eventOf j
    if ["psc!167","psc_base!169","psc_f!168"].any (fun k => wireName k == nm) then return .bool false
    else match bindingNames.find? (fun (symbol,_) => wireName symbol == nm) with
      | some (_,key) =>
        let m ← x.ordinary key
        return .bool (m a b)
      | none =>
        if nm == wireName "same_loc!154" then return .bool (x.loc a b)
        else if nm == wireName "po!152" then return .bool (x.po a b)
        else if nm == wireName "asw!151" then return .bool (x.asw a b)
        else if nm == wireName "hb!145" then return .bool (x.hbExport a b)
        else none
  | "uninterpreted", _ => none
  | "constructor", [] =>
    if sortIs s ExactRf.event then .event <$> PointerSupport.Semantics.eventId nm
    else if !sortIs s ExactRf.eventType then none
    else if nm == wireName "Load" then some (.eventType .load)
    else if nm == wireName "Store" then some (.eventType .store)
    else if nm == wireName "RMW" then some (.eventType .rmw)
    else none
  | "false", [] => if sortIs s .bool then some (.bool false) else none
  | "true", [] => if sortIs s .bool then some (.bool true) else none
  | "lt", [.int a,.int b] => if sortIs s .bool then some (.bool (decide (a < b))) else none
  | "gt", [.int a,.int b] => if sortIs s .bool then some (.bool (decide (b < a))) else none
  | "not", [.bool a] => if sortIs s .bool then some (.bool !a) else none
  | "implies", [.bool a,.bool b] => if sortIs s .bool then some (.bool (!a || b)) else none
  | "eq", [a,b] =>
    match a,b with
    | .bool _,.bool _ | .int _,.int _ | .event _,.event _ | .eventType _,.eventType _ =>
      if sortIs s .bool then some (.bool (decide (a = b))) else none
    | _,_ => none
  | "and", xs => if sortIs s .bool then (fun bs => Value.bool (bs.all id)) <$> xs.mapM Value.asBool else none
  | "or", xs => if sortIs s .bool then (fun bs => Value.bool (bs.any id)) <$> xs.mapM Value.asBool else none
  | _,_ => none

abbrev Root := CatSource.Entry

def roots (c : CatSource.Capture) : List Root := c.entries.filter (fun x => families.contains x.key)

def shape (c : CatSource.Capture) (r : Root) : Bool :=
  (template c r.key r.fromAid r.toAid).any (ExactRf.matchesTree c.rf.ast 56 r.term)

def expected : List (String × Nat × Nat) :=
  let ids := List.range Branch.Rows
  (diagonals.flatMap fun k => ids.map fun a => (k,a,a)) ++
    ((equations ++ orders).flatMap fun k => ids.flatMap fun a => ids.map fun b => (k,a,b))

def coverage (c : CatSource.Capture) : Bool := ((roots c).map CatSource.Entry.ends).isPerm expected

def indexed (c : CatSource.Capture) (en : Enumerator.Capture) : Bool :=
  MemoryAssertions.tablesOk c.rf.ast && Enumerator.check en && Enumerator.agreesCat en c &&
  coverage c && (roots c).all fun r =>
    r.slots.isSome && shape c r

/-- Composition uses already-matched root templates and the source algebra
on their actual referenced leaves. This needs no solver invocation or sidecar
Boolean/clock observations. -/
def proveTemplates (c : CatSource.Capture) (x : Extension) : Bool :=
  (roots c).all fun r => (template c r.key r.fromAid r.toAid).any fun tree =>
    ExactRf.Semantics.evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)

def Holds (c : CatSource.Capture) (x : Extension) : Prop :=
  ∀ r ∈ roots c, ExactRf.Semantics.evalWith (algebra x) c.rf.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse
