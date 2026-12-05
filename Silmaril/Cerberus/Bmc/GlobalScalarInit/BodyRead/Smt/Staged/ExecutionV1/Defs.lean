module

public import Lean.Data.Json.FromToJson.Basic
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.Defs
public import Silmaril.Cerberus.Bmc.GenericExtraction.Cached.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.ExecutionV1

open Lean Preexec PreexecCat Cat GenericExtraction Silmaril.Logic.Smt

structure Row where
  id : Nat
  thread : Int
  kind : String
  address : Int
  value : Option Int
  deriving DecidableEq, Repr

structure Capture where
  actions : List Row
  po : Edges
  asw : Edges
  rf : Edges
  co : Edges
  sameLoc : Edges
  raceFree : Bool
  result : Int
  deriving Repr

private def require (p : Bool) (message : String) : Except String Unit :=
  if p then .ok () else .error message

private def row (j : Json) : Except String Row := do
  require ((← j.getObj?).size == 5) "unexpected row fields"
  let id ← (← j.getObjVal? "id").getNat?
  let thread ← (← j.getObjVal? "thread").getInt?
  let kind ← (← j.getObjVal? "kind").getStr?
  let address ← (← j.getObjVal? "address").getInt?
  let value ← fromJson? (← j.getObjVal? "value")
  return ⟨id, thread, kind, address, value⟩

private def edges (j : Json) (field : String) : Except String Edges := do
  (← (← j.getObjVal? field).getArr?).toList.mapM fun e => do
    let #[a, b] ← e.getArr? | .error "expected edge endpoints"
    return (← a.getNat?, ← b.getNat?)

/-- Accept one record, not a projection of an enumeration with several records. -/
def decode (s : String) : Except String Capture := do
  require (s.utf8ByteSize ≤ 4096) "execution capture too large"
  let j ← Json.parse s
  require (j.compress ++ "\n" == s) "noncanonical execution JSON"
  require ((← j.getObj?).size == 10) "unexpected execution fields"
  require ((← (← j.getObjVal? "version").getNat?) == 1) "execution version"
  require ((← (← j.getObjVal? "commit").getStr?) == "b3e11ea334e95359907d4abf9194f0e7fedc6c6a") "execution pin"
  let rows ← (← (← j.getObjVal? "actions").getArr?).toList.mapM row
  return ⟨rows, ← edges j "po", ← edges j "asw", ← edges j "rf", ← edges j "co", ← edges j "sameLoc",
    ← fromJson? (← j.getObjVal? "raceFree"), ← (← j.getObjVal? "result").getInt?⟩

private def exactSet {α : Type} [BEq α] (xs ys : List α) : Bool :=
  xs.length == xs.eraseDups.length && ys.length == ys.eraseDups.length &&
    xs.all ys.contains && ys.all xs.contains

/-- Bijection on the active initial-inclusive report carrier, plus a separate
renaming of ordinary thread IDs. Address numbers are never identified across runtimes. -/
structure Renaming where
  events : List (Nat × Nat)
  threads : List (Nat × Nat)

private def renameEdges (r : Renaming) (es : Edges) : Except String Edges :=
  es.mapM fun (a,b) => do
    let some a := r.events.lookup a | .error "unknown edge source"
    let some b := r.events.lookup b | .error "unknown edge target"
    return (a,b)

private def restrict (ids : List Nat) (es : Edges) : Edges :=
  es.filter fun (a,b) => ids.contains a && ids.contains b

/-- Compare the active extraction domain of any admitted NA integer candidate.
The payloads and local address indices are supplied by its producer. -/
def compareExtraction {σ : Type} (pre : Preexecution σ) (v : σ)
    (cand : ConcreteRC11.Candidate (ids pre).length) (base : Vertex pre → SameLoc.Address)
    (payload : CoreVariadic.ScalarValues (ids pre).length) (up : Capture) (r : Renaming)
    (result : Int) : Except String Unit := do
    require ((ids pre).eraseDups.length == (ids pre).length) "duplicate carrier ID"
    let is := List.finRange (ids pre).length
    let .ok (.execution view) := GenericExtraction.Cached.extract pre v cand false
      | .error "candidate did not extract"
    require (exactSet (r.events.map Prod.fst) (up.actions.map Row.id) &&
      exactSet (r.events.map Prod.snd) view.blocking.guardTrue) "event bijection"
    let ordinary := up.actions.filter fun a => a.thread != -1
    require (ordinary.all (fun a => a.thread ≥ 0) &&
      exactSet (r.threads.map Prod.fst) ((ordinary.map fun a => a.thread.toNat).eraseDups) &&
      exactSet (r.threads.map Prod.snd) view.preexec.threads) "thread bijection"
    let checkedRows ← up.actions.mapM fun a => do
      let some id := r.events.lookup a.id | .error "unknown action"
      let some i := is.find? fun i => actionId pre i == id | .error "unknown carrier row"
      let e := cand.event i
      let (kind, value) ← match e.form with
        | .store .na => pure ("store-na", payload.storePayload i)
        | .load .na => pure ("load-na", payload.readResult i)
        | _ => .error "not an NA load/store"
      let tid ← match e.thread with
        | .initial => pure (-1 : Int)
        | .ordinary t =>
          let some (t', _) := r.threads.find? fun (_,v) => v == t | .error "unknown thread"
          pure (Int.ofNat t')
      require (a.kind == kind && a.thread == tid && a.value == value) "action kind, thread or payload"
      return (a, id, base i)
    for (a, _, x) in checkedRows do
      for (b, _, y) in checkedRows do
        require ((a.address == b.address) == (x == y)) "address partition"
    let po ← renameEdges r up.po
    let asw ← renameEdges r up.asw
    let rf ← renameEdges r up.rf
    let co ← renameEdges r up.co
    let sameLoc ← renameEdges r up.sameLoc
    let active := is.filter fun i => view.blocking.guardTrue.contains (actionId pre i)
    let leanLoc := active.flatMap fun i => active.filterMap fun j =>
      if cand.sameLoc i j then some (actionId pre i, actionId pre j) else none
    require (exactSet sameLoc leanLoc) "same_loc"
    let vis := view.preexec.actions.map ActionView.id
    require (exactSet vis (checkedRows.filterMap fun (a, id, _) => if a.thread == -1 then none else some id))
      "visible action set"
    require (exactSet po (blockingRelation pre v cand false .po) && exactSet (restrict vis po) view.preexec.sb) "po / sb"
    require (exactSet asw (blockingRelation pre v cand false .asw) && exactSet (restrict vis asw) view.preexec.asw) "asw"
    require (exactSet rf view.blocking.rfTrue && exactSet (restrict vis rf) view.witness.rf) "rf"
    require (exactSet co view.blocking.coTrue && exactSet (restrict vis co) view.witness.mo) "co / mo"
    require (up.raceFree && view.raceFree) "not race-free"
    require (up.result == result) "upstream return mismatch"

variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Core.Dynamics.Env}
  {p : Prepared file conversion fn o ambient} {thread : Nat}

set_option maxHeartbeats 2000000 in
/-- Compare observations extracted from the same satisfying staged model.
`result` is the expected source return, not another SMT output. -/
def compareGraph (g : Profile p thread) (c : Compiled g) (m : Model) (_ : (script g c).Holds m)
    (up : Capture) (r : Renaming) (result : Int) : Except String Unit := do
  let pre := p.preexec thread
  let is := List.finRange (ids pre).length
  let checkRange := fun (i : Fin (ids pre).length) =>
    let z := WitnessSmt.readInt m (WitnessSmt.name i.val)
    decide (0 ≤ z ∧ z < (ids pre).length)
  if h : is.all checkRange = true then
    let hr : @WitnessSmt.InRange (ids pre).length m := fun i =>
      of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
    let w := WitnessSmt.decode m hr
    let z := WitnessSmt.readInt m readName
    compareExtraction pre () (g.candidate w z) (fun i => (span p thread i).base) (values p thread z) up r result
    require (z == result) "operational return or staged read mismatch"
  else .error "witness range"

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.ExecutionV1
