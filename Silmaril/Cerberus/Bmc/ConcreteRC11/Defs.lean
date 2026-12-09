module

public import Silmaril.Cerberus.Bmc.BaseWitness.Defs
public import Silmaril.Cerberus.Bmc.Cat.RC11.Defs

/-! Evaluate the pinned generic RC11 CAT program on a supplied finite C witness.
This is not the legacy `RC11MemoryModel`, witness search, or an SMT model checker. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ConcreteRC11

open Cat Preexec PreexecCat

/-- Encode `initial_tid` separately from all ordinary thread IDs. -/
inductive Thread where
  | initial
  | ordinary (id : Nat)
  deriving DecidableEq, Repr

inductive Order where
  | na | relaxed | release | acquire | consume | acqRel | seqCst
  deriving DecidableEq, Repr

/-- The C-order fragment of the source action metadata. The two constructors
without an order have source `memorder_of_action = C_mem_order NA`. -/
inductive Form where
  | load (order : Order)
  | store (order : Order)
  | rmw (order : Order)
  | fence (order : Order)
  | kill
  | memop
  deriving DecidableEq, Repr

def Form.kind : Form → BaseWitness.Kind
  | .load _ => .load
  | .store _ => .store
  | .rmw _ => .rmw
  | _ => .other

def Form.order : Form → Order
  | .load o | .store o | .rmw o | .fence o => o
  | .kill | .memop => .na

def Form.showInReport (f : Form) (displayMemopsAndKills : Bool) : Bool :=
  match f with
  | .kill | .memop => displayMemopsAndKills
  | _ => true

structure Event where
  thread : Thread
  form : Form
  deriving DecidableEq, Repr

/-- The source C classifications, independent of activity and extraction. Linux-only
sets are empty on this carrier. `Env.baseSet` computes `U` and `M` as usual. -/
def Event.inSet (e : Event) : BaseSet → Bool
  | .u => true
  | .r => e.form.kind.isRead
  | .w => e.form.kind.isWrite
  | .m => e.form.kind.isRead || e.form.kind.isWrite
  | .i => e.thread == .initial
  | .a => e.form.order != .na
  | .f => match e.form with | .fence _ => true | _ => false
  | .kill => e.form == .kill
  | .na => e.form.order == .na
  | .rlx => e.form.order == .relaxed
  | .rel => e.form.order == .release
  | .acq => e.form.order == .acquire
  | .acqRel => e.form.order == .acqRel
  | .sc => e.form.order == .seqCst
  | _ => false

/-- A candidate on the full pre-execution carrier. The same `event` data supplies
read/write kinds to the witness checker and raw sets and thread relations to CAT. -/
structure Candidate (n : Nat) where
  event : Fin n → Event
  sameLoc : Matrix n
  rfInv : Fin n → Fin n
  coClock : Fin n → Int
  value : BaseWitness.ValueFacts n

variable {σ : Type} {n : Nat}

def Candidate.witness (c : Candidate n) : BaseWitness.Witness n :=
  ⟨fun a => (c.event a).form.kind, c.sameLoc, c.rfInv, c.coClock, c.value⟩

/-- Verify that the supplied thread tags agree with the Preexec initial partition. -/
def Candidate.checkPartition (p : Preexecution σ) (c : Candidate (ids p).length) : Bool :=
  (vertices (ids p).length).all fun a =>
    ((c.event a).thread == .initial) == (p.initialActions.any fun i => i.id == actionId p a)

/-- Environment for the pinned C RC11 program, not an arbitrary CAT program.
The caller-supplied `addr` and `data` edges feed the corresponding diagnostic
outputs. `atomicloc`, `nonatomicloc`, `scClk`, and `crit` are unused by this
program and are not supplied. -/
def Candidate.envForRC11 (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (displayMemopsAndKills : Bool) : Env (ids p).length :=
  let extra : ExtraInputs :=
    { visible := fun _ => true
      set := fun _ _ => false
      rel := fun r a b => match r with
        | .addr => rawB (p.rawEdges .addr) a b
        | .data => rawB (p.rawEdges .data) a b
        | _ => false }
  let η := BaseWitness.toEnv p v extra c.witness
  let internal := fun a b => (c.event a).thread == (c.event b).thread
  { η with
    visible := fun a => η.visible a && (c.event a).form.showInReport displayMemopsAndKills
    set := fun s a => (c.event a).inSet s
    rel := fun r a b => match r with
      | .int => internal a b
      | .ext => !(internal a b)
      | .rfi => η.baseRel .rf a b && internal a b
      | .rfe => η.baseRel .rf a b && !(internal a b)
      | .poLoc => η.baseRel .po a b && η.baseRel .loc a b
      | r => η.rel r a b }

inductive Result (n : Nat) where
  | partitionMismatch
  | witnessRejected
  | checked (report : Report n)

inductive Classification where
  | partitionMismatch | witnessRejected | inconsistent | undefined | accepted
  deriving DecidableEq, Repr

/-- `.undefined` is a consistent candidate with a reported UB pair. A rejected
CAT candidate can still carry diagnostic observations, not a source execution. -/
def Result.classification : Result n → Classification
  | .partitionMismatch => .partitionMismatch
  | .witnessRejected => .witnessRejected
  | .checked r =>
    if !r.consistent then .inconsistent else if !r.raceFree then .undefined else .accepted

/-- Run the same partition and witness checks before invoking a report evaluator. -/
def runWith (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (displayMemopsAndKills : Bool) (report : Env (ids p).length → Except Error (Report (ids p).length)) :
    Except Error (Result (ids p).length) := do
  if !c.checkPartition p then return .partitionMismatch
  if !BaseWitness.checkPreexec p v c.witness then return .witnessRejected
  return .checked (← report (c.envForRC11 p v displayMemopsAndKills))

/-- Checks first, then run the actual pinned RC11 program on all vertices. Only
observations use extraction eligibility; it never restricts the CAT universe. -/
def run (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (displayMemopsAndKills : Bool) : Except Error (Result (ids p).length) :=
  runWith p v c displayMemopsAndKills RC11.program.run

/-- Map finite diagnostic pairs back to the original ID space, without claiming
upstream action-map ordering or a complete execution report. -/
def projectEdges (p : Preexecution σ) (es : List (Vertex p × Vertex p)) : Edges :=
  es.map fun (a, b) => (actionId p a, actionId p b)

end Silmaril.Cerberus.Bmc.ConcreteRC11
