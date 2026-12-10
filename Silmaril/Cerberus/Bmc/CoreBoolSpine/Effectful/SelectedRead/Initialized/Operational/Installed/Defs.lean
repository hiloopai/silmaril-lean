module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Defs
public import Silmaril.Cerberus.Core.CallReach.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed

open Core Core.Dynamics Core.MemoryTrace

abbrev Signed := {z : Int // Mem.Concrete.IntRange z}

def main : Sym := ⟨⟨[]⟩, 1, .id "main"⟩
def reader : Sym := ⟨⟨[]⟩, 2, .id "reader"⟩
def tmp : Sym := ⟨⟨[]⟩, 3, .id "tmp"⟩
def formal : Sym := ⟨⟨[]⟩, 4, .funArgValue "p"⟩
def flag : Sym := ⟨⟨[]⟩, 5, .id "flag"⟩

variable (v : Signed) (b : Bool)

/-- The second allocation after starting with fresh memory. The first
four-byte signed int is the driver's errno. -/
def profile : Profile Unit where
  binder := formal
  ptr := formal
  flag := flag
  same := rfl
  distinct := by decide
  input := ⟨1, ⟨281474976710644⟩, 4, 4, v.val, by decide, by decide⟩
  target := ⟨4, by decide, -2147483648, 2147483647, by decide⟩
  width := rfl
  bounded := v.property
  loc := .unknown
  payload := ()

/-- The Boolean is a literal inside the installed procedure. -/
def readerBody : EE := .mk [] (.let_ (.mk [] (.base (some flag, .boolean)))
  (.mk [] () (.val (if b then .true else .false))) (erased (profile v)))

def ty : PE := .mk [] () (.val (.ctype intTy))
def ref : PE := .mk [] () (.sym tmp)
def literal : PE := .mk [] () (.val (.loaded (.specified (.integer v.val))))
def create : EE := .mk [] (.action (.mk .pos (.mk .unknown ()
  (.create (.mk [] () (.val (.object (.integer 4)))) ty (.other "tmp")))))
def store : EE := .mk [] (.action (.mk .pos (.mk .unknown () (.store false ty ref (literal v) .na))))
def call : EE := .mk [] (.proc () (.sym reader) [ref])
def afterCreate : EE := .mk [] (.sseq (.mk [] (.base (none, .unit))) (.mk [] (.bound (store v))) call)
def mainBody : EE := .mk [] (.sseq (.mk [] (.base (some tmp, .object .pointer))) create (afterCreate v))

def file : Program :=
  File.mk (some main) .normal ∅ ∅ ∅ []
    (Map.ofList [(main, .procedure .unknown none (.loaded .integer) [] (mainBody v)),
      (reader, .procedure .unknown none (.loaded .integer) [(formal, .object .pointer)] (readerBody v b))])
    ∅ ∅ ∅ ∅

def stack : List Frame :=
  [.procedureReturn (CallReach.bodyLabels (readerBody v b)),
   .annotations [⟨none, [], true, 281474976710648, 4⟩]]

/-- The setup store uses the projected parameter row's allocated pointer
and specified integer. The corresponding BMC initial event describes the
resulting entry slot. It is not another instruction in the reader. -/
def writeControl : Control :=
  let row := (profile v).generated.row
  .apply (.memory .store) [.ctype intTy, .object (.pointer (.allocated row.pointer.1 row.pointer.2.index)),
    .loaded (.specified (.integer row.input.specifiedInteger))]

/-- The reached state retains the caller temporary and the driver's frame.
Only the reader's two bindings are required by the operational suffix. -/
structure Entered (start : State) (labels : Labels) (env : Env) (m : Mem.Concrete.State) : Prop where
  initial : Dynamics.initial (file v b) = .ok (start, labels)
  setup : Run (file v b) labels start ["Create", "Store", "Create", "Store"]
    ⟨.effectExpr (erased (profile v)) env, stack v b, m⟩
  generated : ScalarParamInit.generate (parameter formal) (profile v).input (bindings [flag])
    (profile v).source.expr deps = some (profile v).generated
  write : ∃ a k k', Run (file v b) labels start ["Create", "Store", "Create"] ⟨writeControl v, k, a⟩ ∧
    MemoryTrace.Step (file v b) labels false ⟨writeControl v, k, a⟩ (some "Store") ⟨.value .unit, k', m⟩ ∧
    Run (file v b) labels ⟨.value .unit, k', m⟩ [] ⟨.effectExpr (erased (profile v)) env, stack v b, m⟩
  temporary : env.lookup tmp = some (.object (.pointer (.allocated 1 281474976710644)))
  guard : env.lookup (profile v).flag = some (boolean b)
  pointer : env.lookup (profile v).ptr = some (.object (.pointer (.allocated
    (profile v).input.allocation (profile v).input.base.index)))
  slot : Slot (profile v) m

/-- A run to the body result, with the procedure return still pending.
The tagged script describes only the inner guarded read. -/
structure Execution (start : State) (labels : Labels) (env : Env) (m : Mem.Concrete.State) : Prop
    extends Entered v b start labels env m where
  body : Run (file v b) labels ⟨.effectExpr (erased (profile v)) env, stack v b, m⟩
    (if b then ["Load"] else []) (resultAt (profile v) b v.val m (stack v b))
  whole : Run (file v b) labels start
    (["Create", "Store", "Create", "Store"] ++ if b then ["Load"] else [])
    (resultAt (profile v) b v.val m (stack v b))
  model : ∃ ρ, (profile v).atInput v.val b ρ ∧
    ∃ hr : @WitnessSmt.InRange 2 ρ, Initialized.Outcome (profile v) v.val b ρ (WitnessSmt.decode ρ hr)

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed
