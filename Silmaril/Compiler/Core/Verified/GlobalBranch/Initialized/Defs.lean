module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Defs
public import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.Defs
public import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Defs
public import Silmaril.Cerberus.Core.MemoryTrace.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized

open Core Core.Dynamics Guard Preexec
open Silmaril.Compiler.Core.Verified.GlobalReader
open Silmaril.Compile.Core.Verified.ConvInt

abbrev Source (c : Capture) := c.projection.global

def SlotRun.observations {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}
    (slot : Initializer.SlotRun (Source c) file seed base) (create store : ActionId) : Observations :=
  Allocate.observations create store slot.id slot.addr (Source c).shape.literal

/-- Both the operational reader and its six-row producer consume the same
checked initializer result. No caller-supplied pointer or footprint is used. -/
structure Prepared (c : Capture) (file : Program) (seed : Mem.Concrete.State) (base : Env) where
  slot : Initializer.SlotRun (Source c) file seed base
  erased : Erased c
  guard : SelectedPrefix erased
  arms : ∀ b, CheckedArm guard b
  result : SelectedReturn guard
  createId : ActionId
  storeId : ActionId
  first : ActionId
  observation : (SlotRun.observations slot createId storeId).Accepted (Source c)
  admitted : Branch.Admitted ⟨Source c, SlotRun.observations slot createId storeId, observation⟩ (c.reader.body first)
  integerRuntime : isConvInt file c.reader.integerConverter = true
  loadedRuntime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}

def Prepared.shape (p : Prepared c file seed base) : Branch.Shape :=
  ⟨⟨Source c, SlotRun.observations p.slot p.createId p.storeId, p.observation⟩, c.reader.body p.first, p.admitted⟩

def Prepared.old (_ : Prepared c file seed base) : Int := (Source c).shape.literal

def Prepared.value (p : Prepared c file seed base) : Int :=
  (if p.old == c.reader.compare then c.reader.yes else c.reader.no).literal

/-- The selected initializer's certified Raw phase, before procedure entry. -/
def Prepared.Initializes (p : Prepared c file seed base) : Prop :=
  let init := run file ∅ p.slot.fuel (Initializer.start p.slot.body base seed)
  (lts file ∅).MTr (Initializer.start p.slot.body base seed) init.actions init.finalState ∧
  init.finalState.control = .halt (.defined (.object (.pointer (.allocated p.slot.id p.slot.addr)))) ∧
  Initializer.memoryEvents init.actions = ["Create", "Store"]

/-- The reader starts with the exact initializer result and preserves the
explicit unique-store split in the terminal trace. -/
def Prepared.ReaderReturns (p : Prepared c file seed base) (labels : Labels) (value : Int) : Prop :=
  let entry := p.erased.entry base p.slot.memory p.slot.id p.slot.addr
  ∃ final before after, Mem.Concrete.InitializedInt.Holds final p.slot.id p.slot.addr value ∧
    MemoryTrace.Run file labels entry ["Load"] before ∧
    (lts file labels).Tr before (.memory "Store") after ∧ ArmCommit p.slot.addr value before after ∧
    MemoryTrace.Run file labels after ["Load"] (definedReturn value final) ∧
    MemoryTrace.Run file labels entry ["Load", "Store", "Load"] (definedReturn value final)

/-- Check the existing branch producer's admission conditions on both arms,
using the allocated address reported by the certified initializer phase. -/
def prepare (c : Capture) (file : Program) (seed : Mem.Concrete.State) (base : Env)
    (fuel : Nat) (create store first : ActionId) : Option (Prepared c file seed base) := do
  if runtime : isConvInt file c.reader.integerConverter = true ∧
      isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true then
    let slot ← Initializer.executeSlot (Source c) file seed base fuel
    let erased ← c.erase
    let guard ← Guard.selectPrefix erased
    let yes ← Guard.selectArm guard true
    let no ← Guard.selectArm guard false
    let result ← Guard.selectReturn guard
    let o := SlotRun.observations slot create store
    if observation : o.Accepted (Source c) then
      if admitted : Branch.Admitted ⟨Source c, o, observation⟩ (c.reader.body first) then
        some ⟨slot, erased, guard, (fun b => match b with | true => yes | false => no), result,
          create, store, first, observation, admitted, runtime.1, runtime.2⟩
      else none
    else none
  else none

/-- The direct payload case, independently of any solver or model. -/
def Prepared.readValues (p : Prepared c file seed base) : Branch.ReadValues := ⟨p.old, p.value⟩

/-- RF from the prefix and selected arm; increasing row clocks induce
initial < prefix < selected store on the active writes. -/
def Prepared.canonical (p : Prepared c file seed base) : WitnessSmt.Choices Branch.Rows :=
  ⟨fun i => if i == Branch.ReadSite.guard.index then 1 else
    if i == Branch.ReadSite.result.index then (if p.old == c.reader.compare then 3 else 4) else i,
    fun i => i.val⟩

structure CanonicalCheck (p : Prepared c file seed base) (thread : ThreadId) where
  baseOK : let x := p.shape.fixed thread p.readValues
    (x.witness p.canonical).check x.active x.initial = true
  verdicts : List Bool
  catOK : Cat.Cached.evalChecks ((p.shape.fixed thread p.readValues).env p.canonical) Cat.RC11.program = .ok verdicts
  accepted : verdicts.all id = true

/-- Certify the direct witness with the existing base and pinned CAT checks.
An unsuccessful check proves no completeness or unsatisfiability claim. -/
def Prepared.checkCanonical (p : Prepared c file seed base) (thread : ThreadId) : Option (CanonicalCheck p thread) :=
  let x := p.shape.fixed thread p.readValues
  if baseOK : (x.witness p.canonical).check x.active x.initial = true then
    match catOK : Cat.Cached.evalChecks (x.env p.canonical) Cat.RC11.program with
    | .error _ => none
    | .ok verdicts =>
      if accepted : verdicts.all id = true then some ⟨baseOK, verdicts, catOK, accepted⟩ else none
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized
