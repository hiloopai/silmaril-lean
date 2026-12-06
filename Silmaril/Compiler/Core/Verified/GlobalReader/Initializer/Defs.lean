module

public import Silmaril.Compiler.Core.Verified.GlobalReader.Allocate.Defs
public import Silmaril.Cerberus.Core.Run.Defs

@[expose] public section
namespace Silmaril.Compiler.Core.Verified.GlobalReader.Initializer
open Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit

/-- Erase the type payload only at pure-expression nodes in the admitted
initializer constructors. This is not a wire-to-typed importer. -/
def erasePure : Pexpr Codec.wireModel BaseType Sym → Option PE
  | .mk a _ (.val v) => some (.mk a () (.val v))
  | .mk a _ (.sym s) => some (.mk a () (.sym s))
  | .mk a _ (.ctor .ivAlignof [ty]) => do
      let ty ← erasePure ty
      return .mk a () (.ctor .ivAlignof [ty])
  | .mk a _ (.call (.sym s) [ty, arg]) => do
      let ty ← erasePure ty
      let arg ← erasePure arg
      return .mk a () (.call (.sym s) [ty, arg])
  | _ => none

/-- Traverse the actual selected spine; retain all pattern/operation data,
annotations, source locations, symbol occurrences and positive polarity. -/
def erase : Body → Option EE
  | .mk a (.sseq pat l r) => do
      let l ← erase l
      let r ← erase r
      return .mk a (.sseq pat l r)
  | .mk a (.bound e) => return .mk a (.bound (← erase e))
  | .mk a (.pure e) => return .mk a (.pure (← erasePure e))
  | .mk a (.action (.mk .pos (.mk loc () (.create al ty pref)))) => do
      let al ← erasePure al
      let ty ← erasePure ty
      return .mk a (.action (.mk .pos (.mk loc () (.create al ty pref))))
  | .mk a (.action (.mk .pos (.mk loc () (.store false ty ptr v .na)))) => do
      let ty ← erasePure ty
      let ptr ← erasePure ptr
      let v ← erasePure v
      return .mk a (.action (.mk .pos (.mk loc () (.store false ty ptr v .na))))
  | _ => none

/-- Check the final slot, without requiring equality of the whole memory to
an independently manufactured allocation/store result. -/
def checkFootprint (m : Mem.Concrete.State) (id addr value : Int) :
    Option (PLift (Mem.Concrete.InitializedInt.Holds m id addr value)) :=
  match found : m.allocations.lookup id with
  | none => none
  | some a =>
    if layout : addr % 4 = 0 ∧ -2147483648 ≤ value ∧ value ≤ 2147483647 then
      if live : id ∉ m.dead ∧ a.base = addr ∧ a.size = 4 ∧ a.atomic = false ∧ a.readonly = none then
        if bytes : Mem.Concrete.fetchBytes 4 addr m.bytes = Mem.Concrete.encodeInteger 4 value then
          if plain : ∀ i ∈ List.range 4, m.pointerBytes.lookup (addr + (i : Nat)) = none then
            some ⟨⟨layout.1, ⟨live.1, a, found, live.2.1, live.2.2.1, live.2.2.2.1, live.2.2.2.2⟩,
              layout.2, bytes, fun i hi => plain i (List.mem_range.mpr hi)⟩⟩
          else none
        else none
      else none
    else none

/-- Request labels, excluding administrative transitions and terminal outcomes. -/
def memoryEvents : List Label → List String := List.filterMap fun | .memory name => some name | _ => none

variable {typed : TypedFile} {converter fn : Sym} {runtime : Program}
  {seed : Mem.Concrete.State} {env : Env}

def start (body : EE) (env : Env) (seed : Mem.Concrete.State) : State := ⟨.effectExpr body env, [], seed⟩

/-- Certificates refer to the actual Core trace and its final memory, not to
the direct-API result stored in `Allocate.Prepared`. -/
structure Executed (p : Allocate.Prepared typed converter fn runtime seed env) where
  body : EE
  erased : erase p.source.shape.body = some body
  fuel : Nat
  returned : (run runtime ∅ fuel (start body env seed)).finalState.control =
    .halt (.defined (.object (.pointer (.allocated p.id p.addr))))
  events : memoryEvents (run runtime ∅ fuel (start body env seed)).actions = ["Create", "Store"]
  initialized : Mem.Concrete.InitializedInt.Holds (run runtime ∅ fuel (start body env seed)).finalState.memory
    p.id p.addr p.reader.inner.global.sourceDecl.shape.literal

def Executed.memory {p : Allocate.Prepared typed converter fn runtime seed env} (e : Executed p) :
    Mem.Concrete.State := (run runtime ∅ e.fuel (start e.body env seed)).finalState.memory

/-- Run from the supplied seed and reject timeouts, unsupported outcomes,
extra/missing memory actions, pointer mismatches, and a bad footprint. -/
def execute (p : Allocate.Prepared typed converter fn runtime seed env) (fuel : Nat) : Option (Executed p) :=
  match erased : erase p.source.shape.body with
  | none => none
  | some body => do
    let trace := run runtime ∅ fuel (start body env seed)
    match returned : trace.finalState.control with
    | .halt (.defined (.object (.pointer (.allocated id addr)))) =>
      if same : id = p.id ∧ addr = p.addr then
        if events : memoryEvents trace.actions = ["Create", "Store"] then
          let ready ← checkFootprint trace.finalState.memory p.id p.addr p.reader.inner.global.sourceDecl.shape.literal
          some ⟨body, erased, fuel, by simpa [same.1, same.2] using returned, events, ready.down⟩
        else none
      else none
    | _ => none

/-- The checked initializer phase without a dependency on any reader shape.
The pointer and footprint are taken from the actual initializer result. -/
structure SlotRun (source : Selected) (runtime : Program) (seed : Mem.Concrete.State) (ambient : Env) where
  body : EE
  erased : erase source.shape.body = some body
  fuel : Nat
  id : Int
  addr : Int
  nonnegative : 0 ≤ id
  returned : (run runtime ∅ fuel (start body ambient seed)).finalState.control =
    .halt (.defined (.object (.pointer (.allocated id addr))))
  events : memoryEvents (run runtime ∅ fuel (start body ambient seed)).actions = ["Create", "Store"]
  initialized : Mem.Concrete.InitializedInt.Holds (run runtime ∅ fuel (start body ambient seed)).finalState.memory
    id addr source.shape.literal

def SlotRun.memory {source : Selected} {runtime : Program} {seed : Mem.Concrete.State} {ambient : Env}
    (r : SlotRun source runtime seed ambient) : Mem.Concrete.State :=
  (run runtime ∅ r.fuel (start r.body ambient seed)).finalState.memory

/-- Use the existing initializer erasure, Raw executor and footprint checker,
without requiring the singleton-load reader or an expected allocated pointer. -/
def executeSlot (source : Selected) (runtime : Program) (seed : Mem.Concrete.State) (ambient : Env)
    (fuel : Nat) : Option (SlotRun source runtime seed ambient) :=
  match erased : erase source.shape.body with
  | none => none
  | some body => do
    let trace := run runtime ∅ fuel (start body ambient seed)
    match returned : trace.finalState.control with
    | .halt (.defined (.object (.pointer (.allocated id addr)))) =>
      if nonnegative : 0 ≤ id then
        if events : memoryEvents trace.actions = ["Create", "Store"] then
          let ready ← checkFootprint trace.finalState.memory id addr source.shape.literal
          some ⟨body, erased, fuel, id, addr, nonnegative, returned, events, ready.down⟩
        else none
      else none
    | _ => none

end Silmaril.Compiler.Core.Verified.GlobalReader.Initializer
