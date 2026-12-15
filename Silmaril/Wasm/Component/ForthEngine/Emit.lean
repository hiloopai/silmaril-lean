module

public import Silmaril.Wasm.Component.Binary.Encode.Defs
public import Silmaril.Wasm.Component.Conformance.ToRef.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Module.Defs

/-! # Component Model packaging of the resident Forth engine -/

@[expose] public section
namespace Silmaril.Wasm.ForthEngineComponent

open Execution.ForthEngine Component.Binary

/-- All methods share a single Core instance. Only registered engines
expose the additional method that installs function references. -/
inductive Method where
  | call (e : Module.Export)
  | initialize
  deriving DecidableEq, Repr

def Method.all (registered : Bool) : List Method :=
  Module.Export.all.map .call ++ if registered then [.initialize] else []

def Method.name : Method → String
  | .call e => e.name
  | .initialize => "initialize"

def Method.ordinal : Method → Nat
  | .call e => e.ordinal
  | .initialize => Module.Export.all.length

def Method.arity : Method → Nat
  | .call e => e.params.length
  | .initialize => 0

/-- A missing cell is -1. Valid cells in the i64 result are zero-extended. -/
def Method.result : Method → PrimValType
  | .call .peek => .s64
  | .call .depth | .call .pc => .u32
  | _ => .s32

def Method.signature (m : Method) : Component.Binary.FuncType where
  params := [("a", .prim .u32), ("ax", .prim .u32)].take m.arity
  result := some (.prim m.result)

/-- Component import name and corresponding Core module name, in order of
first occurrence. Core names need not be valid component identifiers. -/
def providers (ws : Words.Table) : List (String × String) :=
  (ws.map (·.moduleName)).eraseDups.mapIdx fun i n => (s!"dict-{i}", n)

/-- Word types belong to the *local* type space of this module import.
Only the engine methods cross the flat canonical ABI, so words may have
multiple results. -/
def providerType (ws : Words.Table) (name : String) : CoreType :=
  let ds := ws.filter (·.moduleName == name)
  .module (ds.zipIdx.flatMap fun (d, i) =>
    [.type ⟨List.replicate d.sig.inputs .i32, List.replicate d.sig.outputs .i32⟩,
     .export d.exportName (.func i)])

/-- Import and instantiate each dictionary once. Embed the builder's bytes
unchanged and lift the methods of the same engine instance. Exports come
last because exporting a function appends an entry to its index space. -/
def ast (ws : Words.Table) (registered : Bool) (core : ByteArray) : Ast :=
  let ps := providers ws
  let ms := Method.all registered
  .mk [
    .coreTypes (ps.map fun p => providerType ws p.2),
    .imports (ps.mapIdx fun i p => ⟨↑p.1, .coreModule i⟩),
    .coreInstances (ps.mapIdx fun i _ => .instantiate i []),
    .coreModule core,
    .coreInstances [.instantiate ps.length (ps.mapIdx fun i p => (p.2, i))],
    .aliases (ms.map fun m => ⟨.core .func, .coreExport ps.length m.name⟩),
    .types (ms.map fun m => .func m.signature),
    .canons (ms.map fun m => .lift m.ordinal [] m.ordinal),
    .exports (ms.map fun m => ⟨↑m.name, ⟨.func, m.ordinal⟩, none⟩)]

/-- Check the positional contract of the builder as well as the choice of
registration mode. The component validator checks the actual function types. -/
def checkLayout (ws : Words.Table) (registered : Bool) (m : Wasm.Module) : Except String Unit := do
  if m.start.isSome then throw "Forth engine must have no Core start function"
  if m.imports.map (fun d => (d.moduleName, d.name)) != ws.map Words.Descriptor.external then
    throw "Core imports do not match the ordered word table"
  if !registered && m.exports.any (·.name == "initialize") then
    throw "unexpected initialize export on a direct Forth engine"
  for e in Method.all registered do
    unless m.exports.contains ⟨e.name, .func (Words.idx (ws.length + e.ordinal))⟩ do
      throw s!"missing or misplaced Core method '{e.name}'"

/-- Check and package one start-free Core engine. Component validation checks
the embedded Core module and all canonical lifts. The caller supplies the
dictionary modules when instantiating the returned binary. -/
def wrap (ws : Words.Table) (registered : Bool) (core : ByteArray) : Except String ByteArray := do
  if let .error err := Words.check ws then throw s!"invalid Forth word table: {repr err}"
  -- The builder emits a distinct function type for each word. Bound the
  -- total number of replicated i32 types before expanding any signature.
  if ws.foldl (fun n d => n + d.sig.inputs + d.sig.outputs) 0 > core.size then
    throw "word signatures too large for supplied Core bytes"
  let a := ast ws registered core
  let c ← Component.Conformance.toRef a
  let some m := c.findSome? (fun d => match d with | .coreModule m => some m | _ => none)
    | throw "missing embedded Core engine"
  checkLayout ws registered m
  if let .error err := Component.Reference.check? .p2 c then throw err.message
  let some bytes := encode a | throw "component encoding exceeds u32 limits"
  return bytes

end Silmaril.Wasm.ForthEngineComponent
