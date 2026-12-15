module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Run.Defs
public import Silmaril.Wasm.Validation.Check.Validate
public import Silmaril.Wasm.Binaryen.Exe.Encode

/-! # Checked Core module and binary for the resident Forth engine -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module

/-- The same step function serves both loops and the standalone export.
The private data and return stacks live in memory, independently of fuel. -/
def bodies (b : Bounds) (ws : Words.Table) (registered : Bool) : Bodies
  | .reset => ⟨[], Step.resetBody⟩
  | .append => ⟨[], Step.appendBody b⟩
  | .push => ⟨[], Step.pushBody b⟩
  | .enter => ⟨[], Step.enterBody⟩
  | .peek => ⟨[], Step.peekBody⟩
  | .depth => ⟨[], Step.depthBody⟩
  | .pc => ⟨[], Step.pcBody⟩
  | .step => ⟨Builtin.locals, Step.stepBody b (Builtin.body b ws registered)⟩
  | .run =>
    let f := Run.runFunc (Export.run.typeIdx ws.length) (Export.step.idx ws.length)
    ⟨f.locals, f.body⟩
  | .drive =>
    let f := Run.driveFunc (Export.drive.typeIdx ws.length) (Export.step.idx ws.length)
    ⟨f.locals, f.body⟩

/-- Direct mode has no table. Registered mode starts with a null table.
The explicit initializer installs the imported references and returns zero. -/
def extra (n : Nat) (registered : Bool) (maxPages : Option Nat) : Extra :=
  if registered then
    { maxPages, tables := [Register.table n], elems := [Register.declarations n],
      funcs := [Register.«initialize» n (Export.reset.typeIdx n)],
      exports := [⟨"initialize", .func (Words.idx (n + 10))⟩] }
  else { maxPages }

/-- Exact syntax given to the Core validator and encoder. -/
def engine (b : Bounds) (ws : Words.Table) (registered : Bool) (maxPages : Option Nat) : Wasm.Module :=
  assemble ws (bodies b ws registered) (extra ws.length registered maxPages)

/-- Check widths before generating code or expanding word signatures.
Source-language reservations belong to the dictionary parser. -/
def checkConfig (b : Bounds) (ws : Words.Table) (registered : Bool)
    (maxPages : Option Nat) : Except String Unit :=
  if ¬ (b.code ≤ maxSlots ∧ b.data ≤ maxSlots ∧ b.returns ≤ maxSlots) then
    .error "Forth slot bound exceeds memory32"
  else if ¬ (1 ≤ maxPages.getD 65536 ∧ maxPages.getD 65536 ≤ 65536) then
    .error "memory32 page maximum must be between 1 and 65536"
  else if ws.length + (if registered then 11 else 10) > 2 ^ 32 then
    .error "Forth function indices exceed u32"
  else (Words.check ws).mapError (fun err => s!"invalid word table ({reprStr err})")

/-- `none` omits the declared maximum. Allocation can still fail before
the address-space or configured logical limits are reached. -/
def build (b : Bounds) (ws : Words.Table := []) (registered : Bool := false)
    (maxPages : Option Nat := none) : Except String Wasm.Module := do
  checkConfig b ws registered maxPages
  let m := engine b ws registered maxPages
  if (Validation.validate? m).isSome then return m
  else throw "Core validation failed for the generated Forth engine"

/-- Emit the certified Core encoding, suitable for direct instantiation or
unchanged inclusion in a component. -/
def emit (b : Bounds) (ws : Words.Table := []) (registered : Bool := false)
    (maxPages : Option Nat := none) : Except String ByteArray := do
  let m ← build b ws registered maxPages
  let bytes ← Binaryen.Exe.encodeModule? m
  return ⟨bytes.toArray⟩

end Silmaril.Wasm.Execution.ForthEngine.Module
