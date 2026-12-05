module

public import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs

@[expose] public section

/-! # The full Wax compiler pipeline

The driver of `wax` 0.3.0 (`src/bin/main.ml`, `wax_to_wasm`/`wax_to_wat`) as one
composition of the full layer's stages:

1. `frontEnd`: parse, then specialize under `-D` (#7751, #7763).
2. `Lower.lowerModule`: elaborate with the registered lanes and lower to the text module
   (#7730, T6/T8).
3. `Resolve.module_`: resolve to the binary `Output` (#7744, T3).
4. `Binary.outputBytes`: the binary (T2). Alternatively `Wat.renderModule`: WAT (#7744, T4).

A decompiler's tree (`Module DecompInfo`) enters at step 2 through `compileDecomp`, after
its width expectations are erased (`Module.mapInfo DecompInfo.erase`, contract v2).

**Errors are structured.** `Error.unsupported` marks a construct a stage does not
implement yet: the lane that owns it, or a module field. It is distinct from a
rejection (`parse`, `specialize`, `typing`) and from an internal failure of a later
stage. A candidate run (`tests/wax-full/harness.py candidate --unsupported`) counts only
`unsupported` as outside the profile; everything else is a decision to compare with
the reference.
-/

namespace Silmaril.Wasm.Wax.Full.Pipeline

open Target

/-- Why the pipeline did not produce output. -/
inductive Error where
  | parse (e : ParseError)
  | specialize (message : String)
  /-- A type error: the module is rejected, as the reference rejects it. -/
  | typing (message : String)
  /-- Not implemented yet: the owning lane or module field, and the message. -/
  | unsupported (owner : String) (message : String)
  | resolve (message : String)
  | encode (message : String)
  deriving Repr, Inhabited

/-- The markers of an unimplemented construct in the stages' messages:
- the dispatcher's "not elaborated yet: owned by the X lane" and "not lowered yet";
- a lane's "… is elaborated by the X lane", "(X lane)" or "not implemented";
- the module driver's "… not lowered yet (module lane)";
- an unexpanded `..` splice reaching the lowering (the module driver expands splices,
  so this marks a bug).

Everything else is a typing verdict. -/
def classify (message : String) : Error :=
  let has (p : String) : Bool := (message.splitOn p).length > 1
  -- The owner named in the message: "… owned by the X lane", "… by the X lane",
  -- "(X lane)".
  let after (p : String) : Option String :=
    if has p then some (((message.splitOn p).getD 1 "").takeWhile (fun c => c != ' ' && c != ')')).toString
    else none
  let owner := (after "owned by the ").orElse fun _ => (after "by the ").orElse fun _ => after "("
  if has "not elaborated yet" || has "not lowered yet" || has "not implemented" ||
      has "elaborated by the " || has "lowered by the " || has " lane)" ||
      has "reached the lowering unexpanded" then
    .unsupported (owner.getD "lane") message
  else .typing message

def Error.message : Error → String
  | .parse e => s!"{e.loc.start}-{e.loc.stop}: {e.message}"
  | .specialize m | .typing m | .resolve m | .encode m => m
  | .unsupported o m => s!"unsupported ({o}): {m}"

/-- The language options as the stages read them. -/
def moduleOptions (o : Options) : Lower.ModuleOptions :=
  { compactImports := o.featureEnabled .compactImportSection, features := o.features }

def resolveOptions (o : Options) : Resolve.Options :=
  { compactImports := o.featureEnabled .compactImportSection }

/-- `Text_to_binary.Conditional_in_binary`. The reference types every configuration of a
module whose conditionals `-D` leaves unresolved, then refuses to emit them in binary:
such a module is always rejected for binary output. The lowering does not handle
conditionals yet, and reports the first one it meets as unsupported, owned by the
module (conditional-compilation) lane. For binary output that report is replaced by the
reference's verdict, a rejection. A type error met before the conditional is reported
as itself, also a rejection. -/
def conditionalInBinary : Error → Error
  | .unsupported "module" m =>
    if (m.splitOn "conditional").length > 1 then
      .resolve "Conditional annotations cannot be emitted to the WebAssembly binary format."
    else .unsupported "module" m
  | e => e

/-- Steps 2–3 on a parsed module. -/
def toOutput (o : Options) (m : Module Loc) : Except Error Output := do
  let t ← (Lower.lowerModule m (moduleOptions o)).mapError (conditionalInBinary ∘ classify)
  (Resolve.module_ (resolveOptions o) t).mapError .resolve

/-- Steps 2 and 4 (WAT) on a parsed module. -/
def toWat (o : Options) (mode : Wat.Mode) (m : Module Loc) : Except Error String := do
  let t ← (Lower.lowerModule m (moduleOptions o)).mapError classify
  (Wat.renderModule mode t).mapError .encode

/-- **Wax bytes → WebAssembly binary.** -/
def compile (o : Options) (src : ByteArray) : Except Error ByteArray := do
  let m ← (frontEnd o src).mapError fun
    | .parse e => .parse e
    | .specialize s => .specialize s
  let out ← toOutput o m
  (Binary.outputBytes out).mapError .encode

/-- **Wax bytes → WAT** (`-f wat`). `plain` is reassemblable WAT (`--desugar`); `wax`
keeps the Wax WAT extensions. -/
def compileWat (o : Options) (mode : Wat.Mode) (src : ByteArray) : Except Error String := do
  let m ← (frontEnd o src).mapError fun
    | .parse e => .parse e
    | .specialize s => .specialize s
  toWat o mode m

/-- A decompiler's module: erase the width expectations, then compile. -/
def compileDecomp (o : Options) (m : Module DecompInfo) : Except Error ByteArray := do
  let out ← toOutput o (m.mapInfo DecompInfo.erase)
  (Binary.outputBytes out).mapError .encode

end Silmaril.Wasm.Wax.Full.Pipeline
