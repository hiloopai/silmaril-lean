module

public import Silmaril.Cli.Jq.JsonCodec.Defs
public import Silmaril.Formats.Jq.Defs
public import Silmaril.Formats.Jq.Stream

/-!
# Concrete `jq` 1.8.1 CLI-to-Query Bridge (`Silmaril.Apps.Jq`)

Neutral cross-region integration module wiring the `jq` 1.8.1 query-language core
(`Silmaril.Formats.Jq`) into the `jq` 1.8.1 CLI institution and `Lean.Json` reference codec
(`Silmaril.Cli.Jq.JsonCodec.QueryEngine` / `Silmaril.Cli.Jq.Backend`).

`Silmaril.Apps` is not a library region in `regions.toml` (same architectural role as
`Silmaril.Apps.Sha256sum`), so neither `Cli` nor `Formats` depends on the other.

## Integration API (for CLI tests and oracle fixture runners)

* `CompiledFilter`: pairs `Silmaril.Formats.Jq.Compiled` with the resolved `Env Lean.Json`.
* `argsObject`, `envOfBindings`: maps CLI `EnvBindings Lean.Json` (`--arg`, `--argjson`,
  `--rawfile`, `--slurpfile`, `--args`, `--jsonargs`) into `Silmaril.Formats.Jq.Env Lean.Json`,
  matching `jq` 1.8.1 `main.c` lines 604–610 (`$ARGS` always overwrites `--arg ARGS ...` while
  keeping `"ARGS"` inside `$ARGS.named`, whereas user `--arg JQ_BUILD_CONFIGURATION ...`
  takes precedence over the default `$JQ_BUILD_CONFIGURATION`).
* `toFilterOutcome`: translates `Silmaril.Formats.Jq.Outcome Lean.Json` into
  `Silmaril.Cli.Jq.FilterOutcome Lean.Json`, preserving the exact ordered output prefix emitted
  before any runtime error.
* `toStreamItem`, `ofStreamItem`, `runFilterStream`: adapts `Cli.Jq.InputEvent Lean.Json`
  to `Silmaril.Formats.Jq.Stream.StreamItem Lean.Json` and delegates stream-aware evaluation
  to `Silmaril.Formats.Jq.Stream.runCompiledStream` (supporting `input`/`inputs`, including
  under `-n`, `-R`, `-Rs`, `-s`, multi-file, and non-`-n` shared cursor).
* `queryEngine (buildConfig := "") : Silmaril.Cli.Jq.JsonCodec.QueryEngine`
  (preserves the pure per-value `runFilter` seam while wiring `runFilterStream := some runFilterStream`
  and `usesStreamPull := fun cf => Silmaril.Formats.Jq.Stream.mayPullStream cf.compiled.expr`).
  Under `-n`, plain filters that do not reference `input`/`inputs` never load files or decode
  stdin (matching `jq` 1.8.1). Remaining narrow divergence: if `input`/`inputs` appears only in
  an untaken branch (e.g. `if false then input else 1 end`), `mayPullStream` conservatively
  returns `true` and `-n` still loads input sources upfront.
* `backend (buildConfig := "") : Silmaril.Cli.Jq.Backend`
* `exec`, `execCmd`, `spec`, `cmd`, `cmdOn`, `stdin`: ready-to-run operational entry points
  and CLI institution sentences at `L3`, `L2`, and `L1`.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Apps.Jq

open Silmaril.Cli
open Silmaril.Cli.Jq
open Silmaril.Cli.Jq.JsonCodec
open Silmaril.Cli.Institution (Level Sen Out1 In2)

/-- A compiled `jq` 1.8.1 filter together with its resolved CLI variable environment. -/
structure CompiledFilter where
  compiled : Silmaril.Formats.Jq.Compiled
  env : Silmaril.Formats.Jq.Env Lean.Json
deriving Inhabited

/-- Construct the `$ARGS` JSON object (`{"positional": [...], "named": {...}}`). -/
def argsObject (b : EnvBindings Lean.Json) : Lean.Json :=
  Lean.Json.mkObj
    [ ("positional", .arr b.positional.toArray),
      ("named", Lean.Json.mkObj b.named) ]

/-- Map CLI `EnvBindings Lean.Json` into `Silmaril.Formats.Jq.Env Lean.Json`, matching `jq`
1.8.1 `main.c` lines 604–610:
1. `$ARGS` is set unconditionally (overriding any `--arg ARGS ...`, while `$ARGS.named`
   retains the user binding);
2. user named bindings (`--arg`, `--argjson`, `--rawfile`, `--slurpfile`);
3. `$JQ_BUILD_CONFIGURATION` fallback (used only if not already bound by the user). -/
def envOfBindings (buildConfig : String) (b : EnvBindings Lean.Json) :
    Silmaril.Formats.Jq.Env Lean.Json :=
  { bindings :=
      ("ARGS", argsObject b) :: b.named ++ [("JQ_BUILD_CONFIGURATION", .str buildConfig)] }

/-- Translate a `Silmaril.Formats.Jq.Outcome Lean.Json` into a CLI `FilterOutcome Lean.Json`,
preserving all ordered outputs emitted before any runtime error. -/
def toFilterOutcome (o : Silmaril.Formats.Jq.Outcome Lean.Json) : FilterOutcome Lean.Json :=
  { outputs := o.outputs
    stderr := []
    term :=
      match o.error? with
      | none => .done
      | some e => .runtimeError e.render }

/-- Compile a `jq` 1.8.1 filter source string with resolved CLI bindings.
Module search paths (`-L`) are accepted at the CLI boundary; `module`/`import`/`include` are
currently rejected at parse time by `Silmaril.Formats.Jq.compile` (yielding CLI exit `3`). -/
def compileFilter (buildConfig : String) (src : String) (b : EnvBindings Lean.Json)
    (_libPaths : List String) : Except String CompiledFilter :=
  match Silmaril.Formats.Jq.compile src with
  | .ok c => .ok { compiled := c, env := envOfBindings buildConfig b }
  | .error err => .error (err.render ++ "\n")

/-- Translate a CLI `InputEvent Lean.Json` into a `Formats.Jq.Stream.StreamItem Lean.Json`. -/
def toStreamItem : InputEvent Lean.Json → Silmaril.Formats.Jq.Stream.StreamItem Lean.Json
  | .value v => .value v
  | .parseError msg => .parseError msg

/-- Translate a `Formats.Jq.Stream.StreamItem Lean.Json` back into a CLI `InputEvent Lean.Json`. -/
def ofStreamItem : Silmaril.Formats.Jq.Stream.StreamItem Lean.Json → InputEvent Lean.Json
  | .value v => .value v
  | .parseError msg => .parseError msg

/-- Stream-aware filter execution threading the remaining `InputEvent Lean.Json` cursor
through `Silmaril.Formats.Jq.Stream.runCompiledStream` (enables `input`/`inputs`). -/
def runFilterStream (cf : CompiledFilter) (v : Lean.Json)
    (rem : List (InputEvent Lean.Json)) :
    FilterOutcome Lean.Json × List (InputEvent Lean.Json) :=
  let res := Silmaril.Formats.Jq.Stream.runCompiledStream
    cf.compiled v (rem.map toStreamItem) cf.env
  (toFilterOutcome res.outcome, res.rest.map ofStreamItem)

/-- Concrete `QueryEngine` backed by `Silmaril.Formats.Jq` over `Lean.Json`.
Preserves the pure per-value `runFilter` seam while wiring `runFilterStream` for `input`/`inputs`,
gated conservatively by `Silmaril.Formats.Jq.Stream.mayPullStream` so non-pulling `-n` filters
never eagerly open files or decode stdin. -/
def queryEngine (buildConfig : String := "") : QueryEngine where
  Compiled := CompiledFilter
  compile := compileFilter buildConfig
  runFilter cf v := toFilterOutcome (Silmaril.Formats.Jq.runCompiled cf.compiled v cf.env)
  runFilterStream := some runFilterStream
  usesStreamPull cf := Silmaril.Formats.Jq.Stream.mayPullStream cf.compiled.expr
  buildConfig := buildConfig

/-- Concrete `Silmaril.Cli.Jq.Backend` combining `Silmaril.Formats.Jq` with
`Silmaril.Cli.Jq.JsonCodec`. -/
def backend (buildConfig : String := "") : Backend :=
  mkBackend (queryEngine buildConfig)

/-- Full operational CLI execution of `jq` 1.8.1 via the `Formats.Jq` + `JsonCodec` bridge. -/
def exec (tty : TtyCtx := TtyCtx.pipes) (conv : PathConv) (i : Input)
    (buildConfig : String := "") : Silmaril.Cli.Jq.Outcome :=
  Silmaril.Cli.Jq.exec (backend buildConfig) tty conv i

/-- `L2` operational CLI execution (no files or environment variables). -/
def execCmd (tty : TtyCtx := TtyCtx.pipes) (a : In2)
    (buildConfig : String := "") : Silmaril.Cli.Jq.Outcome :=
  Silmaril.Cli.Jq.execCmd (backend buildConfig) tty a

/-- `L3` CLI institution specification for the bridged `jq` 1.8.1 implementation. -/
def spec (tty : TtyCtx := TtyCtx.pipes) (conv : PathConv) (D : Dom := Dom.all)
    (buildConfig : String := "") : Spec :=
  Silmaril.Cli.Jq.spec (backend buildConfig) tty conv D

/-- `L2` CLI institution sentence for the bridged `jq` 1.8.1 implementation. -/
def cmd (tty : TtyCtx := TtyCtx.pipes) (buildConfig : String := "") : Sen Level.command.sig :=
  Silmaril.Cli.Jq.cmd (backend buildConfig) tty

/-- `L2` CLI institution sentence on a domain `D2`. -/
def cmdOn (tty : TtyCtx := TtyCtx.pipes) (D2 : In2 → Prop) (buildConfig : String := "") :
    Sen Level.command.sig :=
  Silmaril.Cli.Jq.cmdOn (backend buildConfig) tty D2

/-- `L1` CLI institution sentence (bare `jq` stdin-to-stdout default `.`). -/
def stdin (tty : TtyCtx := TtyCtx.pipes) (buildConfig : String := "") : Sen Level.stream.sig :=
  Silmaril.Cli.Jq.stdin (backend buildConfig) tty

end Silmaril.Apps.Jq
