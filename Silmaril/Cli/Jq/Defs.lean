module

public import Silmaril.Cli.Institution.Defs

/-!
# The `jq` 1.8.1 CLI specification

A formal specification of the `jq` 1.8.1 command-line interface (`src/main.c` at tag `jq-1.8.1`)
in the CLI institution (`Silmaril.Cli.Institution`).

The specification is intentionally separated into four layers so that it can be audited and used
independently of any particular `jq` query evaluator or JSON library:

1. **Invocation & lexical argument parsing** (`TtyCtx`, `PathConv`, `parseArgs`):
   exact `jq` 1.8.1 option scanning (`isOptish`, `--` termination, short-option clustering,
   attached vs. separate `-L`, first-wins named variable bindings, `--args`/`--jsonargs`
   positional mode switching, early-exit info flags `-h`/`-V`/`--build-configuration`/`--run-tests`,
   and usage errors).
2. **Normalization into typed modes** (`normalize`, `Action`, `RunPlan`, `InputMode`, `OutputMode`,
   `FilterSource`, `ExitStatusMode`): resolves option interactions and environment precedence
   (`-M` overrides `-C`, `-C` overrides `NO_COLOR`, non-empty `NO_COLOR` disables TTY color;
   last-wins indentation across `-c`, `--tab`, `--indent`; `-r`/`-j`/`--raw-output0`/`-a`
   interactions; `-R` overriding `--stream`/`--stream-errors`; default `.` filter on non-TTY
   invocations).
3. **Parameterized filter backend & operational execution** (`Backend`, `exec`, `computeExitCode`):
   parameterizes JSON value representation, JSON/stream/raw input reading, filter compilation and
   evaluation, and value formatting, while fixing the CLI control flow, file resolution, `--seq`
   non-fatal parse errors, `--raw-output0` NUL-byte rejection, multi-input `-e` exit-status
   tracking, and exit codes `0..5` plus `halt`/`halt_error`.
4. **CLI Institution sentences** (`Dom`, `spec`, `cmd`, `cmdOn`, `stdin`):
   exposes the specification at `L3` (`Silmaril.Cli.Spec`), `L2` (`Level.command`), and `L1`
   (`Level.stream`), with level-transfer laws proved in `Silmaril.Cli.Jq.Thms`.

See `modelingMatrix` for the explicit inventory of modeled, parameterized, and intentionally
unmodeled behaviors.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Cli.Jq

open Silmaril.Cli
open Silmaril.Cli.Institution (Level Sen Out1 In2)

/-! ## Version and defaults -/

/-- The pinned `jq` CLI specification version. -/
def jqVersion : String := "1.8.1"

/-- Default module search paths when `-L` / `--library-path` is not given (`main.c`). -/
def defaultLibraryPaths : List String :=
  ["~/.jq", "$ORIGIN/../lib/jq", "$ORIGIN/../lib"]

/-! ## Terminal and path context -/

/-- Terminal attachment of standard streams, which affects default colorization (`stdoutIsTty`)
and the implicit `.` filter when no filter argument is given (`!stdinIsTty || !stdoutIsTty`). -/
structure TtyCtx where
  stdinIsTty : Bool := false
  stdoutIsTty : Bool := false
deriving DecidableEq, Repr, Inhabited

namespace TtyCtx

/-- Non-interactive pipes (the default in `Silmaril.Cli.Institution`). -/
def pipes : TtyCtx := { stdinIsTty := false, stdoutIsTty := false }

/-- Both stdin and stdout attached to a terminal. -/
def interactive : TtyCtx := { stdinIsTty := true, stdoutIsTty := true }

end TtyCtx

/-- Maps a CLI file path string to a rooted path in `Silmaril.Cli.Input.fs`. -/
abbrev PathConv : Type := String → Option FPath

/-! ## Explicit modeling scope -/

/-- Classification of each `jq` 1.8.1 CLI feature in this specification. -/
inductive ModelingStatus where
  /-- Modeled directly in the CLI parser, normalizer, and execution engine. -/
  | modeled
  /-- Modeled at the CLI boundary; semantics delegated to `Backend`. -/
  | parameterized
  /-- Intentionally not modeled (option may still be parsed and recorded). -/
  | notModeled
deriving DecidableEq, Repr, Inhabited

/-- One entry in the explicit modeling scope matrix. -/
structure FeatureEntry where
  feature : String
  status : ModelingStatus
  notes : String
deriving DecidableEq, Repr, Inhabited

/-- Explicit inventory of supported, parameterized, and intentionally unmodeled `jq` 1.8.1
CLI behaviors. -/
def modelingMatrix : List FeatureEntry :=
  [ ⟨"Option lexical rules (isoptish, --, short clusters, -Ldir)", .modeled,
      "Exact jq 1.8.1 main.c loop: '-' and '-1' are non-options; '--' ends options."⟩,
    ⟨"Early-exit info flags (-h/--help, -V/--version, --build-configuration)", .modeled,
      "Exit 0 immediately during option scan before later errors or missing-filter check."⟩,
    ⟨"Input mode flags (-n, -R, -s, --stream, --stream-errors, --seq)", .modeled,
      "Option normalization only: classifies flags into InputMode (-R overrides --stream/--stream-errors; -n feeds null). Does NOT implement JSON, --stream, or --seq codecs."⟩,
    ⟨"Output formatting flags (-c, --tab, --indent, -r, -j, --raw-output0, -a, -S, -C, -M)",
      .modeled,
      "Option normalization only: exact precedence (-M > -C > NO_COLOR > tty; last-wins indent; -r -a → rawAscii). Does NOT implement JSON/ANSI formatting codecs."⟩,
    ⟨"Variable bindings (--arg, --argjson, --rawfile, --slurpfile) and --args/--jsonargs",
      .modeled,
      "First-wins deduplication by variable name; --args/--jsonargs switch positional mode."⟩,
    ⟨"Filter source (-f/--from-file and default '.' on non-TTY)", .modeled,
      "Implicit '.' when no filter and !stdinIsTty || !stdoutIsTty; TTY without filter exits 2."⟩,
    ⟨"Exit status (-e/--exit-status, codes 0..5, multi-input last_result, halt/halt_error)",
      .modeled,
      "Multi-input empty output preserves prior last_result; exact exit code mapping verified against pinned jq."⟩,
    ⟨"JSON, --stream, --stream-errors, --seq, and output formatting codecs",
      .parameterized,
      "Delegated to Backend.parseJson, Backend.loadSlurpFile, Backend.readInputs, and Backend.formatValue; option normalization alone does not implement any codec."⟩,
    ⟨"Filter compilation and per-value evaluation",
      .parameterized,
      "Delegated to Backend.compile and Backend.runFilter so CLI spec is independent of jq query semantics."⟩,
    ⟨"Cross-input pull (jq input/inputs builtins, including under -n)",
      .parameterized,
      "Optional stream-aware seam Backend.runFilterStream threads remaining InputEvents. When runFilterStream = none, per-value Backend.runFilter excludes input/inputs pull."⟩,
    ⟨"$JQ_COLORS validation and build-configuration text", .parameterized,
      "Invalid $JQ_COLORS writes a non-fatal warning to stderr via Backend.validateJqColors."⟩,
    ⟨"Cross-input mutable state or side effects beyond input/inputs and stderr/debug",
      .notModeled,
      "Excluded by the pure Backend interface; only input-stream consumption and stderr bytes are modeled."⟩,
    ⟨"--run-tests internal test suite", .notModeled,
      "Parsed into Action.runTests with remaining argv; test runner is out of CLI spec scope."⟩,
    ⟨"--debug-dump-disasm, --debug-trace, --debug-trace=all output", .notModeled,
      "Parsed and recorded in DebugOpts; disassembly/trace output format is not modeled."⟩,
    ⟨"-b/--binary (Windows _setmode) and Win32 UTF-16 wmain", .notModeled,
      "Flag is accepted and recorded in DebugOpts.binaryMode; POSIX byte streams assumed."⟩,
    ⟨"--unbuffered flush timing", .notModeled,
      "Recorded in OutputMode.unbuffered; Silmaril.Cli.Obs observes terminating runs' stdout."⟩,
    ⟨"stdout write/close refusal (ferror/fclose)", .notModeled,
      "Modeled at the institution level via Spec.orRefused rather than inside exec."⟩,
    ⟨"OS/runtime details (setlocale, OpenBSD pledge, Oniguruma depth limit, realpath symlinks)",
      .notModeled,
      "Platform-specific runtime hardening and symlink canonicalization are outside CLI scope."⟩ ]

/-! ## Typed normalized modes -/

/-- Indentation mode for JSON output.
Note: in `jq` 1.8.1, `--indent 0` is pretty-printed with 0 spaces (newlines kept), `--indent -1`
sets the tab flag (same as `--tab`), and `-c` disables pretty printing (compact). -/
inductive IndentMode where
  | compact
  | spaces (n : Fin 8)
  | tab
deriving DecidableEq, Repr, Inhabited

/-- How top-level string results are emitted.
In `jq` 1.8.1 (`main.c`), `-r` combined with `-a` dumps strings via `jv_dumpf(..., JV_PRINT_ASCII)`,
which emits a JSON-quoted ASCII string rather than raw unquoted text. -/
inductive StringMode where
  | json
  | raw
  | rawAscii
deriving DecidableEq, Repr, Inhabited

/-- Record separator written after each output value. -/
inductive Separator where
  | newline
  | none
  | nul
deriving DecidableEq, Repr, Inhabited

/-- Normalized input reading mode (flag classification only; codecs are supplied by `Backend`). -/
inductive InputMode where
  /-- `-n`: run filter once with `null`; `rawInput`/`slurp`/`stream`/`streamErrors`/`seq`
  still configure the underlying parser for `input`/`inputs` via `InputMode.pullMode`. -/
  | nullInput (rawInput : Bool) (slurp : Bool) (stream : Bool) (streamErrors : Bool) (seq : Bool)
  /-- `-R` (without `-s`): each line is a string; `--stream`/`--stream-errors` ignored. -/
  | rawLines
  /-- `-R -s`: entire input stream as one string; `--stream`/`--stream-errors` ignored. -/
  | rawSlurp
  /-- Standard JSON value stream (optionally RFC 7464 `--seq`). -/
  | jsonValues (seq : Bool)
  /-- `-s`: all JSON values slurped into one array (optionally `--seq`). -/
  | jsonSlurp (seq : Bool)
  /-- `--stream` / `--stream-errors`: streaming JSON `[path, leaf]` / `[path]` events. -/
  | jsonStream (streamErrors : Bool) (seq : Bool)
  /-- `-s` with `--stream` / `--stream-errors`: slurp streaming events into one array. -/
  | jsonStreamSlurp (streamErrors : Bool) (seq : Bool)
deriving DecidableEq, Repr, Inhabited

/-- Whether the input mode enables streaming JSON parsing. -/
def InputMode.isStreaming : InputMode → Bool
  | .nullInput raw _ s _ _ => !raw && s
  | .jsonStream _ _ | .jsonStreamSlurp _ _ => true
  | .rawLines | .rawSlurp | .jsonValues _ | .jsonSlurp _ => false

/-- Whether the input mode enables RFC 7464 `application/json-seq` (non-fatal parse errors). -/
def InputMode.isSeq : InputMode → Bool
  | .nullInput raw _ _ _ seq => !raw && seq
  | .jsonValues seq | .jsonSlurp seq | .jsonStream _ seq | .jsonStreamSlurp _ seq => seq
  | .rawLines | .rawSlurp => false

/-- The underlying stream parser mode used by `input`/`inputs` pull (`main.c` lines 633–639).
For non-`-n` modes this is the mode itself; for `-n`, it resolves the `-R`/`-s`/`--stream`/`--seq`
flags that still configure `input_state`. -/
def InputMode.pullMode : InputMode → InputMode
  | .nullInput rawInput slurp stream streamErrors seq =>
    if rawInput then
      if slurp then .rawSlurp else .rawLines
    else if stream || streamErrors then
      if slurp then .jsonStreamSlurp streamErrors seq else .jsonStream streamErrors seq
    else
      if slurp then .jsonSlurp seq else .jsonValues seq
  | other => other

/-- Normalized output formatting configuration. -/
structure OutputMode where
  indent : IndentMode := .spaces ⟨2, by decide⟩
  stringMode : StringMode := .json
  separator : Separator := .newline
  sortKeys : Bool := false
  asciiOutput : Bool := false
  colorOutput : Bool := false
  seqOutput : Bool := false
  unbuffered : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- Where the `jq` filter source comes from. -/
inductive FilterSource where
  | inline (source : String)
  | fromFile (path : String)
  | defaultIdentity
deriving DecidableEq, Repr, Inhabited

/-- A named variable binding (`--arg`, `--argjson`, `--rawfile`, `--slurpfile`). -/
inductive VarBinding where
  | arg (name value : String)
  | argJson (name rawJson : String)
  | rawFile (name path : String)
  | slurpFile (name path : String)
deriving DecidableEq, Repr, Inhabited

/-- The bound variable name of a `VarBinding`. -/
def VarBinding.name : VarBinding → String
  | .arg n _ | .argJson n _ | .rawFile n _ | .slurpFile n _ => n

/-- A positional argument supplied under `--args` or `--jsonargs`. -/
inductive PositionalArg where
  | string (value : String)
  | json (rawJson : String)
deriving DecidableEq, Repr, Inhabited

/-- Where input data is read from. -/
inductive InputSources where
  | stdin
  | files (paths : List String)
deriving DecidableEq, Repr, Inhabited

/-- Exit status mode (`-e` / `--exit-status`). -/
inductive ExitStatusMode where
  | normal
  | exitStatus
deriving DecidableEq, Repr, Inhabited

/-- Debugging and platform-specific flags recorded during parsing. -/
structure DebugOpts where
  dumpDisasm : Bool := false
  trace : Bool := false
  traceAll : Bool := false
  binaryMode : Bool := false
deriving DecidableEq, Repr, Inhabited

/-! ## Raw argument parsing (`jq` 1.8.1 `main.c`) -/

/-- Raw flags and operands accumulated during `jq`'s single-pass `argv` scan. -/
structure RawFlags where
  slurp : Bool := false
  rawInput : Bool := false
  nullInput : Bool := false
  rawOutput : Bool := false
  rawOutput0 : Bool := false
  rawNoLf : Bool := false
  asciiOutput : Bool := false
  colorOutput : Bool := false
  noColorOutput : Bool := false
  sortKeys : Bool := false
  fromFile : Bool := false
  unbuffered : Bool := false
  exitStatus : Bool := false
  seq : Bool := false
  stream : Bool := false
  streamErrors : Bool := false
  indent : IndentMode := .spaces ⟨2, by decide⟩
  debug : DebugOpts := {}
  libPathsSet : Bool := false
  libPaths : List String := []
  program : Option String := none
  bindings : List VarBinding := []
  positionals : List PositionalArg := []
  files : List String := []
deriving DecidableEq, Repr, Inhabited

/-- Syntactic CLI argument errors detected during `parseArgs`. -/
inductive ParseError where
  | unknownShort (c : Char)
  | unknownLong (name : String)
  | missingArg (opt : String)
  | invalidIndent (raw : String)
deriving DecidableEq, Repr, Inhabited

/-- Result of scanning `argv` (without `argv[0]`). -/
inductive ParseResult where
  | help
  | version
  | buildConfiguration
  | runTests (rest : List String)
  | parsed (raw : RawFlags)
  | error (err : ParseError)
deriving DecidableEq, Repr, Inhabited

/-- Positional argument collection mode after `<jq filter>`. -/
inductive PosArgMode where
  | files
  | strings
  | json
deriving DecidableEq

/-- ASCII alphabetic check matching C-locale `isalpha` in `jq`'s `isoptish`. -/
def isAsciiAlpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- `jq`'s `isoptish`: starts with `--` or `-` followed by an ASCII letter.
Notably, `"-"` and `"-1"` are NOT optish. -/
def isOptish (s : String) : Bool :=
  match s.toList with
  | '-' :: '-' :: _ => true
  | '-' :: c :: _ => isAsciiAlpha c
  | _ => false

/-- Parse decimal digits into a natural number, returning `none` if empty or non-digit. -/
def parseDecDigits : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
    if '0' ≤ c && c ≤ '9' then
      parseDecDigits cs (acc * 10 + (c.toNat - '0'.toNat))
    else
      none

/-- Parse the argument to `--indent` (integer in `[-1, 7]`, no leading whitespace).
Matches `main.c`: `-1` selects tab indentation, `0..7` selects `n` spaces. -/
def parseIndent (s : String) : Option IndentMode :=
  match s.toList with
  | '-' :: c :: cs =>
    match parseDecDigits (c :: cs) 0 with
    | some 0 => some (.spaces ⟨0, by decide⟩)
    | some 1 => some .tab
    | _ => none
  | '+' :: c :: cs =>
    match parseDecDigits (c :: cs) 0 with
    | some n => if h : n < 8 then some (.spaces ⟨n, h⟩) else none
    | none => none
  | c :: cs =>
    match parseDecDigits (c :: cs) 0 with
    | some n => if h : n < 8 then some (.spaces ⟨n, h⟩) else none
    | none => none
  | [] => none

/-- First-wins insertion of a named binding (`!jv_object_has` in `main.c`). -/
def addBinding (bs : List VarBinding) (b : VarBinding) : List VarBinding :=
  if bs.any (fun existing => existing.name == b.name) then bs else bs ++ [b]

/-- Append a library search path (`-L` / `--library-path`). -/
def addLibPath (raw : RawFlags) (dir : String) : RawFlags :=
  { raw with libPathsSet := true, libPaths := raw.libPaths ++ [dir] }

/-- Result of scanning a short-option cluster `-abc`. -/
inductive ShortStep where
  | done (raw : RawFlags)
  | needLibDir (raw : RawFlags)
  | immediate (res : ParseResult)

def parseShortCluster (raw : RawFlags) : List Char → ShortStep
  | [] => .done raw
  | c :: cs =>
    match c with
    | 's' => parseShortCluster { raw with slurp := true } cs
    | 'r' => parseShortCluster { raw with rawOutput := true } cs
    | 'j' => parseShortCluster { raw with rawOutput := true, rawNoLf := true } cs
    | 'c' => parseShortCluster { raw with indent := .compact } cs
    | 'C' => parseShortCluster { raw with colorOutput := true } cs
    | 'M' => parseShortCluster { raw with noColorOutput := true } cs
    | 'a' => parseShortCluster { raw with asciiOutput := true } cs
    | 'S' => parseShortCluster { raw with sortKeys := true } cs
    | 'R' => parseShortCluster { raw with rawInput := true } cs
    | 'n' => parseShortCluster { raw with nullInput := true } cs
    | 'f' => parseShortCluster { raw with fromFile := true } cs
    | 'b' => parseShortCluster { raw with debug := { raw.debug with binaryMode := true } } cs
    | 'e' => parseShortCluster { raw with exitStatus := true } cs
    | 'h' => .immediate .help
    | 'V' => .immediate .version
    | 'L' =>
      match cs with
      | [] => .needLibDir raw
      | _ => .done (addLibPath raw (String.ofList cs))
    | other => .immediate (.error (.unknownShort other))

def parseLoop (raw : RawFlags) (argsDone : Bool) (posMode : PosArgMode) :
    List String → ParseResult
  | [] => .parsed raw
  | tok :: rest =>
    if argsDone || !isOptish tok then
      match raw.program with
      | none => parseLoop { raw with program := some tok } argsDone posMode rest
      | some _ =>
        match posMode with
        | .strings =>
          parseLoop { raw with positionals := raw.positionals ++ [.string tok] }
            argsDone posMode rest
        | .json =>
          parseLoop { raw with positionals := raw.positionals ++ [.json tok] }
            argsDone posMode rest
        | .files =>
          parseLoop { raw with files := raw.files ++ [tok] } argsDone posMode rest
    else
      match tok.toList with
      | ['-', '-'] => parseLoop raw true posMode rest
      | '-' :: '-' :: longChars =>
        match tok with
        | "--slurp" => parseLoop { raw with slurp := true } argsDone posMode rest
        | "--raw-output" => parseLoop { raw with rawOutput := true } argsDone posMode rest
        | "--raw-output0" =>
          parseLoop { raw with rawOutput := true, rawNoLf := true, rawOutput0 := true }
            argsDone posMode rest
        | "--join-output" =>
          parseLoop { raw with rawOutput := true, rawNoLf := true } argsDone posMode rest
        | "--compact-output" =>
          parseLoop { raw with indent := .compact } argsDone posMode rest
        | "--color-output" => parseLoop { raw with colorOutput := true } argsDone posMode rest
        | "--monochrome-output" =>
          parseLoop { raw with noColorOutput := true } argsDone posMode rest
        | "--ascii-output" => parseLoop { raw with asciiOutput := true } argsDone posMode rest
        | "--unbuffered" => parseLoop { raw with unbuffered := true } argsDone posMode rest
        | "--sort-keys" => parseLoop { raw with sortKeys := true } argsDone posMode rest
        | "--raw-input" => parseLoop { raw with rawInput := true } argsDone posMode rest
        | "--null-input" => parseLoop { raw with nullInput := true } argsDone posMode rest
        | "--from-file" => parseLoop { raw with fromFile := true } argsDone posMode rest
        | "--binary" =>
          parseLoop { raw with debug := { raw.debug with binaryMode := true } }
            argsDone posMode rest
        | "--tab" => parseLoop { raw with indent := .tab } argsDone posMode rest
        | "--seq" => parseLoop { raw with seq := true } argsDone posMode rest
        | "--stream" => parseLoop { raw with stream := true } argsDone posMode rest
        | "--stream-errors" =>
          parseLoop { raw with stream := true, streamErrors := true } argsDone posMode rest
        | "--exit-status" => parseLoop { raw with exitStatus := true } argsDone posMode rest
        | "--args" => parseLoop raw argsDone .strings rest
        | "--jsonargs" => parseLoop raw argsDone .json rest
        | "--debug-dump-disasm" =>
          parseLoop { raw with debug := { raw.debug with dumpDisasm := true } }
            argsDone posMode rest
        | "--debug-trace=all" =>
          parseLoop { raw with debug := { raw.debug with traceAll := true } }
            argsDone posMode rest
        | "--debug-trace" =>
          parseLoop { raw with debug := { raw.debug with trace := true } }
            argsDone posMode rest
        | "--help" => .help
        | "--version" => .version
        | "--build-configuration" => .buildConfiguration
        | "--run-tests" => .runTests rest
        | "--library-path" =>
          match rest with
          | dir :: rest' => parseLoop (addLibPath raw dir) argsDone posMode rest'
          | [] => .error (.missingArg "--library-path")
        | "--indent" =>
          match rest with
          | val :: rest' =>
            match parseIndent val with
            | some ind => parseLoop { raw with indent := ind } argsDone posMode rest'
            | none => .error (.invalidIndent val)
          | [] => .error (.missingArg "--indent")
        | "--arg" =>
          match rest with
          | varName :: val :: rest' =>
            parseLoop { raw with bindings := addBinding raw.bindings (.arg varName val) }
              argsDone posMode rest'
          | _ => .error (.missingArg "--arg")
        | "--argjson" =>
          match rest with
          | varName :: val :: rest' =>
            parseLoop { raw with bindings := addBinding raw.bindings (.argJson varName val) }
              argsDone posMode rest'
          | _ => .error (.missingArg "--argjson")
        | "--rawfile" =>
          match rest with
          | varName :: path :: rest' =>
            parseLoop { raw with bindings := addBinding raw.bindings (.rawFile varName path) }
              argsDone posMode rest'
          | _ => .error (.missingArg "--rawfile")
        | "--slurpfile" =>
          match rest with
          | varName :: path :: rest' =>
            parseLoop { raw with bindings := addBinding raw.bindings (.slurpFile varName path) }
              argsDone posMode rest'
          | _ => .error (.missingArg "--slurpfile")
        | _ => .error (.unknownLong (String.ofList longChars))
      | '-' :: shortChars =>
        match parseShortCluster raw shortChars with
        | .done raw' => parseLoop raw' argsDone posMode rest
        | .needLibDir raw' =>
          match rest with
          | dir :: rest' => parseLoop (addLibPath raw' dir) argsDone posMode rest'
          | [] => .error (.missingArg "-L")
        | .immediate res => res
      | _ => .parsed raw

/-- Parse `jq` 1.8.1 command-line arguments (without `argv[0]`). -/
def parseArgs (args : List String) : ParseResult :=
  parseLoop {} false .files args

/-! ## Normalization -/

/-- Usage error after argument parsing and normalization (always exits `2`). -/
inductive UsageError where
  | parse (err : ParseError)
  | missingFilter
deriving DecidableEq, Repr, Inhabited

/-- Fully normalized execution plan for a `jq` invocation. -/
structure RunPlan where
  filter : FilterSource
  inputMode : InputMode
  outputMode : OutputMode
  exitStatus : ExitStatusMode
  bindings : List VarBinding
  positionals : List PositionalArg
  inputSources : InputSources
  libPaths : List String
  debug : DebugOpts
deriving DecidableEq, Repr, Inhabited

/-- Normalized top-level CLI action. -/
inductive Action where
  | help
  | version
  | buildConfiguration
  | runTests (rest : List String)
  | run (plan : RunPlan)
  | usageError (err : UsageError)
deriving DecidableEq, Repr, Inhabited

/-- Exact color resolution from `jq` 1.8.1 `main.c`:
1. Start with `tty.stdoutIsTty`.
2. Non-empty `NO_COLOR` disables default TTY color (empty `NO_COLOR=""` does not).
3. `-C` (`colorFlag`) enables color.
4. `-M` (`noColorFlag`) disables color (always overrides `-C`, regardless of flag order). -/
def resolveColor (tty : TtyCtx) (noColorEnv : Option String)
    (colorFlag noColorFlag : Bool) : Bool :=
  let base :=
    if tty.stdoutIsTty then
      match noColorEnv with
      | some s => s == ""
      | none => true
    else
      false
  let withC := if colorFlag then true else base
  if noColorFlag then false else withC

/-- Resolve top-level string emission mode (`-r`, `-a`). -/
def resolveStringMode (rawOutput asciiOutput : Bool) : StringMode :=
  if rawOutput then
    if asciiOutput then .rawAscii else .raw
  else
    .json

/-- Resolve output record separator (`-j`, `--raw-output0`). -/
def resolveSeparator (rawNoLf rawOutput0 : Bool) : Separator :=
  if rawOutput0 then .nul
  else if rawNoLf then .none
  else .newline

/-- Resolve normalized input mode (`-n`, `-R`, `-s`, `--stream`, `--stream-errors`, `--seq`).
This classifies CLI flags only; streaming/JSON/raw codecs are supplied by `Backend.readInputs`. -/
def resolveInputMode (nullInput rawInput slurp stream streamErrors seq : Bool) : InputMode :=
  if nullInput then
    .nullInput rawInput slurp (stream || streamErrors) streamErrors seq
  else if rawInput then
    if slurp then .rawSlurp else .rawLines
  else if stream || streamErrors then
    if slurp then .jsonStreamSlurp streamErrors seq else .jsonStream streamErrors seq
  else
    if slurp then .jsonSlurp seq else .jsonValues seq

/-- Resolve normalized `OutputMode` from raw flags, TTY context, and `NO_COLOR`. -/
def resolveOutputMode (raw : RawFlags) (tty : TtyCtx) (noColorEnv : Option String) : OutputMode where
  indent := raw.indent
  stringMode := resolveStringMode raw.rawOutput raw.asciiOutput
  separator := resolveSeparator raw.rawNoLf raw.rawOutput0
  sortKeys := raw.sortKeys
  asciiOutput := raw.asciiOutput
  colorOutput := resolveColor tty noColorEnv raw.colorOutput raw.noColorOutput
  seqOutput := raw.seq
  unbuffered := raw.unbuffered

/-- Resolve the filter source: explicit inline/`-f`, implicit `.` on non-TTY, or `none`. -/
def resolveFilterSource (raw : RawFlags) (tty : TtyCtx) : Option FilterSource :=
  match raw.program with
  | some p => some (if raw.fromFile then .fromFile p else .inline p)
  | none =>
    if !raw.fromFile && (!tty.stdoutIsTty || !tty.stdinIsTty) then
      some .defaultIdentity
    else
      none

/-- Normalize a `ParseResult` into a typed `Action`. -/
def normalize (tty : TtyCtx) (noColorEnv : Option String) : ParseResult → Action
  | .help => .help
  | .version => .version
  | .buildConfiguration => .buildConfiguration
  | .runTests rest => .runTests rest
  | .error err => .usageError (.parse err)
  | .parsed raw =>
    match resolveFilterSource raw tty with
    | none => .usageError .missingFilter
    | some filter =>
      .run {
        filter := filter
        inputMode := resolveInputMode raw.nullInput raw.rawInput raw.slurp
          raw.stream raw.streamErrors raw.seq
        outputMode := resolveOutputMode raw tty noColorEnv
        exitStatus := if raw.exitStatus then .exitStatus else .normal
        bindings := raw.bindings
        positionals := raw.positionals
        inputSources := if raw.files.isEmpty then .stdin else .files raw.files
        libPaths := if raw.libPathsSet then raw.libPaths else defaultLibraryPaths
        debug := raw.debug
      }

/-! ## Exit status and multi-input tracking -/

/-- Internal return code matching `jq` 1.8.1's `JQ_OK*` / `JQ_ERROR_*` enum. -/
inductive RetCode where
  | ok
  | nullOrFalse
  | systemError
  | compileError
  | noOutput
  | runtimeError
  | halt (code : Int)
deriving DecidableEq, Repr, Inhabited

/-- Last observed non-empty filter result across multiple inputs (`last_result` in `main.c`). -/
inductive LastResult where
  | none
  | falsy
  | truthy
deriving DecidableEq, Repr, Inhabited

/-- Convert an integer exit code to a POSIX `ExitCode` (`UInt8`). -/
def intToExitCode (n : Int) : ExitCode :=
  UInt8.ofNat n.natAbs

/-- Exact `jq` 1.8.1 exit status calculation (`main.c` lines 707–716).
Without `-e`, positive error/halt codes exit with that code and non-positive codes exit `0`.
With `-e`, `noOutput` consults `last` (`none → 4`, `falsy → 1`, `truthy → 0`), `nullOrFalse → 1`,
`ok → 0`, errors exit `2`/`3`/`5`, and `halt n` exits `|n|` (with `-4` falling back to `last`). -/
def computeExitCode (mode : ExitStatusMode) (ret : RetCode) (last : LastResult) : ExitCode :=
  match mode with
  | .normal =>
    match ret with
    | .ok | .nullOrFalse | .noOutput => 0
    | .systemError => 2
    | .compileError => 3
    | .runtimeError => 5
    | .halt n => if n > 0 then intToExitCode n else 0
  | .exitStatus =>
    match ret with
    | .ok => 0
    | .nullOrFalse => 1
    | .systemError => 2
    | .compileError => 3
    | .runtimeError => 5
    | .noOutput =>
      match last with
      | .none => 4
      | .falsy => 1
      | .truthy => 0
    | .halt n =>
      if n == -4 then
        match last with
        | .none => 4
        | .falsy => 1
        | .truthy => 0
      else
        intToExitCode n

/-! ## Parameterized backend (integration API) -/

/-- Resolved named and positional `$ARGS` bindings passed to filter compilation. -/
structure EnvBindings (Val : Type) where
  named : List (String × Val) := []
  positional : List Val := []
deriving Repr, Inhabited

/-- One event from the input reader (either a parsed value or a parse error). -/
inductive InputEvent (Val : Type) where
  | value (v : Val)
  | parseError (msg : String)
deriving Repr, DecidableEq

/-- How a single filter invocation terminated after yielding its outputs. -/
inductive FilterTerm where
  | done
  | runtimeError (msg : String)
  | halt (code : Option Int) (errMsg : Option Bytes)
deriving DecidableEq, Repr, Inhabited

/-- Result of running a compiled filter on one input value. -/
structure FilterOutcome (Val : Type) where
  outputs : List Val := []
  stderr : Bytes := []
  term : FilterTerm := .done
deriving Repr, Inhabited

/-- **Integration API for `jq` query semantics.**
Any JSON / `jq` evaluator supplies a `Backend` value to instantiate the `jq` 1.8.1 CLI
specification without creating a dependency from `Silmaril.Cli` on `Silmaril.Formats`. -/
structure Backend : Type 1 where
  /-- Carrier type of JSON values. -/
  Val : Type
  /-- Carrier type of compiled `jq` filters. -/
  Compiled : Type
  /-- The JSON `null` value (used by `-n` / `--null-input`). -/
  nullVal : Val
  /-- True iff the value is JSON `false` or `null` (governs `-e` exit status `1`). -/
  isFalsy : Val → Bool
  /-- Construct a JSON string value (for `--arg` and `--args`). -/
  ofString : String → Val
  /-- Construct a JSON string value from raw file bytes (for `--rawfile`). -/
  loadRawFile : Bytes → Val
  /-- Parse a JSON value from text (for `--argjson` and `--jsonargs`). -/
  parseJson : String → Except String Val
  /-- Parse a file's bytes into a JSON array of values (for `--slurpfile`). -/
  loadSlurpFile : Bytes → Except String Val
  /-- Read input sources (each `(sourceName, bytes)`) under the normalized `InputMode`. -/
  readInputs : InputMode → List (String × Bytes) → Except String (List (InputEvent Val))
  /-- Compile a `jq` filter given source text, resolved bindings, and library search paths. -/
  compile : String → EnvBindings Val → List String → Except String Compiled
  /-- Evaluate a compiled filter on one input value (pure per-value seam; excludes
  `input`/`inputs` pull and cross-input state). -/
  runFilter : Compiled → Val → FilterOutcome Val
  /-- Optional stream-aware filter evaluator supporting `input`/`inputs` pull consumption
  from the remaining `InputEvent` stream (including under `-n`). When `none`, the CLI
  engine invokes `runFilter` per value and excludes `input`/`inputs` pull. -/
  runFilterStream : Option
    (Compiled → Val → List (InputEvent Val) → FilterOutcome Val × List (InputEvent Val)) := none
  /-- Conservative predicate returning `false` only when the compiled filter is guaranteed
  not to invoke `input`/`inputs`. Under `-n`, when `false`, input files/stdin are not
  loaded or decoded (preserving lazy `-n` behavior for plain non-pulling filters). -/
  usesStreamPull : Compiled → Bool := fun _ => true
  /-- Format one output value into bytes under the normalized `OutputMode`
  (including raw string emission, `--raw-output0` NUL check, `--seq` RS prefix, and separator). -/
  formatValue : OutputMode → Val → Except String Bytes
  /-- Build configuration string printed by `--build-configuration`. -/
  buildConfig : String := ""
  /-- Validate `$JQ_COLORS`; `false` emits `"Failed to set $JQ_COLORS\n"` to stderr. -/
  validateJqColors : Option String → Bool := fun _ => true
  /-- Decode `-f` / `--from-file` bytes into filter source text (defaults to UTF-8). -/
  decodeFilter : Bytes → Except String String := fun bs =>
    match String.fromUTF8? ⟨bs.toArray⟩ with
    | some s => .ok s
    | none => .error "invalid UTF-8"

/-! ## Operational execution -/

/-- Observable result of a `jq` CLI execution (stdout, stderr, exit code). -/
structure Outcome where
  stdout : Bytes := []
  stderr : Bytes := []
  exit : ExitCode := 0
deriving DecidableEq, Repr, Inhabited

/-- Help text printed by `-h` / `--help` (and short form on missing filter). -/
def usageHeader : String :=
  "jq - commandline JSON processor [version " ++ jqVersion ++ "]\n"

/-- Format a usage error diagnostic on stderr. -/
def formatUsageError : UsageError → String
  | .missingFilter => usageHeader ++ "For listing the command options, use jq --help.\n"
  | .parse (.unknownShort c) => "jq: Unknown option -" ++ String.ofList [c] ++ "\n"
  | .parse (.unknownLong name) => "jq: Unknown option --" ++ name ++ "\n"
  | .parse (.missingArg opt) => "jq: " ++ opt ++ " takes a parameter\n"
  | .parse (.invalidIndent _) => "jq: --indent takes a number between -1 and 7\n"

/-- Read a file from `Input.fs` through `conv`. -/
def readFile (conv : PathConv) (i : Input) (path : String) : Option Bytes :=
  conv path >>= i.fs

/-- Resolve all named bindings (`--arg`, `--argjson`, `--rawfile`, `--slurpfile`). -/
def resolveBindings (B : Backend) (read : String → Option Bytes) :
    List VarBinding → Except String (List (String × B.Val))
  | [] => .ok []
  | b :: bs =>
    match b with
    | .arg n v => do
      let rest ← resolveBindings B read bs
      .ok ((n, B.ofString v) :: rest)
    | .argJson n raw => do
      let v ← match B.parseJson raw with
        | .ok v => .ok v
        | .error _ => .error "jq: invalid JSON text passed to --argjson\n"
      let rest ← resolveBindings B read bs
      .ok ((n, v) :: rest)
    | .rawFile n path => do
      let some bytes := read path
        | .error ("jq: Bad JSON in --rawfile " ++ n ++ " " ++ path ++ ": Could not open file\n")
      let rest ← resolveBindings B read bs
      .ok ((n, B.loadRawFile bytes) :: rest)
    | .slurpFile n path => do
      let some bytes := read path
        | .error ("jq: Bad JSON in --slurpfile " ++ n ++ " " ++ path ++ ": Could not open file\n")
      let v ← match B.loadSlurpFile bytes with
        | .ok v => .ok v
        | .error msg =>
          .error ("jq: Bad JSON in --slurpfile " ++ n ++ " " ++ path ++ ": " ++ msg ++ "\n")
      let rest ← resolveBindings B read bs
      .ok ((n, v) :: rest)

/-- Resolve all positional arguments (`--args`, `--jsonargs`). -/
def resolvePositionals (B : Backend) :
    List PositionalArg → Except String (List B.Val)
  | [] => .ok []
  | .string s :: ps => do
    let rest ← resolvePositionals B ps
    .ok (B.ofString s :: rest)
  | .json raw :: ps => do
    let v ← match B.parseJson raw with
      | .ok v => .ok v
      | .error _ => .error "jq: invalid JSON text passed to --jsonargs\n"
    let rest ← resolvePositionals B ps
    .ok (v :: rest)

/-- Load all input sources (`stdin` or file list, where `"-"` denotes stdin). -/
def loadInputSources (read : String → Option Bytes) (stdinBytes : Bytes) :
    InputSources → Except String (List (String × Bytes))
  | .stdin => .ok [("<stdin>", stdinBytes)]
  | .files paths => go paths
where
  go : List String → Except String (List (String × Bytes))
    | [] => .ok []
    | p :: ps => do
      let entry ← if p == "-" then
          .ok ("<stdin>", stdinBytes)
        else
          match read p with
          | some bs => .ok (p, bs)
          | none => .error ("jq: Could not open file " ++ p ++ ": No such file or directory\n")
      let rest ← go ps
      .ok (entry :: rest)

/-- Format the outputs of one filter evaluation, returning accumulated stdout, stderr, and
the return code (`noOutput`, `ok`, `nullOrFalse`, or `runtimeError` on format failure). -/
def emitOutputs (B : Backend) (outMode : OutputMode) :
    List B.Val → Bytes → RetCode → (Bytes × Bytes × RetCode)
  | [], outAcc, ret => (outAcc, [], ret)
  | v :: vs, outAcc, _ =>
    match B.formatValue outMode v with
    | .ok chunk =>
      let r := if B.isFalsy v then RetCode.nullOrFalse else RetCode.ok
      emitOutputs B outMode vs (outAcc ++ chunk) r
    | .error msg =>
      (outAcc, utf8 ("jq: error: " ++ msg ++ "\n"), .runtimeError)

/-- Format a `FilterOutcome` into `(stdout, stderr, ret, halted)`. -/
def processOutcome (B : Backend) (outMode : OutputMode) (res : FilterOutcome B.Val) :
    Bytes × Bytes × RetCode × Bool :=
  let (outBytes, fmtErr, emitRet) := emitOutputs B outMode res.outputs [] .noOutput
  match emitRet with
  | .runtimeError => (outBytes, res.stderr ++ fmtErr, .runtimeError, false)
  | _ =>
    match res.term with
    | .done => (outBytes, res.stderr, emitRet, false)
    | .runtimeError msg =>
      (outBytes, res.stderr ++ utf8 ("jq: error: " ++ msg ++ "\n"), .runtimeError, false)
    | .halt code errMsg =>
      let r := match code with | none => RetCode.ok | some c => RetCode.halt c
      let em := match errMsg with | none => [] | some bs => bs
      (outBytes, res.stderr ++ em, r, true)

/-- Execute a compiled filter on one input value via `Backend.runFilter`. -/
def processOne (B : Backend) (outMode : OutputMode) (prog : B.Compiled) (v : B.Val) :
    Bytes × Bytes × RetCode × Bool :=
  processOutcome B outMode (B.runFilter prog v)

/-- Update `LastResult` from a single input's return code (`main.c` lines 663–664). -/
def updateLastResult (last : LastResult) (ret : RetCode) : LastResult :=
  match ret with
  | .ok => .truthy
  | .nullOrFalse => .falsy
  | .halt n =>
    if n == -1 then .falsy
    else if n ≤ 0 && n != -4 then .truthy
    else last
  | .noOutput | .systemError | .compileError | .runtimeError => last

/-- Process a sequence of `InputEvent`s with fuel bounded by the initial event count,
preserving `lastResult` across empty-output inputs, honoring `--seq` non-fatal parse errors,
and threading remaining events through `Backend.runFilterStream` when present. -/
def runEventLoop (B : Backend) (outMode : OutputMode) (seqMode : Bool)
    (prog : B.Compiled) :
    Nat → List (InputEvent B.Val) → Bytes → Bytes → RetCode → LastResult →
    (Bytes × Bytes × RetCode × LastResult)
  | 0, _, outAcc, errAcc, ret, last => (outAcc, errAcc, ret, last)
  | _ + 1, [], outAcc, errAcc, ret, last => (outAcc, errAcc, ret, last)
  | fuel + 1, .value v :: evs, outAcc, errAcc, _, last =>
    let (res, evs') :=
      match B.runFilterStream with
      | some f => f prog v evs
      | none => (B.runFilter prog v, evs)
    let (o, e, r, halted) := processOutcome B outMode res
    let last' := updateLastResult last r
    if halted then
      (outAcc ++ o, errAcc ++ e, r, last')
    else
      runEventLoop B outMode seqMode prog fuel evs' (outAcc ++ o) (errAcc ++ e) r last'
  | fuel + 1, .parseError msg :: evs, outAcc, errAcc, ret, last =>
    if seqMode then
      let warn := utf8 ("jq: ignoring parse error: " ++ msg ++ "\n")
      runEventLoop B outMode seqMode prog fuel evs outAcc (errAcc ++ warn) ret last
    else
      let err := utf8 ("jq: parse error: " ++ msg ++ "\n")
      (outAcc, errAcc ++ err, .runtimeError, last)

/-- Execute a normalized `RunPlan` against a `Backend`, file reader, environment, and stdin. -/
def execRunPlanWith (B : Backend) (read : String → Option Bytes) (jqColors : Option String)
    (stdinBytes : Bytes) (plan : RunPlan) : Outcome :=
  let colorWarn : Bytes :=
    if B.validateJqColors jqColors then []
    else utf8 "Failed to set $JQ_COLORS\n"
  match resolveBindings B read plan.bindings with
  | .error msg => { stderr := colorWarn ++ utf8 msg, exit := 2 }
  | .ok named =>
    match resolvePositionals B plan.positionals with
    | .error msg => { stderr := colorWarn ++ utf8 msg, exit := 2 }
    | .ok positional =>
      let filterSrc : Except String String :=
        match plan.filter with
        | .inline s => .ok s
        | .defaultIdentity => .ok "."
        | .fromFile path =>
          match read path with
          | none => .error ("jq: Could not open file " ++ path ++ ": No such file or directory\n")
          | some bs =>
            match B.decodeFilter bs with
            | .ok s => .ok s
            | .error msg => .error ("jq: Could not decode filter file " ++ path ++ ": " ++ msg ++ "\n")
      match filterSrc with
      | .error msg => { stderr := colorWarn ++ utf8 msg, exit := 2 }
      | .ok src =>
        match B.compile src { named := named, positional := positional } plan.libPaths with
        | .error msg => { stderr := colorWarn ++ utf8 msg, exit := 3 }
        | .ok compiled =>
          match plan.inputMode with
          | .nullInput _ _ _ _ _ =>
            match B.runFilterStream with
            | some f =>
              if B.usesStreamPull compiled then
                match loadInputSources read stdinBytes plan.inputSources with
                | .error msg => { stderr := colorWarn ++ utf8 msg, exit := 2 }
                | .ok sources =>
                  match B.readInputs plan.inputMode.pullMode sources with
                  | .error msg => { stderr := colorWarn ++ utf8 msg, exit := 2 }
                  | .ok events =>
                    let (res, _) := f compiled B.nullVal events
                    let (outB, errB, ret, _) := processOutcome B plan.outputMode res
                    { stdout := outB
                      stderr := colorWarn ++ errB
                      exit := computeExitCode plan.exitStatus ret .none }
              else
                let (outB, errB, ret, _) := processOne B plan.outputMode compiled B.nullVal
                { stdout := outB
                  stderr := colorWarn ++ errB
                  exit := computeExitCode plan.exitStatus ret .none }
            | none =>
              let (outB, errB, ret, _) := processOne B plan.outputMode compiled B.nullVal
              { stdout := outB
                stderr := colorWarn ++ errB
                exit := computeExitCode plan.exitStatus ret .none }
          | _ =>
            match loadInputSources read stdinBytes plan.inputSources with
            | .error msg => { stderr := colorWarn ++ utf8 msg, exit := 2 }
            | .ok sources =>
              match B.readInputs plan.inputMode sources with
              | .error msg => { stderr := colorWarn ++ utf8 msg, exit := 2 }
              | .ok events =>
                let (outB, errB, ret, last) :=
                  runEventLoop B plan.outputMode plan.inputMode.isSeq compiled
                    events.length events [] [] .noOutput .none
                { stdout := outB
                  stderr := colorWarn ++ errB
                  exit := computeExitCode plan.exitStatus ret last }

/-- Execute a normalized `RunPlan` against a `Backend` and `Input`. -/
def execRunPlan (B : Backend) (conv : PathConv) (i : Input) (plan : RunPlan) : Outcome :=
  execRunPlanWith B (readFile conv i) (i.getEnv "JQ_COLORS") i.stdin plan

/-- **Full operational semantics of `jq` 1.8.1** for a given `Backend`, `TtyCtx`, and `PathConv`. -/
def exec (B : Backend) (tty : TtyCtx) (conv : PathConv) (i : Input) : Outcome :=
  match normalize tty (i.getEnv "NO_COLOR") (parseArgs i.args) with
  | .help => { stdout := utf8 usageHeader, exit := 0 }
  | .version => { stdout := utf8 ("jq-" ++ jqVersion ++ "\n"), exit := 0 }
  | .buildConfiguration => { stdout := utf8 (B.buildConfig ++ "\n"), exit := 0 }
  | .runTests _ => { stderr := utf8 "jq: --run-tests is not modeled\n", exit := 2 }
  | .usageError err => { stderr := utf8 (formatUsageError err), exit := 2 }
  | .run plan => execRunPlan B conv i plan

/-- `L2` execution: no environment variables and no files. -/
def execCmd (B : Backend) (tty : TtyCtx) (a : In2) : Outcome :=
  exec B tty (fun _ => none) (Level.command.embed a)

/-- Project an `Outcome` to an `L2` `Spec.Out`. -/
def outOf (r : Outcome) : Spec.Out :=
  { stdout := r.stdout, stderr := r.stderr, exit := r.exit }

/-! ## CLI Institution specifications (`L3`, `L2`, `L1`) -/

/-- A domain of `L3` invocations. -/
abbrev Dom : Type := Input → Prop

namespace Dom

/-- Every invocation. -/
def all : Dom := fun _ => True

/-- No arguments: stdin filtered through default `.` (when non-TTY). -/
def stdin : Dom := fun i => i.args = []

/-- Invocations with an empty filesystem. -/
def noFiles : Dom := fun i => i.fs = Fs.empty

/-- Invocations that parse as an early-exit info option (`-h`, `-V`, `--build-configuration`). -/
def infoOnly : Dom := fun i =>
  match parseArgs i.args with
  | .help | .version | .buildConfiguration => True
  | _ => False

end Dom

/-- **`L3`: the `jq` 1.8.1 CLI specification on a domain `D`**: stdout, stderr, and exit code
match `exec B tty conv i`, and no file is modified (`jq` is read-only). -/
def spec (B : Backend) (tty : TtyCtx := TtyCtx.pipes) (conv : PathConv)
    (D : Dom := Dom.all) : Spec := fun i o =>
  D i → o.stdout = (exec B tty conv i).stdout ∧
    o.stderr = (exec B tty conv i).stderr ∧
    o.exit = (exec B tty conv i).exit ∧
    o.fs = i.fs

/-- **`L2`: the `jq` 1.8.1 CLI specification without files or environment.** -/
def cmd (B : Backend) (tty : TtyCtx := TtyCtx.pipes) : Sen Level.command.sig :=
  Sen.command fun a => outOf (execCmd B tty a)

/-- `L2` restricted to a domain of `In2` invocations. -/
def cmdOn (B : Backend) (tty : TtyCtx := TtyCtx.pipes) (D2 : In2 → Prop) :
    Sen Level.command.sig :=
  fun a o => D2 a → cmd B tty a o

/-- **`L1`: bare `jq` as a stdin-to-stdout stream filter** (default `.` under pipes). -/
def stdin (B : Backend) (tty : TtyCtx := TtyCtx.pipes) : Sen Level.stream.sig :=
  fun (s : Bytes) (o : Out1) =>
    let r := exec B tty (fun _ => none) (Level.stream.embed s)
    o.stdout = r.stdout ∧ o.exit = r.exit

end Silmaril.Cli.Jq
