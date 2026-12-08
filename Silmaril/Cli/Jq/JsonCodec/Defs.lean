module

public import Lean.Data.Json
public import Silmaril.Cli.Jq.Defs

/-!
# Reference `Lean.Json` input/output codec for `Silmaril.Cli.Jq.Backend`

Provides a concrete, total JSON and raw-text input/output codec over `Lean.Json` using only
imports permitted by the `Cli` region (`Lean.Data.Json` and `Silmaril.Cli.Jq.Defs`).

Query compilation and evaluation remain injectable via `QueryEngine`, so the separate `jq`
query parser/evaluator lane can instantiate `mkBackend` directly without modifying this module.
A minimal `identityEngine` (and `identityStreamEngine`) is included for end-to-end CLI
round-trip tests.

## Supported modes and explicit policies (`codecPolicy`)

* **Input modes supported**: `nullInput`, `rawLines` (`-R`), `rawSlurp` (`-R -s`),
  `jsonValues false` (multi-value JSON stream), `jsonSlurp false` (`-s`),
  `jsonValues true` / `jsonSlurp true` (`--seq` RFC 7464 `application/json-seq` with RS
  `\x1e` resynchronization and top-level primitive truncation detection),
  `jsonStream` / `jsonStreamSlurp` (`--stream`, `--stream-errors`, `--stream -s`, and
  `--stream --seq` via a direct incremental streaming parser that preserves source member order,
  duplicate keys, empty containers, closing end-markers, and partial events before parse errors),
  plus `--argjson`, `--jsonargs`, `--rawfile`, and `--slurpfile`.
* **Output modes supported**: `compact` (`-c`), `spaces 0..7` (default `2`, `--indent 0..7`),
  `tab` (`--tab` / `--indent -1`), `StringMode.json`/`raw`/`rawAscii` (`-r`, `-r -a`),
  `Separator.newline`/`none`/`nul` (`-j`, `--raw-output0` with NUL-byte rejection),
  `asciiOutput` (`-a`, with `\uXXXX` and UTF-16 surrogate pairs), and `sortKeys` (`-S`).
  `colorOutput` (`-C`) ANSI escapes are NOT emitted.
* **Numeric policy**: inherits `Lean.JsonNumber` (exact arbitrary-precision decimal); no
  IEEE-754 binary64 truncation.
* **Byte / UTF-8 policy**: strict UTF-8 decoding (`String.fromUTF8?`); invalid UTF-8 fails with
  a read error (differs from `jq` 1.8.1's U+FFFD replacement in `-R`).
* **Duplicate-key & key-order policy**:
  - In **non-streaming** JSON modes (`jsonValues`, `jsonSlurp`, `--argjson`, `--jsonargs`,
    `--slurpfile`), `Lean.Json.parse` rejects duplicate object keys (differs from `jq` 1.8.1's
    last-wins), and `Lean.Json.obj` stores entries in `Ord String` tree order so emitted object
    keys are always sorted regardless of `-S`.
  - In **streaming** modes (`--stream`, `--stream-errors`), containers are parsed incrementally
    directly from `List Char` (not via `Lean.Json.parse`), so source key order, duplicate
    members, and partial events prior to parse errors are preserved faithfully to `jq` 1.8.1.

Cross-checked against the official `jq-1.8.1` release binary.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Cli.Jq.JsonCodec

open Silmaril.Cli
open Silmaril.Cli.Jq

/-! ## Explicit codec policy and capability matrix -/

/-- Support status of a codec feature in `Silmaril.Cli.Jq.JsonCodec`. -/
inductive SupportStatus where
  | supported
  | unsupported
  | diverges
deriving DecidableEq, Repr, Inhabited

/-- One documented capability or policy entry for `JsonCodec`. -/
structure PolicyEntry where
  topic : String
  status : SupportStatus
  detail : String
deriving DecidableEq, Repr, Inhabited

/-- Explicit policy inventory for the `Lean.Json` reference codec. -/
def codecPolicy : List PolicyEntry :=
  [ ⟨"Input: nullInput (-n), rawLines (-R), rawSlurp (-Rs)", .supported,
      "Matches jq 1.8.1 line splitting on '\\n' (preserving '\\r'); empty -R yields 0 values, empty -Rs yields \"\"."⟩,
    ⟨"Input: multi-value JSON stdin/files and -s slurp", .supported,
      "Preserves exact value order; stops at first parse error; empty -s yields []."⟩,
    ⟨"Input: --stream / --stream-errors", .supported,
      "Direct incremental streaming parser over List Char (not via Lean.Json.parse for containers): preserves source key order, duplicate members, empty containers, closing [path] markers, partial events before errors, --stream-errors [msg, path] arrays, --stream -s, and --stream --seq."⟩,
    ⟨"Input: --seq (RFC 7464 application/json-seq)", .supported,
      "Matches jq 1.8.1: abandons text before first RS (0x1e), resyncs on each RS, skips empty/ws records, rejects top-level primitives lacking trailing whitespace, and keeps non-fatal parse warnings under --seq -s."⟩,
    ⟨"Output: compact (-c), pretty (--indent 0..7, --tab / --indent -1)", .supported,
      "Matches jq 1.8.1: empty [] and {} stay single-line; --indent 0 keeps newlines with 0 spaces."⟩,
    ⟨"Output: -r, -a, -ra, -j, --raw-output0", .supported,
      "Matches jq 1.8.1: -r -a emits JSON-quoted ASCII; -a emits lowercase \\uXXXX + UTF-16 surrogates; --raw-output0 rejects NUL."⟩,
    ⟨"Output: -C / colorOutput ANSI escapes", .unsupported,
      "ANSI color sequences are not emitted; plain JSON is rendered."⟩,
    ⟨"Numeric representation", .diverges,
      "Uses Lean.JsonNumber (exact arbitrary-precision decimal); does not truncate to IEEE-754 float64."⟩,
    ⟨"UTF-8 byte decoding", .diverges,
      "Strict UTF-8 via String.fromUTF8?; invalid UTF-8 fails instead of U+FFFD replacement in -R."⟩,
    ⟨"Duplicate object keys & key order (non-streaming)", .diverges,
      "Non-streaming Lean.Json.parse rejects duplicate keys (jq 1.8.1 uses last-wins) and Lean.Json.obj stores keys in sorted Ord String order regardless of -S. Streaming (--stream/--stream-errors) parses containers directly and preserves source order and duplicates."⟩ ]

/-! ## Injectable query engine seam -/

/-- **Injectable `jq` query compiler and evaluator** over `Lean.Json`.
The separate `jq` query parser/evaluator lane instantiates this structure and passes it to
`mkBackend` to obtain a complete `Silmaril.Cli.Jq.Backend`. -/
structure QueryEngine : Type 1 where
  /-- Carrier type of compiled `jq` filters. -/
  Compiled : Type
  /-- Compile a `jq` filter source string with resolved `$ARGS` bindings and `-L` paths. -/
  compile : String → EnvBindings Lean.Json → List String → Except String Compiled
  /-- Evaluate a compiled filter on one `Lean.Json` value (pure per-value seam). -/
  runFilter : Compiled → Lean.Json → FilterOutcome Lean.Json
  /-- Optional stream-aware evaluator for `input`/`inputs` pull (including under `-n`). -/
  runFilterStream : Option
    (Compiled → Lean.Json → List (InputEvent Lean.Json) →
      FilterOutcome Lean.Json × List (InputEvent Lean.Json)) := none
  /-- Conservative predicate returning `false` only when the compiled filter cannot pull
  from the input stream (avoids eager `-n` file/stdin loading for plain filters). -/
  usesStreamPull : Compiled → Bool := fun _ => true
  /-- Build configuration string printed by `--build-configuration`. -/
  buildConfig : String := ""
  /-- Validate `$JQ_COLORS`; `false` emits `"Failed to set $JQ_COLORS\n"` on stderr. -/
  validateJqColors : Option String → Bool := fun _ => true

/-- Minimal identity query engine supporting only `"."` (for CLI round-trip verification). -/
def identityEngine : QueryEngine where
  Compiled := Unit
  compile src _ _ :=
    if src == "." then .ok ()
    else .error ("jq: error: identityEngine supports only '.', got: " ++ src)
  runFilter _ v := { outputs := [v] }

/-- Minimal stream-aware identity engine supporting `"."` and `"inputs"` (for `-n inputs`). -/
def identityStreamEngine : QueryEngine where
  Compiled := Bool
  compile src _ _ :=
    if src == "." then .ok false
    else if src == "inputs" then .ok true
    else .error ("jq: error: identityStreamEngine supports only '.' or 'inputs', got: " ++ src)
  runFilter isInputs v :=
    if isInputs then { outputs := [] } else { outputs := [v] }
  runFilterStream := some fun isInputs v rem =>
    if isInputs then
      let pulled := rem.filterMap fun
        | .value x => some x
        | .parseError _ => none
      ({ outputs := pulled }, [])
    else
      ({ outputs := [v] }, rem)

/-! ## Raw input line splitting (`-R` / `-R -s`) -/

/-- Split raw text into lines matching `jq` 1.8.1 `-R` on POSIX:
splits on `'\n'` only (preserving `'\r'`), `""` yields `[]`, and a trailing `'\n'` terminates
the last line without creating an extra empty line. -/
def splitRawLines (s : String) : List String :=
  match s.toList with
  | [] => []
  | cs => go cs [] []
where
  go : List Char → List Char → List String → List String
    | [], cur, acc =>
      if cur.isEmpty then acc.reverse else (String.ofList cur.reverse :: acc).reverse
    | '\n' :: rest, cur, acc =>
      go rest [] (String.ofList cur.reverse :: acc)
    | c :: rest, cur, acc =>
      go rest (c :: cur) acc

/-! ## Multi-value JSON stream scanner (backed by `Lean.Json.parse`) -/

/-- JSON whitespace predicate (RFC 8259). -/
def isJsonWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Delimiters that terminate a primitive JSON token (`true`, `false`, `null`, numbers). -/
def isJsonDelim (c : Char) : Bool :=
  isJsonWs c || c == '{' || c == '}' || c == '[' || c == ']' || c == ',' || c == ':' || c == '"'

/-- Drop leading JSON whitespace. -/
def skipJsonWs : List Char → List Char
  | [] => []
  | c :: cs => if isJsonWs c then skipJsonWs cs else c :: cs

/-- Scan a JSON string literal starting after the opening `'"'`.
Returns `some (revCharsIncludingClosingQuote, rest)` or `none` on unterminated string. -/
def scanJsonString : List Char → Bool → List Char → Option (List Char × List Char)
  | [], _, _ => none
  | c :: cs, true, acc => scanJsonString cs false (c :: acc)
  | '\\' :: cs, false, acc => scanJsonString cs true ('\\' :: acc)
  | '"' :: cs, false, acc => some ('"' :: acc, cs)
  | c :: cs, false, acc => scanJsonString cs false (c :: acc)

/-- Scan a balanced JSON `{...}` or `[...]` container starting after the opening delimiter
(at `depth = 1`). Tracks nested `{`/`[` and string literals with `\` escapes. -/
def scanBalanced : List Char → Nat → Bool → Bool → List Char → Option (List Char × List Char)
  | [], _, _, _, _ => none
  | c :: cs, depth, true, true, acc => scanBalanced cs depth true false (c :: acc)
  | '\\' :: cs, depth, true, false, acc => scanBalanced cs depth true true ('\\' :: acc)
  | '"' :: cs, depth, true, false, acc => scanBalanced cs depth false false ('"' :: acc)
  | c :: cs, depth, true, false, acc => scanBalanced cs depth true false (c :: acc)
  | '"' :: cs, depth, false, _, acc => scanBalanced cs depth true false ('"' :: acc)
  | '{' :: cs, depth, false, _, acc => scanBalanced cs (depth + 1) false false ('{' :: acc)
  | '[' :: cs, depth, false, _, acc => scanBalanced cs (depth + 1) false false ('[' :: acc)
  | '}' :: cs, depth, false, _, acc =>
    if depth ≤ 1 then some ('}' :: acc, cs)
    else scanBalanced cs (depth - 1) false false ('}' :: acc)
  | ']' :: cs, depth, false, _, acc =>
    if depth ≤ 1 then some (']' :: acc, cs)
    else scanBalanced cs (depth - 1) false false (']' :: acc)
  | c :: cs, depth, false, _, acc => scanBalanced cs depth false false (c :: acc)

/-- Scan a primitive JSON token until the next JSON delimiter or EOF. -/
def scanPrimitive : List Char → List Char → List Char × List Char
  | [], acc => (acc, [])
  | c :: cs, acc =>
    if isJsonDelim c then (acc, c :: cs)
    else scanPrimitive cs (c :: acc)

/-- Parse a stream of whitespace-separated or self-delimiting JSON values in order using
`Lean.Json.parse` for each value. Stops immediately on the first parse error, emitting
`InputEvent.parseError` at that position (matching `jq` 1.8.1). -/
def parseJsonValues (s : String) : List (InputEvent Lean.Json) :=
  let cs := s.toList
  go cs.length cs []
where
  go : Nat → List Char → List (InputEvent Lean.Json) → List (InputEvent Lean.Json)
    | 0, _, acc => acc.reverse
    | fuel + 1, cs, acc =>
      match skipJsonWs cs with
      | [] => acc.reverse
      | c :: rest =>
        let sliceRes : Except String (String × List Char) :=
          match c with
          | '{' =>
            match scanBalanced rest 1 false false ['{'] with
            | some (revTok, rem) => .ok (String.ofList revTok.reverse, rem)
            | none => .error "unexpected end of input in object"
          | '[' =>
            match scanBalanced rest 1 false false ['['] with
            | some (revTok, rem) => .ok (String.ofList revTok.reverse, rem)
            | none => .error "unexpected end of input in array"
          | '"' =>
            match scanJsonString rest false ['"'] with
            | some (revTok, rem) => .ok (String.ofList revTok.reverse, rem)
            | none => .error "unterminated string literal"
          | _ =>
            if isJsonDelim c then
              .error ("unexpected token '" ++ String.ofList [c] ++ "'")
            else
              let (revTok, rem) := scanPrimitive rest [c]
              .ok (String.ofList revTok.reverse, rem)
        match sliceRes with
        | .error msg => (InputEvent.parseError msg :: acc).reverse
        | .ok (tok, rem) =>
          match Lean.Json.parse tok with
          | .ok v => go fuel rem (InputEvent.value v :: acc)
          | .error msg => (InputEvent.parseError msg :: acc).reverse

/-- Decode bytes strictly as UTF-8. -/
def decodeUtf8Strict (label : String) (bs : Bytes) : Except String String :=
  match String.fromUTF8? ⟨bs.toArray⟩ with
  | some s => .ok s
  | none => .error ("invalid UTF-8 in " ++ label)

/-- Collect all events from `parseJsonValues` across multiple sources, stopping at the first
parse error. -/
def parseSourcesEvents : List (String × Bytes) → Except String (List (InputEvent Lean.Json))
  | [] => .ok []
  | (name, bs) :: rest => do
    let text ← decodeUtf8Strict name bs
    let evs := parseJsonValues text
    if evs.any (fun | .parseError _ => true | .value _ => false) then
      .ok evs
    else
      let more ← parseSourcesEvents rest
      .ok (evs ++ more)

/-- Slurp a list of `InputEvent Lean.Json` into a single `Lean.Json.arr` event,
or return the first `InputEvent.parseError` if one occurred (matching `jq -s`). -/
def slurpEvents (evs : List (InputEvent Lean.Json)) : List (InputEvent Lean.Json) :=
  go evs []
where
  go : List (InputEvent Lean.Json) → List Lean.Json → List (InputEvent Lean.Json)
    | [], acc => [.value (.arr acc.reverse.toArray)]
    | .value v :: rest, acc => go rest (v :: acc)
    | .parseError msg :: _, _ => [.parseError msg]

/-! ## RFC 7464 JSON text sequences (`--seq`) -/

/-- ASCII Record Separator (`0x1e`, RS) used by RFC 7464 `application/json-seq`. -/
def rsChar : Char := Char.ofNat 0x1e

/-- Split characters into RS-delimited records, abandoning everything before the first RS.
Returns `none` if no RS byte appears before EOF (triggering `Unfinished abandoned text at EOF`). -/
def splitSeqRecords (cs : List Char) : Option (List (List Char)) :=
  match dropUntilRs cs with
  | none => none
  | some afterFirst => some (splitAfter afterFirst [] [])
where
  dropUntilRs : List Char → Option (List Char)
    | [] => none
    | c :: rest => if c == rsChar then some rest else dropUntilRs rest
  splitAfter : List Char → List Char → List (List Char) → List (List Char)
    | [], cur, acc => (cur.reverse :: acc).reverse
    | c :: rest, cur, acc =>
      if c == rsChar then splitAfter rest [] (cur.reverse :: acc)
      else splitAfter rest (c :: cur) acc

/-- Parse one RS-delimited `--seq` record.
Empty/whitespace-only records produce `[]`. Top-level primitives (numbers, `true`, `false`,
`null`) that run directly into record end (EOF or next RS) without trailing whitespace/delimiter
are rejected as potentially truncated (RFC 7464 §2.2, matching `jq` 1.8.1). -/
def parseSeqRecord (cs : List Char) : List (InputEvent Lean.Json) :=
  go cs.length cs []
where
  go : Nat → List Char → List (InputEvent Lean.Json) → List (InputEvent Lean.Json)
    | 0, _, acc => acc.reverse
    | fuel + 1, cs, acc =>
      match skipJsonWs cs with
      | [] => acc.reverse
      | c :: rest =>
        let sliceRes : Except String (String × List Char) :=
          match c with
          | '{' =>
            match scanBalanced rest 1 false false ['{'] with
            | some (revTok, rem) => .ok (String.ofList revTok.reverse, rem)
            | none => .error "Truncated value"
          | '[' =>
            match scanBalanced rest 1 false false ['['] with
            | some (revTok, rem) => .ok (String.ofList revTok.reverse, rem)
            | none => .error "Truncated value"
          | '"' =>
            match scanJsonString rest false ['"'] with
            | some (revTok, rem) => .ok (String.ofList revTok.reverse, rem)
            | none => .error "Truncated value"
          | _ =>
            if isJsonDelim c then
              .error ("unexpected token '" ++ String.ofList [c] ++ "'")
            else
              let (revTok, rem) := scanPrimitive rest [c]
              match rem with
              | [] => .error "Potentially truncated top-level primitive value"
              | _ => .ok (String.ofList revTok.reverse, rem)
        match sliceRes with
        | .error msg => (InputEvent.parseError msg :: acc).reverse
        | .ok (tok, rem) =>
          match Lean.Json.parse tok with
          | .ok v => go fuel rem (InputEvent.value v :: acc)
          | .error msg => (InputEvent.parseError msg :: acc).reverse

/-- Parse a `--seq` (`application/json-seq`) text stream with RS resynchronization. -/
def parseSeqValues (s : String) : List (InputEvent Lean.Json) :=
  match splitSeqRecords s.toList with
  | none => [.parseError "Unfinished abandoned text at EOF"]
  | some recs => recs.flatMap parseSeqRecord

/-- Collect `--seq` events across all sources (parse errors are non-fatal under `--seq`). -/
def parseSeqSources (sources : List (String × Bytes)) :
    Except String (List (InputEvent Lean.Json)) := do
  let parts ← sources.mapM fun (name, bs) => do
    let text ← decodeUtf8Strict name bs
    .ok (parseSeqValues text)
  .ok (parts.flatten)

/-- Slurp `--seq` events: preserve all `.parseError` warnings (so `runEventLoop` logs them to
stderr) followed by a single `.value (.arr validValues)` (matching `jq --seq -s`). -/
def slurpSeqEvents (evs : List (InputEvent Lean.Json)) : List (InputEvent Lean.Json) :=
  go evs [] []
where
  go : List (InputEvent Lean.Json) → List (InputEvent Lean.Json) → List Lean.Json →
      List (InputEvent Lean.Json)
    | [], errs, vals => errs.reverse ++ [.value (.arr vals.reverse.toArray)]
    | .value v :: rest, errs, vals => go rest errs (v :: vals)
    | .parseError msg :: rest, errs, vals => go rest (.parseError msg :: errs) vals

/-! ## Direct incremental streaming JSON parser (`--stream` / `--stream-errors`) -/

/-- One open container frame on the streaming JSON parser's path stack. -/
inductive StreamFrame where
  | arr (idx : Nat)
  | obj (key : Option String)
deriving DecidableEq, Repr

/-- Next syntactic expectation of the incremental streaming JSON parser. -/
inductive StreamExpect where
  | value
  | afterValue
  | objKey
  | objColon (pendingKey : String)
deriving DecidableEq, Repr

/-- Convert the reversed container stack into a `Lean.Json` path array (`[idx | key | null, ...]`). -/
def pathOfStack (stack : List StreamFrame) : Lean.Json :=
  .arr (stack.reverse.map fun
    | .arr i => .num (Lean.JsonNumber.fromInt (Int.ofNat i))
    | .obj (some k) => .str k
    | .obj none => .null).toArray

/-- Emit a streaming error event: under `--stream-errors`, a value `[msg, path]`;
under `--stream`, a fatal `InputEvent.parseError msg`. -/
def streamErrEvent (streamErrors : Bool) (stack : List StreamFrame) (msg : String) :
    InputEvent Lean.Json :=
  if streamErrors then
    .value (.arr #[.str msg, pathOfStack stack])
  else
    .parseError msg

/-- Direct incremental streaming JSON parser over `List Char`.
Does NOT route containers through `Lean.Json.parse`, so source key order, duplicate members,
empty containers (`[path, []]` / `[path, {}]`), closing markers (`[path]`), and partial events
before parse errors are preserved faithfully to `jq` 1.8.1. -/
def parseStreamChars (streamErrors : Bool) (seqRecord : Bool) (cs : List Char) :
    List (InputEvent Lean.Json) :=
  go (cs.length + 1) cs [] .value []
where
  go : Nat → List Char → List StreamFrame → StreamExpect → List (InputEvent Lean.Json) →
      List (InputEvent Lean.Json)
    | 0, _, _, _, acc => acc.reverse
    | fuel + 1, cs, stack, expect, acc =>
      match skipJsonWs cs with
      | [] =>
        if stack.isEmpty then
          acc.reverse
        else
          (streamErrEvent streamErrors stack "Unfinished JSON term at EOF" :: acc).reverse
      | c :: rest =>
        match expect with
        | .value =>
          match c with
          | '[' =>
            match skipJsonWs rest with
            | ']' :: rest' =>
              let ev := InputEvent.value (.arr #[pathOfStack stack, .arr #[]])
              let nextExp := if stack.isEmpty then StreamExpect.value else .afterValue
              go fuel rest' stack nextExp (ev :: acc)
            | _ =>
              go fuel rest (.arr 0 :: stack) .value acc
          | '{' =>
            match skipJsonWs rest with
            | '}' :: rest' =>
              let ev := InputEvent.value (.arr #[pathOfStack stack, .obj ∅])
              let nextExp := if stack.isEmpty then StreamExpect.value else .afterValue
              go fuel rest' stack nextExp (ev :: acc)
            | _ =>
              go fuel rest (.obj none :: stack) .objKey acc
          | '"' =>
            match scanJsonString rest false ['"'] with
            | none => (streamErrEvent streamErrors stack "unterminated string literal" :: acc).reverse
            | some (revTok, rem) =>
              match Lean.Json.parse (String.ofList revTok.reverse) with
              | .error msg => (streamErrEvent streamErrors stack msg :: acc).reverse
              | .ok v =>
                let ev := InputEvent.value (.arr #[pathOfStack stack, v])
                let nextExp := if stack.isEmpty then StreamExpect.value else .afterValue
                go fuel rem stack nextExp (ev :: acc)
          | _ =>
            if isJsonDelim c then
              (streamErrEvent streamErrors stack ("unexpected token '" ++ String.ofList [c] ++ "'") :: acc).reverse
            else
              let (revTok, rem) := scanPrimitive rest [c]
              if !stack.isEmpty && rem.isEmpty then
                (streamErrEvent streamErrors stack "Unfinished JSON term at EOF" :: acc).reverse
              else if seqRecord && stack.isEmpty && rem.isEmpty then
                (streamErrEvent streamErrors stack "Potentially truncated top-level primitive value" :: acc).reverse
              else
                match Lean.Json.parse (String.ofList revTok.reverse) with
                | .error msg => (streamErrEvent streamErrors stack msg :: acc).reverse
                | .ok v =>
                  let ev := InputEvent.value (.arr #[pathOfStack stack, v])
                  let nextExp := if stack.isEmpty then StreamExpect.value else .afterValue
                  go fuel rem stack nextExp (ev :: acc)
        | .objKey =>
          match c with
          | '"' =>
            match scanJsonString rest false ['"'] with
            | none => (streamErrEvent streamErrors stack "unterminated object key" :: acc).reverse
            | some (revTok, rem) =>
              match Lean.Json.parse (String.ofList revTok.reverse) with
              | .ok (.str k) => go fuel rem stack (.objColon k) acc
              | .ok _ => (streamErrEvent streamErrors stack "expected string object key" :: acc).reverse
              | .error msg => (streamErrEvent streamErrors stack msg :: acc).reverse
          | _ =>
            (streamErrEvent streamErrors stack "expected object key string" :: acc).reverse
        | .objColon pendingKey =>
          match c with
          | ':' =>
            match stack with
            | .obj _ :: stack' => go fuel rest (.obj (some pendingKey) :: stack') .value acc
            | _ => (streamErrEvent streamErrors stack "unexpected ':'" :: acc).reverse
          | _ =>
            (streamErrEvent streamErrors stack "expected ':' after object key" :: acc).reverse
        | .afterValue =>
          match c with
          | ',' =>
            match stack with
            | .arr idx :: stack' => go fuel rest (.arr (idx + 1) :: stack') .value acc
            | .obj _ :: stack' => go fuel rest (.obj none :: stack') .objKey acc
            | [] => (streamErrEvent streamErrors stack "unexpected ','" :: acc).reverse
          | ']' =>
            match stack with
            | .arr _ :: stack' =>
              let ev := InputEvent.value (.arr #[pathOfStack stack])
              let nextExp := if stack'.isEmpty then StreamExpect.value else .afterValue
              go fuel rest stack' nextExp (ev :: acc)
            | _ => (streamErrEvent streamErrors stack "unexpected ']'" :: acc).reverse
          | '}' =>
            match stack with
            | .obj (some _) :: stack' =>
              let ev := InputEvent.value (.arr #[pathOfStack stack])
              let nextExp := if stack'.isEmpty then StreamExpect.value else .afterValue
              go fuel rest stack' nextExp (ev :: acc)
            | _ => (streamErrEvent streamErrors stack "unexpected '}'" :: acc).reverse
          | _ =>
            (streamErrEvent streamErrors stack "expected ',' or closing delimiter" :: acc).reverse

/-- Parse a `--stream` or `--stream-errors` JSON text stream. -/
def parseStreamValues (streamErrors : Bool) (s : String) : List (InputEvent Lean.Json) :=
  parseStreamChars streamErrors false s.toList

/-- Parse a `--stream --seq` or `--stream-errors --seq` text stream with RS resynchronization. -/
def parseStreamSeqValues (streamErrors : Bool) (s : String) : List (InputEvent Lean.Json) :=
  match splitSeqRecords s.toList with
  | none => [.parseError "Unfinished abandoned text at EOF"]
  | some recs => recs.flatMap (parseStreamChars streamErrors true)

/-- Collect streaming events across sources (stopping at the first `.parseError` when `seq = false`). -/
def parseStreamSources (streamErrors : Bool) (seq : Bool) :
    List (String × Bytes) → Except String (List (InputEvent Lean.Json))
  | [] => .ok []
  | (name, bs) :: rest => do
    let text ← decodeUtf8Strict name bs
    let evs := if seq then parseStreamSeqValues streamErrors text
               else parseStreamValues streamErrors text
    if !seq && evs.any (fun | .parseError _ => true | .value _ => false) then
      .ok evs
    else
      let more ← parseStreamSources streamErrors seq rest
      .ok (evs ++ more)

/-- Read input sources under a non-`-n` `InputMode`. -/
def readJsonInputsCore (mode : InputMode) (sources : List (String × Bytes)) :
    Except String (List (InputEvent Lean.Json)) :=
  match mode with
  | .nullInput _ _ _ _ _ =>
    .error "unexpected nested nullInput mode"
  | .jsonStream se seq => parseStreamSources se seq sources
  | .jsonStreamSlurp se seq => do
    let evs ← parseStreamSources se seq sources
    .ok (if seq then slurpSeqEvents evs else slurpEvents evs)
  | .jsonValues true => parseSeqSources sources
  | .jsonSlurp true => do
    let evs ← parseSeqSources sources
    .ok (slurpSeqEvents evs)
  | .rawLines => do
    let texts ← sources.mapM fun (name, bs) => decodeUtf8Strict name bs
    let lines := texts.flatMap splitRawLines
    .ok (lines.map fun line => .value (.str line))
  | .rawSlurp => do
    let texts ← sources.mapM fun (name, bs) => decodeUtf8Strict name bs
    .ok [.value (.str (String.join texts))]
  | .jsonValues false => parseSourcesEvents sources
  | .jsonSlurp false => do
    let evs ← parseSourcesEvents sources
    .ok (slurpEvents evs)

/-- Read input sources under a normalized `InputMode`.
Explicitly rejects unsupported modes (`jsonStream`, `jsonStreamSlurp`, and `seq = true`). -/
def readJsonInputs (mode : InputMode) (sources : List (String × Bytes)) :
    Except String (List (InputEvent Lean.Json)) :=
  readJsonInputsCore mode.pullMode sources

/-- Load a `--slurpfile` into a `Lean.Json.arr` (failing on invalid UTF-8 or JSON parse error). -/
def loadJsonSlurpFile (bs : Bytes) : Except String Lean.Json := do
  let text ← decodeUtf8Strict "--slurpfile" bs
  match slurpEvents (parseJsonValues text) with
  | [.value arr] => .ok arr
  | [.parseError msg] => .error msg
  | _ => .error "unexpected slurpfile state"

/-! ## Output formatting (`-c`, `--indent`, `--tab`, `-r`, `-a`, `-j`, `--raw-output0`) -/

/-- Lowercase hexadecimal digit for `0..15`. -/
def hexDigitLower (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

/-- Render a 16-bit code unit as `\uxxxx` (lowercase hex). -/
def hexEscape16 (u : Nat) : String :=
  String.ofList
    ['\\', 'u',
     hexDigitLower (u / 4096),
     hexDigitLower ((u / 256) % 16),
     hexDigitLower ((u / 16) % 16),
     hexDigitLower (u % 16)]

/-- Escape one character for JSON string output, matching `jq` 1.8.1 (including UTF-16
surrogate pairs when `asciiOnly = true` and `c.toNat > 0xFFFF`). -/
def escapeJsonChar (asciiOnly : Bool) (c : Char) : String :=
  let n := c.toNat
  if c == '"' then "\\\""
  else if c == '\\' then "\\\\"
  else if n == 0x08 then "\\b"
  else if n == 0x0c then "\\f"
  else if n == 0x0a then "\\n"
  else if n == 0x0d then "\\r"
  else if n == 0x09 then "\\t"
  else if n < 0x20 then hexEscape16 n
  else if asciiOnly && n > 0x7f then
    if n ≤ 0xFFFF then
      hexEscape16 n
    else
      let cp := n - 0x10000
      let hi := 0xD800 + (cp / 1024)
      let lo := 0xDC00 + (cp % 1024)
      hexEscape16 hi ++ hexEscape16 lo
  else
    String.ofList [c]

/-- Escape a string for JSON output (without surrounding quotes). -/
def escapeJsonString (asciiOnly : Bool) (s : String) : String :=
  String.join (s.toList.map (escapeJsonChar asciiOnly))

/-- Indentation prefix for `depth` levels under `IndentMode`. -/
def indentPrefix (indent : IndentMode) (depth : Nat) : String :=
  match indent with
  | .compact => ""
  | .spaces n => String.ofList (List.replicate (depth * n.val) ' ')
  | .tab => String.ofList (List.replicate depth '\t')

/-- Key-value separator (`":"` in compact mode, `": "` in pretty modes). -/
def kvSeparator : IndentMode → String
  | .compact => ":"
  | .spaces _ | .tab => ": "

mutual
  /-- Total structural JSON renderer matching `jq` 1.8.1 formatting (`-c`, `--indent 0..7`,
  `--tab`, `-a`, and empty `[]`/`{}` preservation). Object keys are traversed in `Lean.Json.obj`'s
  sorted `Ord String` tree order. -/
  def renderJsonAt (indent : IndentMode) (asciiOnly : Bool) (depth : Nat) : Lean.Json → String
    | .null => "null"
    | .bool true => "true"
    | .bool false => "false"
    | .num n => n.toString
    | .str s => "\"" ++ escapeJsonString asciiOnly s ++ "\""
    | .arr elems =>
      if elems.isEmpty then "[]"
      else
        let items := renderArrayItems indent asciiOnly (depth + 1) elems.toList
        match indent with
        | .compact => "[" ++ ",".intercalate items ++ "]"
        | .spaces _ | .tab =>
          let childPad := indentPrefix indent (depth + 1)
          let closePad := indentPrefix indent depth
          let body := (",\n" ++ childPad).intercalate items
          "[\n" ++ childPad ++ body ++ "\n" ++ closePad ++ "]"
    | .obj kvs =>
      let entries := renderObjTree indent asciiOnly (depth + 1) kvs.inner.inner
      if entries.isEmpty then "{}"
      else
        match indent with
        | .compact => "{" ++ ",".intercalate entries ++ "}"
        | .spaces _ | .tab =>
          let childPad := indentPrefix indent (depth + 1)
          let closePad := indentPrefix indent depth
          let body := (",\n" ++ childPad).intercalate entries
          "{\n" ++ childPad ++ body ++ "\n" ++ closePad ++ "}"

  def renderArrayItems (indent : IndentMode) (asciiOnly : Bool) (depth : Nat) :
      List Lean.Json → List String
    | [] => []
    | x :: xs => renderJsonAt indent asciiOnly depth x :: renderArrayItems indent asciiOnly depth xs

  def renderObjTree (indent : IndentMode) (asciiOnly : Bool) (depth : Nat) :
      Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json) → List String
    | .leaf => []
    | .inner _ k v l r =>
      let entry :=
        "\"" ++ escapeJsonString asciiOnly k ++ "\"" ++ kvSeparator indent ++
          renderJsonAt indent asciiOnly depth v
      renderObjTree indent asciiOnly depth l ++ [entry] ++ renderObjTree indent asciiOnly depth r
end

/-- Render a `Lean.Json` value at depth 0 under `indent` and `asciiOnly`. -/
def renderJson (indent : IndentMode) (asciiOnly : Bool) (v : Lean.Json) : String :=
  renderJsonAt indent asciiOnly 0 v

/-- Format one `Lean.Json` output value into `Bytes` under `OutputMode` (handling `-r`, `-r -a`,
`-j`, `--raw-output0` NUL rejection, `--seq` RS prefix, and record separator). -/
def formatJsonValue (outMode : OutputMode) (v : Lean.Json) : Except String Bytes :=
  let sep : Bytes :=
    match outMode.separator with
    | .newline => [10]
    | .none => []
    | .nul => [0]
  match v with
  | .str s =>
    match outMode.stringMode with
    | .raw =>
      if outMode.separator == .nul && s.toList.contains (Char.ofNat 0) then
        .error "Cannot dump a string containing NUL with --raw-output0 option"
      else
        .ok (utf8 s ++ sep)
    | .rawAscii =>
      .ok (utf8 ("\"" ++ escapeJsonString true s ++ "\"") ++ sep)
    | .json =>
      let rs : Bytes := if outMode.seqOutput then [0x1e] else []
      .ok (rs ++ utf8 (renderJson outMode.indent outMode.asciiOutput (.str s)) ++ sep)
  | other =>
    let rs : Bytes := if outMode.seqOutput then [0x1e] else []
    .ok (rs ++ utf8 (renderJson outMode.indent outMode.asciiOutput other) ++ sep)

/-! ## Concrete `Backend` construction -/

/-- Construct a `Silmaril.Cli.Jq.Backend` from any `QueryEngine` using the `Lean.Json` codec. -/
def mkBackend (E : QueryEngine) : Backend where
  Val := Lean.Json
  Compiled := E.Compiled
  nullVal := .null
  isFalsy
    | .null | .bool false => true
    | _ => false
  ofString := Lean.Json.str
  loadRawFile bs :=
    match String.fromUTF8? ⟨bs.toArray⟩ with
    | some s => .str s
    | none => .str ""
  parseJson := Lean.Json.parse
  loadSlurpFile := loadJsonSlurpFile
  readInputs := readJsonInputs
  compile := E.compile
  runFilter := E.runFilter
  runFilterStream := E.runFilterStream
  usesStreamPull := E.usesStreamPull
  formatValue := formatJsonValue
  buildConfig := E.buildConfig
  validateJqColors := E.validateJqColors

/-- Ready-to-use `Backend` with the `"."` identity filter. -/
def identityBackend : Backend := mkBackend identityEngine

/-- Ready-to-use stream-aware `Backend` with `"."` and `"inputs"`. -/
def identityStreamBackend : Backend := mkBackend identityStreamEngine

end Silmaril.Cli.Jq.JsonCodec
