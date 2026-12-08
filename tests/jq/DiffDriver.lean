module

import Lean.Data.Json
import Silmaril.Apps.Jq.Defs
meta import Lean.Data.Json
meta import Silmaril.Apps.Jq.Defs
meta import Silmaril.Cli.Jq.JsonCodec.Defs
meta import Silmaril.Cli.Jq.Defs
meta import Silmaril.Formats.Jq.Defs

/-!
# Thin Lean Differential Runner for `tests/jq/oracle.py diff`

Speaks the `silmaril.jq.diff.req.v1` / `silmaril.jq.diff.res.v1` line-delimited JSONL
protocol over stdin/stdout so `python3 tests/jq/oracle.py diff --runner ...` can
differentially test the Lean `jq` 1.8.1 implementation against pinned `jq-1.8.1` fixtures.

Modes (first CLI argument, default `e2e`):
* `e2e`: runs `Silmaril.Apps.Jq.exec` (`Cli.Jq` + `JsonCodec` + `Formats.Jq`, PR #9690/#9676).
* `codec-identity`: runs `Silmaril.Cli.Jq.exec Silmaril.Cli.Jq.JsonCodec.identityBackend`.
* `codec-stream-identity`: runs `Silmaril.Cli.Jq.exec Silmaril.Cli.Jq.JsonCodec.identityStreamBackend`.
-/

open Silmaril.Cli
open Silmaril.Cli.Jq
open Silmaril.Cli.Jq.JsonCodec

private def b64Alphabet : Array Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

private def b64Char (idx : Nat) : Char :=
  if h : idx < b64Alphabet.size then b64Alphabet[idx] else '='

private def b64Val (c : Char) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then some (n - 65)
  else if 97 ≤ n && n ≤ 122 then some (n - 97 + 26)
  else if 48 ≤ n && n ≤ 57 then some (n - 48 + 52)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

private def encodeBase64Aux : List UInt8 → List Char → List Char
  | [], acc => acc.reverse
  | [b0], acc =>
    let n0 := b0.toNat
    let c0 := b64Char (n0 >>> 2)
    let c1 := b64Char ((n0 &&& 3) <<< 4)
    (acc.reverse ++ [c0, c1, '=', '='])
  | [b0, b1], acc =>
    let n0 := b0.toNat
    let n1 := b1.toNat
    let c0 := b64Char (n0 >>> 2)
    let c1 := b64Char (((n0 &&& 3) <<< 4) ||| (n1 >>> 4))
    let c2 := b64Char ((n1 &&& 15) <<< 2)
    (acc.reverse ++ [c0, c1, c2, '='])
  | b0 :: b1 :: b2 :: rest, acc =>
    let n0 := b0.toNat
    let n1 := b1.toNat
    let n2 := b2.toNat
    let c0 := b64Char (n0 >>> 2)
    let c1 := b64Char (((n0 &&& 3) <<< 4) ||| (n1 >>> 4))
    let c2 := b64Char (((n1 &&& 15) <<< 2) ||| (n2 >>> 6))
    let c3 := b64Char (n2 &&& 63)
    encodeBase64Aux rest (c3 :: c2 :: c1 :: c0 :: acc)

private def encodeBase64 (bs : Bytes) : String :=
  String.ofList (encodeBase64Aux bs [])

private def decodeBase64Aux : List Char → List UInt8 → Except String Bytes
  | [], acc => .ok acc.reverse
  | [c0, c1, '=', '='], acc => do
    let some v0 := b64Val c0 | .error "invalid base64 char"
    let some v1 := b64Val c1 | .error "invalid base64 char"
    let b0 : UInt8 := UInt8.ofNat ((v0 <<< 2) ||| (v1 >>> 4))
    .ok (b0 :: acc).reverse
  | [c0, c1, c2, '='], acc => do
    let some v0 := b64Val c0 | .error "invalid base64 char"
    let some v1 := b64Val c1 | .error "invalid base64 char"
    let some v2 := b64Val c2 | .error "invalid base64 char"
    let b0 : UInt8 := UInt8.ofNat ((v0 <<< 2) ||| (v1 >>> 4))
    let b1 : UInt8 := UInt8.ofNat (((v1 &&& 15) <<< 4) ||| (v2 >>> 2))
    .ok (b1 :: b0 :: acc).reverse
  | c0 :: c1 :: c2 :: c3 :: rest, acc => do
    let some v0 := b64Val c0 | .error "invalid base64 char"
    let some v1 := b64Val c1 | .error "invalid base64 char"
    let some v2 := b64Val c2 | .error "invalid base64 char"
    let some v3 := b64Val c3 | .error "invalid base64 char"
    let b0 : UInt8 := UInt8.ofNat ((v0 <<< 2) ||| (v1 >>> 4))
    let b1 : UInt8 := UInt8.ofNat (((v1 &&& 15) <<< 4) ||| (v2 >>> 2))
    let b2 : UInt8 := UInt8.ofNat (((v2 &&& 3) <<< 6) ||| v3)
    decodeBase64Aux rest (b2 :: b1 :: b0 :: acc)
  | _, _ => .error "invalid base64 length"

private def decodeBase64 (s : String) : Except String Bytes :=
  let cleaned := s.toList.filter fun c => c != ' ' && c != '\n' && c != '\r' && c != '\t'
  decodeBase64Aux cleaned []

private def rootConv : PathConv := fun p => some ⟨".", [p]⟩

private def parseStringMap (j : Lean.Json) : Except String (List (String × String)) :=
  match j with
  | .obj kvs =>
    kvs.toList.mapM fun (k, v) => do
      let s ← v.getStr?
      pure (k, s)
  | _ => .error "expected JSON object for string map"

private def parseFilesMap (j : Lean.Json) : Except String (List (FPath × Bytes)) :=
  match j with
  | .obj kvs =>
    kvs.toList.mapM fun (k, v) => do
      let b64 ← v.getStr?
      let bs ← decodeBase64 b64
      pure (⟨".", [k]⟩, bs)
  | _ => .error "expected JSON object for files_b64"

private def runMode (mode : String) (input : Input) : Silmaril.Cli.Jq.Outcome :=
  match mode with
  | "codec-identity" => Silmaril.Cli.Jq.exec identityBackend TtyCtx.pipes rootConv input
  | "codec-stream-identity" => Silmaril.Cli.Jq.exec identityStreamBackend TtyCtx.pipes rootConv input
  | _ => Silmaril.Apps.Jq.exec TtyCtx.pipes rootConv input

private def handleLine (mode : String) (line : String) : Except String String := do
  let req ← Lean.Json.parse line
  let id ← (← req.getObjVal? "id").getStr?
  let argvArr ← (← req.getObjVal? "argv").getArr?
  let argv ← argvArr.toList.mapM Lean.Json.getStr?
  let stdinB64 ← (← req.getObjVal? "stdin_b64").getStr?
  let stdinBytes ← decodeBase64 stdinB64
  let envPairs ← parseStringMap (← req.getObjVal? "env")
  let fileEntries ← parseFilesMap (← req.getObjVal? "files_b64")
  let input : Input :=
    { prog := "jq"
      args := argv
      env := envPairs
      stdin := stdinBytes
      roots := [{ name := ".", writable := false }]
      fs := Fs.ofList fileEntries }
  let out := runMode mode input
  let res := Lean.Json.mkObj
    [ ("schema", .str "silmaril.jq.diff.res.v1"),
      ("id", .str id),
      ("exit_code", .num (Lean.JsonNumber.fromInt (Int.ofNat out.exit.toNat))),
      ("stdout_b64", .str (encodeBase64 out.stdout)),
      ("stderr_b64", .str (encodeBase64 out.stderr)),
      ("status", .str "ok") ]
  .ok (Lean.Json.compress res)

private def stripNewlines (s : String) : String :=
  String.ofList (s.toList.filter fun c => c != '\n' && c != '\r')

public def main (args : List String) : IO UInt32 := do
  let mode := args.headD "e2e"
  unless mode == "e2e" || mode == "codec-identity" || mode == "codec-stream-identity" do
    IO.eprintln "usage: jq-diff-driver [e2e|codec-identity|codec-stream-identity]"
    return 2
  let stdin ← IO.getStdin
  repeat
    let raw ← stdin.getLine
    if raw.isEmpty then break
    let line := stripNewlines raw
    if line.isEmpty then continue
    match handleLine mode line with
    | .ok outLine => IO.println outLine
    | .error err =>
      IO.eprintln s!"jq-diff-driver protocol error: {err}"
      return 1
  return 0
