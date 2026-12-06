module

public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionExport.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource
public import Silmaril.Formats.SExp.EncodingWatFullLexer

@[expose] public section

/-! # Wax `compileWat` output read as canonical Core: the existing singleton

The existing concrete Wax singleton is the decompiler profile's `singleI32Const` (one `() → i32`
type, `func 0` returning `i32.const 7`, exported as `"run"`), whose rendered Wax source is
`singletonSrc`. Wax's production `compileWat` prints its own WAT (`Wax.Full.Wat.renderModule`),
not canonical Core WAT, so the two are never equated by name. Instead its text is read by the
production lexer (`sexpWatFullExec? .core3`) and `Wat.parseSupported?`, whose `Source.module?`
fallback accepts Wax's identifiers, inline exports and type uses (`textCore`).

Two stages are not kernel-reducible on `main`: both reach `Lower.lowerModule`, which blocks at the
`partial def Lower.lowerFields` (the C2 lowering lane is making the lowering walkers total, #8417).
They are named staged hypotheses (`Task.compileWatSingleton`, `Task.bridgeSingleton`), checked only
as executable evidence in `CoreWat/Tests.lean`; no theorem assumes their conclusions otherwise.
This is text read-back, not Wasm validation.
-/

namespace Silmaril.Wasm.Wax.Full.CoreWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- The Wax source of the decompiler profile's singleton (`Decompile.RoundTrip.singleI32Const`). -/
def singletonSrc : String :=
  "type t_0 = fn() -> i32;\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    7;\n}\n"

/-- The text `compileWat {} .plain` prints for `singletonSrc` (pinned by executable evidence). -/
def singletonWat : String :=
  "(type $t_0 (func (result i32)))\n(func $f_0 (export \"run\") (type $t_0) (result i32)\n" ++
    "  i32.const 7\n)\n"

/-- The production lexer's tree for `singletonWat`. -/
def singletonTree : Text.SExp :=
  doc [L [K "type", .atom (.id "t_0"), L [K "func", L [K "result", K "i32"]]],
    L [K "func", .atom (.id "f_0"), L [K "export", .atom (.str [114, 117, 110])],
      L [K "type", .atom (.id "t_0")], L [K "result", K "i32"], K "i32.const", K "7"]]

/-- Read WAT text as a Core module: the production lexer, then `Wat.parseSupported?`. -/
def textCore (text : String) : Option Wasm.Module :=
  (Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text).bind
    Silmaril.Wasm.Binaryen.Toolkit.Wat.parseSupported?

/-- The Bridge projection of a Wax source: the front end, then the decompiler profile's
`compileCore` (lowering, resolution, `Bridge.toCoreModule`). -/
def bridgeProjection (src : String) : Except String Wasm.Module := do
  let m ← (frontEnd {} src.toUTF8).mapError fun _ => "the front end rejected the source"
  Decompile.RoundTrip.compileCore m

/-- **Staged hypothesis (source → text).** Production `compileWat` prints `singletonWat`. Not
kernel-reducible on `main` (`Lower.lowerFields` is `partial`); executable evidence only. -/
def Task.compileWatSingleton : Prop :=
  Pipeline.compileWat {} .plain singletonSrc.toUTF8 = .ok singletonWat

/-- **Staged hypothesis (Bridge projection).** The binary-side Core projection of `singletonSrc`
is the singleton. Not kernel-reducible on `main` (same blocker); executable evidence only. -/
def Task.bridgeSingleton : Prop :=
  bridgeProjection singletonSrc = .ok Decompile.RoundTrip.singleI32Const

end Silmaril.Wasm.Wax.Full.CoreWat
