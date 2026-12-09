module

public import Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Defs

@[expose] public section

/-! # Parser agreement on a shared grammar subset: function signatures

A grammar subset defined independently of either parser: modules made of function
signatures with scalar parameters and at most one scalar result,

  `fn f ( x : i32 , y : f64 ) -> i64 { }`

spelled canonically as profile tokens (`sigsPToks`). `SigFun.wax` is the fragment field the
source denotes. `Thms` proves that both independent parsers accept every such source. The
legacy fragment parser produces exactly the expected module; the full parser produces a
module that retracts to it. This proves `ParserAgreesOn` for these sources outright: it is
not the conditional reduction.

Bodies are empty in this subset. Statements, operators and literals inside bodies are the
next grammar steps.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar

open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile

/-- The scalar value types. -/
inductive SigType where
  | i32 | i64 | f32 | f64
  deriving DecidableEq, Repr

def SigType.name : SigType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64"

def SigType.wax : SigType → Silmaril.Wasm.Wax.ValType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

/-- A named scalar parameter. -/
structure SigParam where
  name : String
  type : SigType
  deriving DecidableEq, Repr

/-- A function signature with an empty body. -/
structure SigFun where
  name : String
  params : List SigParam
  result : Option SigType
  deriving DecidableEq, Repr

def SigParam.ptoks (p : SigParam) : List PTok := [.ident p.name, .word ":", .ident p.type.name]

/-- Comma-separated parameters. -/
def paramsPToks : List SigParam → List PTok
  | [] => []
  | [p] => p.ptoks
  | p :: q :: rest => p.ptoks ++ .word "," :: paramsPToks (q :: rest)

def resultPToks : Option SigType → List PTok
  | some t => [.word "->", .ident t.name]
  | none => []

/-- `fn name ( params ) (-> T)? { }`. -/
def SigFun.ptoks (f : SigFun) : List PTok :=
  [.word "fn", .ident f.name, .word "("] ++ paramsPToks f.params ++ [.word ")"] ++
    resultPToks f.result ++ [.word "{", .word "}"]

/-- A module of signatures, as profile tokens. -/
def sigsPToks (fs : List SigFun) : List PTok := fs.flatMap SigFun.ptoks

/-- The fragment field a signature denotes. -/
def SigFun.wax (f : SigFun) : Silmaril.Wasm.Wax.Field :=
  .func f.name none (some ⟨f.params.map (fun p => (some p.name, p.type.wax)),
    f.result.toList.map SigType.wax⟩) none [] []

/-- A name usable in the profile: an ASCII identifier that is not a keyword. -/
def validName (x : String) : Bool := identText x.toList && !spellings.contains x

def SigFun.valid (f : SigFun) : Bool := validName f.name && f.params.all (validName ·.name)

end Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar
