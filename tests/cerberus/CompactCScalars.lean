module

public meta import Silmaril.Compiler.C.Compact.Scalar.Codec
import Silmaril.Compiler.C.Compact.Scalar.Thms
public meta import Silmaril.Compiler.Native.Frontend.Defs
public meta import Silmaril.Compiler.Native.TargetCoherence.Defs
public meta import Silmaril.Cerberus.Elaboration.Functions.Defs
public meta import Silmaril.Cerberus.Core.Outcome.Defs
public meta import Silmaril.Cerberus.Core.CallReach.Defs

/-! The handwritten wire ASTs and separately parsed C fixtures give
value-level agreement on the listed inputs. An Ail recognizer relating the
two inputs remains open. The generic laws are in
`Silmaril.Compiler.C.Compact.Scalar.Thms`. -/

public meta section

open Silmaril.Compiler.C.Compact.Scalar
open Silmaril.Compiler.C
open Silmaril.Cerberus Silmaril.Cerberus.Core Silmaril.Cerberus.Core.Dynamics
open Silmaril.Cerberus.Elaboration
open Silmaril.Compile.C.Sem

private def checked {α : Type} : Except String α → IO α
  | .ok value => pure value
  | .error why => throw (IO.userError why)

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def decodeFixture (text : String) : IO (List IntType × ErasedExpr) := do
  let (scope, expr) ← checked (ErasedExpr.decode text)
  check "fixture wire bytes are noncanonical" (expr.encode scope == text)
  return (scope, expr)

private def withInput (value : Int) (index : Nat) : Option Int :=
  if index = 0 then some value else none

private def expectValue (expr : ErasedExpr) (input expected : Int) : IO Unit :=
  match expr.eval (withInput input) with
  | .ok actual => check s!"compact scalar at {input}: expected {expected}, observed {actual}"
      (actual == expected)
  | .error _ => throw (IO.userError s!"compact scalar unexpectedly stopped on {input}")

private def runtimePath : System.FilePath :=
  "corpus/sqlite/semantic-inputs/3.54.1/default/x86_64/O2/global-version/runtime.sexp"

/-- Core procedure observations, including the wrapping witness, use these
captured SQLite `stdlib` and `impl` bindings. -/
private def runtimeFromCapture : IO Functions.RuntimeInputs := do
  let text ← IO.FS.readFile runtimePath
  let document ← checked ((Codec.WellFormed.parseDocument text).mapError reprStr)
  return {stdlib := document.bindings.stdlib, impl := document.bindings.impl, aliases := []}

private def frontend (source : String) : IO Ail.TypedProgram :=
  checked ((Silmaril.Compiler.Native.Frontend.run source.toUTF8).map (·.program))

private def elaborate (runtime : Functions.RuntimeInputs) (ail : Ail.TypedProgram) :
    Except Silmaril.Cerberus.Elaboration.State.Error Codec.FileBindings :=
  (Functions.elaborate Silmaril.Compiler.Native.TargetCoherence.linuxLP64
    Target.emptyEnvironment runtime ail ⟨⟨[]⟩, 100, 100000⟩).1

private def runProcedure (bindings : Codec.FileBindings) (name : String)
    (inputs : List Mem.Concrete.MemoryValue) (env : Dynamics.Env := ∅)
    (memory : Mem.Concrete.State := {}) : IO (Option Outcome × Mem.Concrete.State) := do
  let some (symbol, .procedure _ _ _ params body) :=
    bindings.funs.find? (fun (sym, _) => sym.description == .id name)
    | throw (IO.userError s!"missing elaborated procedure {name}")
  let some (_, (_, _, _, metadata, _, _)) := bindings.funInfo.find? (fun (sym, _) => sym.key == symbol.key)
    | throw (IO.userError s!"missing parameter metadata for {name}")
  check s!"wrong argument count for {name}" (params.length == inputs.length && metadata.length == inputs.length)
  let file := bindings.toFile
  let mut arguments := []
  let mut memory := memory
  for ((formal, _), ((expectedFormal, ty), value)) in params.zip (metadata.zip inputs) do
    check s!"inconsistent parameter symbol in {name}" (expectedFormal.map Sym.key == some formal.key)
    let layout ← checked ((Mem.Concrete.typeLayout 64 file.tagDefs ty).mapError reprStr)
    let (pointer, allocated) ← checked ((Mem.Concrete.allocateTyped file.tagDefs memory layout.align ty).mapError reprStr)
    let (_, stored) ← checked ((Mem.Concrete.storeTyped file.tagDefs allocated ty pointer value).mapError reprStr)
    memory := stored
    arguments := (formal, .object (.pointer pointer)) :: arguments
  let result := run file ∅ 2000
    ⟨.effectExpr body (extendEnv arguments.reverse env), [.procedureReturn (CallReach.bodyLabels body)], memory⟩
  return (result.ending, result.finalState.memory)

private def expectCoreInt (name : String) (result : Option Outcome) (expected : Int) : IO Unit :=
  match result with
  | some (.defined (.loaded (.specified (.integer actual)))) =>
      check s!"{name}: expected {expected}, observed {actual}" (actual == expected)
  | _ => throw (IO.userError s!"{name}: Core ended with {(observation result).json.compress}")

private def primitiveInt (name : String) : Except Outcome Val → IO Int
  | .ok (.object (.integer value)) => pure value
  | .ok _ => throw (IO.userError s!"{name}: expected an integer primitive result")
  | .error outcome => throw (IO.userError s!"{name}: {(observation (some outcome)).json.compress}")

private def checkAilCore (ail : Ail.TypedProgram) (bindings : Codec.FileBindings)
    (name : String) (inputs : List (IntType × Int)) (expected : Int) : IO Unit := do
  let some (symbol, _) := ail.2.functionDefinitions.find? (fun (sym, _) => sym.description == .id name)
    | throw (IO.userError s!"missing Ail function {name}")
  let values := inputs.map Prod.snd
  match C0.callFn (C0.prepare ail) 200 symbol values {} with
  | .ok (actual, _) => check s!"{name}: C0 disagreed at {values}" (actual == expected)
  | .error _ => throw (IO.userError s!"{name}: C0 stopped at {values}")
  let (ending, _) ← runProcedure bindings name (inputs.map fun (ty, value) => .integer ty.cInteger value)
  expectCoreInt name ending expected

private def casts (runtime : Functions.RuntimeInputs) : IO Unit := do
  let (unsignedScope, unsigned) ← decodeFixture (include_str "compact-c-scalars/cast-unsigned.sexp")
  let (signedScope, signed) ← decodeFixture (include_str "compact-c-scalars/cast-signed.sexp")
  let (literalScope, literal) ← decodeFixture (include_str "compact-c-scalars/literal.sexp")
  let .ok projected := unsigned.asSignedInt unsignedScope
    | throw (IO.userError "signed-int projection rejected an explicit int result")
  check "signed-int projection changed the tree" (projected.erase == unsigned)
  check "projected evaluation did not preserve the result"
    ((projected.eval (Compact.Scalar.Env.ofRead (withInput 257))).toOption == some 1)
  match literal.asSignedInt literalScope, signed.asSignedInt signedScope with
  | .error (.unsupported "compact scalar result type mismatch"),
    .error (.unsupported "compact scalar result type mismatch") => pure ()
  | _, _ => throw (IO.userError "expected signed-int projection to refuse the narrow and long types")
  let .ok narrow := literal.admit literalScope .uchar
    | throw (IO.userError "expected the narrow result to pass typed admission")
  let casted := Expr.cast .int narrow
  check "explicit typed cast did not produce an int result"
    ((casted.erase.asSignedInt literalScope).isOk && (casted.eval (fun _ => none)).toOption == some 1)
  expectValue literal 0 1
  let ail ← frontend (include_str "compact-c-scalars/cast.c")
  let bindings ← checked ((elaborate runtime ail).mapError reprStr)
  checkAilCore ail bindings "scalar_literal" [] 1
  for (input, expected) in [(255, 255), (256, 0), (257, 1), (18446744073709551615, 255)] do
    expectValue unsigned input expected
    checkAilCore ail bindings "scalar_unsigned" [(.ulong, input)] expected
  for input in [-128, -1, 0, 127] do
    expectValue signed input input
    checkAilCore ail bindings "scalar_signed" [(.int, input)] input
  for (input, expected) in [(-129, 127), (128, -128)] do
    match signed.eval (withInput input) with
    | .error (.unsupported "compact scalar signed cast outside destination range") => pure ()
    | _ => throw (IO.userError s!"expected signed cast rejection for {input}")
    checkAilCore ail bindings "scalar_signed" [(.int, input)] expected
  match unsigned.eval (withInput (-1)), unsigned.eval (fun _ => none) with
  | .error (.unsupported "compact scalar slot outside its type range"),
    .error (.unsupported "missing compact scalar slot") => pure ()
  | _, _ => throw (IO.userError "expected out-of-range and missing slot stops")
  check "negative signed input did not reduce to the unsigned residue"
    ((IntType.uchar.cast (-1)).toOption == some 255)
  for (ty, upper) in [(IntType.int, 2147483647), (.uint, 4294967295),
      (.long, 9223372036854775807), (.ulong, 18446744073709551615)] do
    let (_, boundary) ← decodeFixture ((ErasedExpr.literal ty upper).encode [])
    expectValue boundary 0 upper
    check "literal above its annotated range was admitted"
      (!(ErasedExpr.decode ((ErasedExpr.literal ty (upper + 1)).encode [])).isOk)
  for text in [
      "(compact-c-scalars-v1 ($list (i32)) (slot (u32) 0))",
      "(compact-c-scalars-v1 ($list (i32)) (slot (i32) 1))",
      "(compact-c-scalars-v1 ($list) (lit (i32) 2147483648))",
      "(compact-c-scalars-v1 ($list) (lit (u8) 1))",
      "(compact-c-scalars-v1 ($list) (lit (i32) -1))",
      "(compact-c-scalars-v1 ($list) (lit (f64) 1))",
      "(compact-c-scalars-v1 ($list) (lit (i32) 1)) trailing"] do
    check s!"scalar wire unexpectedly admitted {text}" (!(ErasedExpr.decode text).isOk)
  let depthLimit := (List.range 255).foldl (fun expr _ => ErasedExpr.cast .int expr) (.literal .int 1)
  check "scalar reader rejected node 256" (ErasedExpr.decode (depthLimit.encode [])).isOk
  check "scalar reader admitted node 257" (!(ErasedExpr.decode ((ErasedExpr.cast .int depthLimit).encode [])).isOk)
  check "scalar reader admitted 257 slots"
    (!(ErasedExpr.decode (literal.encode (List.replicate 257 .int))).isOk)
  check "scalar reader admitted more than 16 KiB"
    (!(ErasedExpr.decode (String.ofList (List.replicate 16384 ' ') ++ literal.encode [])).isOk)
  IO.println "PASS integer fixtures: nine compact/Ail/Core agreements and two signed range rejections with C0/Core wrap"

private def typedRenaming : IO Unit := do
  let shift : Renaming [.int] [.uchar, .int] := fun {_} index => index.there .uchar
  let env : Compact.Scalar.Env [.uchar, .int] := Compact.Scalar.Env.ofRead
    (fun index => (#[5, 257] : Array Int)[index]?)
  let projected : Compact.Scalar.Env [.int] := Compact.Scalar.Env.project shift env
  let operand : Expr [.int] .int := .slot Slot.here
  let expr := Expr.cast .uchar operand
  let renamed := expr.rename shift
  check "typed renaming did not move the int slot past the inserted unsigned char"
    (renamed.erase == .cast .uchar (.slot .int 1))
  check "typed renaming changed the unsigned conversion"
    ((renamed.eval env).toOption == some 1 && (expr.eval projected).toOption == some 1)
  let refused := Expr.cast .schar operand
  match ((refused.rename shift).eval env), refused.eval projected with
  | .error (.unsupported "compact scalar signed cast outside destination range"),
    .error (.unsupported "compact scalar signed cast outside destination range") => pure ()
  | _, _ => throw (IO.userError "typed renaming changed signed cast refusal")
  IO.println "PASS typed scalar renaming: shifted slot, projected value and projected cast refusal"

private def flowBody : IO Unit := do
  let entry : Compact.Scalar.State := #[⟨.int, 257⟩]
  let result : ErasedExpr := .slot .int 2
  let .ok fill := result.admit [.int, .uchar, .int] .int
    | throw (IO.userError "expected the signed-int fill to pass admission")
  let refused := ErasedExpr.cast .schar (.slot .int 0)
  let body : Flow.Body Decl ErasedExpr :=
    ⟨[(.uchar, .cast .uchar (.slot .int 0)), (.int, .cast .int (.slot .uchar 1))],
      .branch result (.seq (.ret fill.erase) (.ret refused)) (.ret (.literal .int 0))⟩
  let finished := body.run semantics entry
  let .ok (.returned value, updated) := finished
    | throw (IO.userError "expected the Flow body to return")
  check "Flow did not pass the narrowed value through both declarations"
    (value == ⟨.int, 1⟩ && updated == #[⟨.int, 257⟩, ⟨.uchar, 1⟩, ⟨.int, 1⟩] &&
      (observeSignedInt finished).toOption == some (some 1))
  match result.admit [.int] .int, result.admit [.int, .uchar, .int] .uchar with
  | .error (.unsupported "compact scalar literal or slot outside typed scope"),
    .error (.unsupported "compact scalar result type mismatch") => pure ()
  | _, _ => throw (IO.userError "expected distinct admission refusals for scope and result type")
  let refusedBody : Flow.Body Decl ErasedExpr := ⟨[], .ret refused⟩
  let .ok checkedCast := refused.admit entry.scope .schar
    | throw (IO.userError "expected static admission before signed cast evaluation")
  match observeSignedInt (refusedBody.run semantics entry), checkedCast.eval entry.env with
  | .error (.unsupported "compact scalar signed cast outside destination range"),
    .error (.unsupported "compact scalar signed cast outside destination range") => pure ()
  | _, _ => throw (IO.userError "expected the reached signed cast to refuse evaluation")
  let narrowReturn : Flow.Body Decl ErasedExpr := ⟨[], .ret (.cast .uchar (.literal .int 1))⟩
  match observeSignedInt (narrowReturn.run semantics entry) with
  | .error (.unsupported "compact scalar return is not a signed int") => pure ()
  | _ => throw (IO.userError "signed-int Flow observation admitted a different result type")
  let mismatchedDecl : Flow.Body Decl ErasedExpr := ⟨[(.uchar, .literal .int 1)], .skip⟩
  match mismatchedDecl.run semantics entry with
  | .error (.unsupported "compact scalar declaration type or value mismatch") => pure ()
  | _ => throw (IO.userError "Flow initialization admitted a declaration without its explicit cast")
  let full := Array.replicate slotLimit (⟨.int, 0⟩ : Compact.Scalar.Value)
  match semantics.initLocal .int ⟨.int, 0⟩ full with
  | .error (.unsupported "compact scalar slot limit") => pure ()
  | _ => throw (IO.userError "Flow initialized a slot beyond the capacity")
  IO.println "PASS scalar Flow body: typed declarations, checked fill, early return and explicit refusals"

private def integerBounds : IO Unit := do
  let ranges : List (IntType × Int × Int) := [
    (.schar, -128, 127), (.uchar, 0, 255),
    (.int, -2147483648, 2147483647), (.uint, 0, 4294967295),
    (.long, -9223372036854775808, 9223372036854775807), (.ulong, 0, 18446744073709551615)]
  for (ty, lo, hi) in ranges do
    let minValue ← primitiveInt "ivmin" (primitive (.ctor .ivMin) [.ctype ty.ctype])
    let maxValue ← primitiveInt "ivmax" (primitive (.ctor .ivMax) [.ctype ty.ctype])
    check s!"{ty.tag}: wrong Core integer bounds" (minValue == lo && maxValue == hi)
    check s!"{ty.tag}: compact and Core disagree at a boundary"
      (ty.inRange minValue && ty.inRange maxValue &&
        !ty.inRange (minValue - 1) && !ty.inRange (maxValue + 1))
  IO.println "PASS Core ivmin/ivmax and adjacent compact range checks for all six LP64 integer types"

private def floating (runtime : Functions.RuntimeInputs) : IO Unit := do
  let ail ← frontend (include_str "compact-c-scalars/float.c")
  let bindings ← checked ((elaborate runtime ail).mapError reprStr)
  let cases : List (UInt64 × UInt64 × Int) := [
    (0x4340000000000000, 0x3ff0000000000000, 1),
    (0x4340000000000000, 0x4000000000000000, 0),
    (0x8000000000000000, 0, 1),
    (0x7ff0000000000000, 0xfff0000000000000, 0),
    (0x7ff8000000000001, 0x3ff0000000000000, 0)]
  for (left, right, expected) in cases do
    let (ending, _) ← runProcedure bindings "scalar_compare"
      [.floating .double ⟨left⟩, .floating .double ⟨right⟩]
    expectCoreInt "binary64 sum/equality" ending expected
  IO.println "PASS binary64: nearest-even tie, representable increment, signed zero, infinities and NaN"

/-- Invoke the pinned Core primitives directly on binary64 bit patterns. -/
private def floatingPrimitives : IO Unit := do
  let floatValue (bits : UInt64) : Val := .object (.floating ⟨bits⟩)
  let negativeZero : UInt64 := 0x8000000000000000
  let maxFinite : UInt64 := 0x7fefffffffffffff
  let positiveInfinity : UInt64 := 0x7ff0000000000000
  for (bits, expected) in [(negativeZero, negativeZero), (maxFinite, positiveInfinity)] do
    let op := primitive (.bin .add) [floatValue bits, floatValue bits]
    let .ok (.object (.floating actual)) := op
      | throw (IO.userError "binary64 addition did not produce a floating object")
    check s!"unexpected binary64 sum bits for {bits}" (actual.bits == expected)
  let negativeInfinity : UInt64 := 0xfff0000000000000
  let .ok (.object (.floating nan)) :=
    primitive (.bin .add) [floatValue positiveInfinity, floatValue negativeInfinity]
    | throw (IO.userError "sum of opposite infinities did not produce a floating object")
  check "sum of opposite infinities did not produce NaN" nan.isNaN
  let convert := fun bits => primitive (.ctor .ivFromFloat)
    [.ctype IntType.int.ctype, floatValue bits]
  let conversions : List (UInt64 × Int × Bool) := [
    (0, 0, true), (negativeZero, 0, true),
    (0x41dffffffff00000, 2147483647, true), -- 2147483647.75
    (0xc1e0000000180000, -2147483648, true), -- -2147483648.75
    (0x41e0000000000000, 2147483648, false),
    (0xc1e0000000200000, -2147483649, false)]
  for (bits, expected, inRange) in conversions do
    let actual ← primitiveInt "ivfromfloat" (convert bits)
    check s!"unexpected binary64 truncation or int range for {bits}"
      (actual == expected && IntType.int.inRange actual == inRange)
  for bits in [positiveInfinity, negativeInfinity, 0x7ff8000000000001] do
    match convert bits with
    | .error (.unsupported "Cerberus Z.of_float overflow exception on NaN or infinity") => pure ()
    | _ => throw (IO.userError "expected the Core nonfinite conversion stop")
  IO.println "PASS direct Core binary64 primitives: signed-zero and overflow bits, signed-int range, NaN and infinity stops"

private def namedArray (runtime : Functions.RuntimeInputs) : IO Unit := do
  let ail ← frontend (include_str "compact-c-scalars/string.c")
  let bindings ← checked ((elaborate runtime ail).mapError reprStr)
  let [(symbol, .definition (_, arrayType@(.mk _ (.array (.mk _ (.basic (.integer .char))) (some 3))))
      initializer)] := bindings.globs
    | throw (IO.userError "expected one elaborated named char[3] definition")
  check "unexpected global initializer symbol" (symbol.description == .objectAddress "scalar_label")
  let some (_, (_, _, pointerType@(.mk _ (.pointer _ (.mk _ (.basic (.integer .char))))), [], _, _)) :=
    bindings.funInfo.find? (fun (sym, _) => sym.description == .id "scalar_decay")
    | throw (IO.userError "expected char pointer return metadata from the decay getter")
  let arraySize ← primitiveInt "array sizeof" (primitive (.ctor .ivSizeof) [.ctype arrayType])
  let pointerSize ← primitiveInt "pointer sizeof" (primitive (.ctor .ivSizeof) [.ctype pointerType])
  check "named array size including terminator or pointer size differs" (arraySize == 3 && pointerSize == 8)
  let initialized := run bindings.toFile ∅ 2000 ⟨.effectExpr initializer ∅, [], {}⟩
  let some (.defined (.object (.pointer pointer@(.allocated id address)))) := initialized.ending
    | throw (IO.userError "initializer did not yield an allocated pointer")
  let (ending, memory) ← runProcedure bindings "scalar_decay" []
    (extendEnv [(symbol, .object (.pointer pointer))] ∅) initialized.finalState.memory
  let some (.defined (.loaded (.specified (.pointer (.allocated returnedId returnedAddress))))) := ending
    | throw (IO.userError "decay did not return a specified allocated pointer")
  let some allocation := memory.allocations.lookup id
    | throw (IO.userError "named array allocation missing")
  check "decay provenance or offset differs" (returnedId == id && returnedAddress == address &&
    allocation.base == address && allocation.size == 3)
  let bytes := (List.range 3).map (fun offset => Mem.Concrete.readByte (address + offset) memory.bytes)
  check "named char array bytes or terminator differ" (bytes == [some 65, some 90, some 0])
  IO.println "PASS named char array: bytes [65, 90, 0], matching base and allocation ID, Core sizeof array 3 and pointer 8"

/-- Check coverage gaps in the selected Lean port after frontend success. -/
private def rejects (runtime : Functions.RuntimeInputs) : IO Unit := do
  for (source, expected) in [
      ("int reject(double x) { return x > 1.0; }",
        "unsupported: exact OCaml float_of_string translation is not ported"),
      ("int reject(double x) { return (int)x; }",
        "unsupported: integer cast source is not a direct integer"),
      ("int reject(int x, double y) { return (double)x > y; }",
        "unsupported: pointer-null cast destination is not a pointer"),
      ("double reject(double x) { return x; }",
        "defined-function variadics, noreturn or unsupported return types are not ported")] do
    let ail ← frontend source
    match elaborate runtime ail with
    | .error (.message message) =>
        check s!"expected elaboration rejection {expected}, observed {message}" (message == expected)
    | _ => throw (IO.userError s!"expected elaboration rejection for {source}")
  let anonymous ← frontend "const char *reject(void) { return \"AZ\"; }"
  check "anonymous string literal unexpectedly elaborated" (!(elaborate runtime anonymous).isOk)
  IO.println "PASS selected Ail elaborator rejects float literal, explicit float casts, float return and anonymous string object"

def main : List String → IO Unit
  | ["--render", path] => do
      let (scope, expr) ← checked (ErasedExpr.decode (← IO.FS.readFile path))
      IO.print (expr.encode scope)
  | [] => do
      let runtime ← runtimeFromCapture
      casts runtime
      typedRenaming
      flowBody
      integerBounds
      floating runtime
      floatingPrimitives
      namedArray runtime
      rejects runtime
  | _ => throw (IO.userError "expected no arguments or --render PATH")
