module

public meta import Silmaril.Compiler.C.Sem.C2Activation.Defs
public meta import Silmaril.Project.CompilesTo.Probe.Defs
public meta import Silmaril.Cerberus.Core.Outcome.Defs

/-! Finite runs of the same typed Ail and its two separately elaborated Core procedures. -/

public meta section

open Silmaril.Cerberus Silmaril.Cerberus.Core
open Silmaril.Project.Shapes.C Silmaril.Project.CompilesTo
open Silmaril.Compile.C.Sem
open Silmaril.Cerberus.Core.Dynamics

private def fuel := 4000
private def sentinel : Int := 91
private def intType : Ctype := .mk [] (.basic (.integer (.signed .int)))

private def memberLoads (file : Program) : Nat → State → List (Int × Int × Int)
  | 0, _ => []
  | fuel + 1, state =>
      match step file ∅ state with
      | .ended .. => []
      | .step transition =>
          let rest := memberLoads file fuel transition.after
          match state.control, transition.action, transition.after.control with
          | .apply (.memory .load) [.ctype (.mk _ (.basic (.integer (.signed .int)))),
              .object (.pointer (.allocated id addr))],
            .memory "Load", .value (.loaded (.specified (.integer value))) => (id, addr, value) :: rest
          | _, _, _ => rest

private def observeAil (program : C2.Prog) (symbol : Sym) (fn : C1.FunDef)
    (fieldRead field : Ail.TypedExpression) (input : Int) : IO (Int × Int) := do
  let result := do
    let (base, mem) ← C1.Memory.alloc {} 8 4
    let mem ← C1.store mem (.int 4 true) base sentinel
    let mem ← C1.store mem (.int 4 true) (base + 4) input
    let caller : C1.Env := {mem}
    let active ← C2.activation program fn [.scalar base] caller
    let (place, _) ← C2.evalL program fuel fn field active
    let addr ← place.addr
    let (loaded, _) ← C2.evalE program fuel fn fieldRead active
    let (value, finish) ← C2.callFn program fuel symbol [.scalar base] caller
    let before ← caller.mem.readBytes base 8
    let after ← finish.mem.readBytes base 8
    pure (addr == base + 4 && before == after && finish.out.isEmpty, loaded, value.int)
  let .ok (true, loaded, value) := result
    | throw (IO.userError "C2 field offset, execution or frame check failed")
  return (loaded, value)

private def observeCore (profile : String) (bindings : Codec.FileBindings) (sourceTag : Sym)
    (input : Int) : IO (Int × Int) := do
  let (params, body) := procParts bindings "f"
  let [(param, _)] := params | throw (IO.userError "expected one Core parameter")
  let [(tag, _)] := bindings.tagDefs | throw (IO.userError "expected one Core tag")
  unless decide (sourceTag.key = tag.key) do throw (IO.userError "Ail/Core tags differ")
  let aggregate : Ctype := .mk [] (.struct tag)
  let pointer : Ctype := .mk [] (.pointer ⟨false, false, false⟩ aggregate)
  let file := bindings.toFile
  let tags := file.tagDefs
  let .ok layout := Mem.Concrete.typeLayout 64 tags aggregate
    | throw (IO.userError "Core layout failed")
  unless layout.size == 8 && layout.align == 4 &&
      layout.members.map (fun (name, _, offset) => (name.name, offset)) ==
        [("sentinel", 0), ("value", 4)] do
    throw (IO.userError "unexpected Core layout")
  let memory : Mem.Concrete.State :=
    {nextId := 2, lastAddress := 4096, allocations := Map.ofList
      [(0, ⟨4096, 8, false, false, some pointer, none, .UB064_modifying_const⟩),
       (1, ⟨8192, 8, false, false, some aggregate, none, .UB064_modifying_const⟩)]}
  let .ok memory := (do
    let (_, memory) ← Mem.Concrete.storeTyped tags memory pointer (.allocated 0 4096)
      (.pointer aggregate (.allocated 1 8192))
    let (_, memory) ← Mem.Concrete.storeTyped tags memory intType (.allocated 1 8192)
      (.integer (.signed .int) sentinel)
    let (_, memory) ← Mem.Concrete.storeTyped tags memory intType (.allocated 1 8196)
      (.integer (.signed .int) input)
    pure memory) | throw (IO.userError "Core seed failed")
  let environment := extendEnv [(param, .object (.pointer (.allocated 0 4096)))] ∅
  let labels := Map.ofList (saves body).reverse
  let start : State := ⟨.effectExpr body environment, [.procedureReturn labels], memory⟩
  let loads := memberLoads file fuel start
  let [(1, 8196, loaded)] := loads
    | throw (IO.userError s!"{profile}: unexpected Core integer loads {repr loads}")
  let execution := run file ∅ fuel start
  let observation := runObservation execution
  let some value := observation.value
    | throw (IO.userError s!"{profile}: missing observation: {observation.json.compress}")
  unless observation.status == "Defined" && observation.specified && observation.stdout == "" do
    throw (IO.userError s!"{profile}: unexpected observation: {observation.json.compress}")
  let finish := execution.finalState.memory
  let .ok (.integer _ finalField, _) := Mem.Concrete.loadTyped tags finish intType (.allocated 1 8196)
    | throw (IO.userError "Core final field unavailable")
  let .ok (.integer _ finalSentinel, _) := Mem.Concrete.loadTyped tags finish intType (.allocated 1 8192)
    | throw (IO.userError "Core final sentinel unavailable")
  unless finalField == input && finalSentinel == sentinel do
    throw (IO.userError "Core field or sentinel was changed")
  return (loaded, value)

private def capturedRuntime (path : String) : IO Elaboration.Functions.RuntimeInputs := do
  let result ← IO.Process.output {cmd := "gzip", args := #["-dc", "--", path]}
  unless result.exitCode == 0 do throw (IO.userError result.stderr)
  let .ok doc := Codec.WellFormed.parseDocument result.stdout
    | throw (IO.userError "could not decode the captured Core document")
  unless doc.commit == "b3e11ea334e95359907d4abf9194f0e7fedc6c6a" &&
      doc.implementation == "gcc_4.9.0_x86_64-apple-darwin10.8.0" do
    throw (IO.userError "unexpected captured runtime identity")
  return {stdlib := doc.bindings.stdlib, impl := doc.bindings.impl, aliases := []}

public def main (args : List String) : IO Unit := do
  let sourcePath :: capturePath :: inputs := args
    | throw (IO.userError "usage: Probe.lean SOURCE CAPTURE INPUT...")
  let source ← IO.FS.readFile sourcePath
  let .ok ail := FrontendAil source | throw (IO.userError "frontend rejected source")
  let .ok explorer := ElabAil ail | throw (IO.userError "explorer Core elaboration rejected source")
  let runtime ← capturedRuntime capturePath
  let (.ok captured, _) := Elaboration.Functions.elaborate
      Silmaril.Compiler.Native.TargetCoherence.linuxLP64 Target.emptyEnvironment runtime ail
      ⟨⟨[]⟩, 100, 100000⟩
    | throw (IO.userError "captured-runtime Core elaboration rejected source")
  let [(symbol, _)] := ail.2.functionDefinitions | throw (IO.userError "expected one Ail function")
  let program := C2.prepare ail
  let some fn := program.funcs[symbol.number]? | throw (IO.userError "C2 prepare lost function")
  let .block _ [returnStmt] := fn.body.node | throw (IO.userError "expected one statement")
  let .return_ result := returnStmt.node | throw (IO.userError "expected return")
  let .cast _ _ cast := result.node | throw (IO.userError "expected outer cast")
  let .cast _ _ fieldRead := cast.node | throw (IO.userError "expected narrowing cast")
  let .rvalue field := fieldRead.node | throw (IO.userError "expected field lvalue conversion")
  let .memberofptr _ member := field.node | throw (IO.userError "expected pointer-member read")
  let .int 4 true := Silmaril.Compile.C.typeOf fieldRead
    | throw (IO.userError "expected signed 32-bit field")
  let .int 1 false := Silmaril.Compile.C.typeOf cast
    | throw (IO.userError "expected unsigned 8-bit cast")
  unless member.name == "value" do throw (IO.userError "wrong Ail member")
  let [(sourceTag, _)] := ail.2.tagDefinitions | throw (IO.userError "expected one Ail tag")
  let sourceType : Ctype := .mk [] (.struct sourceTag)
  let .ok (8, 4) := program.sizeAlign sourceType | throw (IO.userError "unexpected Ail layout")
  let .ok (0, _) := program.member sourceType ⟨.unknown, "sentinel"⟩
    | throw (IO.userError "unexpected Ail sentinel offset")
  let .ok (4, _) := program.member sourceType member
    | throw (IO.userError "unexpected Ail value offset")
  for text in inputs do
    let some input := text.toInt? | throw (IO.userError s!"invalid int: {text}")
    let (ailLoaded, c2Value) ← observeAil program symbol fn fieldRead field input
    let (explorerLoaded, explorerValue) ← observeCore "explorer" explorer sourceTag input
    let (capturedLoaded, capturedValue) ← observeCore "captured" captured sourceTag input
    unless ailLoaded == input && explorerLoaded == input && capturedLoaded == input do
      throw (IO.userError s!"signed-int field load disagrees at input {input}")
    IO.println s!"{input}\t{ailLoaded}\t{c2Value}\t{explorerValue}\t{capturedValue}"
