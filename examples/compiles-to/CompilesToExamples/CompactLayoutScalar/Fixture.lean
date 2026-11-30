module

public import CompilesToExamples.CompactLayout.Fixture
public import CompilesToExamples.CompactLayoutScalar.Model
public import Silmaril.Compiler.C.Sem.C2Activation.Defs

public section
namespace CompilesToExamples.CompactLayoutScalar

open Silmaril.Cerberus Silmaril.Cerberus.Ail Silmaril.Cerberus.Core
open Silmaril.Cerberus.Core.Dynamics Silmaril.Compile.C.Sem
open Silmaril.Compiler.C.Compact Silmaril.Project.CompilesTo

structure Fixture where
  member : CompactLayout.MemberFixture
  fieldRead : TypedExpression
  field : TypedExpression
  innerCast : Loc
  outerCast : Loc
  continuation : Scalar.ErasedExpr

@[expose] def Fixture.view (fixture : Fixture) : Layout.Projection :=
  CompilesToExamples.CompactLayoutScalar.view fixture.member.tag.number CompactLayout.coreObjectId.toNat

/-- Recognize the two typed cast nodes and project their direct member operand.
The member checker sees the original typed operand and checks its parameter, tag and schema. -/
@[expose] def project (program : TypedProgram) : Except String Fixture := do
  let [(fn, definition)] := program.2.functionDefinitions | throw "expected one function"
  let .mk blockLoc desug attrs (.block bindings [
      .mk retLoc retDesug retAttrs (.return_ result)]) := definition.body
    | throw "expected a single return"
  let .cast ⟨false, false, false⟩ toInt inner := result.node | throw "expected outer cast"
  let .cast ⟨false, false, false⟩ toByte fieldRead := inner.node | throw "expected inner cast"
  let .rvalue field := fieldRead.node | throw "expected a field lvalue conversion"
  let .int 4 true := Silmaril.Compile.C.typeOf result | throw "expected signed-int result"
  let .int 1 false := Silmaril.Compile.C.typeOf inner | throw "expected unsigned-char intermediate"
  let .int 4 true := Silmaril.Compile.C.typeOf fieldRead | throw "expected signed-int operand"
  let .mk annots (.basic (.integer (.unsigned .ichar))) := toByte
    | throw "expected unsigned-char destination"
  unless CompactLayout.matchesSigned toInt .sint && CompactLayout.plainAnnots annots do
    throw "unexpected cast destination type"
  let body := .mk blockLoc desug attrs (.block bindings [ .mk retLoc retDesug retAttrs (.return_ fieldRead)])
  let member ← CompactLayout.projectMember
    (program.1, { program.2 with functionDefinitions := [(fn, { definition with body })] })
  return ⟨member, fieldRead, field, inner.loc, result.loc, code⟩

open Silmaril.Cerberus.Cabs.Wire in
def Fixture.origins (fixture : Fixture) : String :=
  let emit name loc := fun out => out |> open_ name |> arg (Silmaril.Cerberus.Cabs.Codec.emitLoc loc) |> close
  "" |> open_ "compact-c-layout-scalar-origins-v1"
    |> arg (emit "member" fixture.member.origin)
    |> arg (emit "cast-uchar" fixture.innerCast)
    |> arg (emit "cast-int" fixture.outerCast)
    |> close |> (·.push '\n')

def fuel : Nat := 4000

def describeStop : C0.Stop → String
  | .exit exitCode _ => s!"exited with status {exitCode}"
  | .abort _ => "aborted"
  | .undefined why => s!"undefined: {why}"
  | .outOfFuel => "exhausted fuel"
  | .unsupported why => s!"unsupported: {why}"

private def expected (label : String) (condition : Bool) : Except String Unit := do
  unless condition do throw label

private def c2SeedMatches (ref : Layout.StructRef) (base : Nat) (mem : C1.Memory)
    (n : Int) : Bool :=
  base % ref.shape.align == 0 && mem.valid base ref.shape.size &&
    ref.shape.fields.all fun field =>
      match ref.shape.member field, cells n field with
      | some member, some value =>
        match C1.load mem (.int member.ty.width true) (base + member.offset) with
        | .ok loaded => loaded == value
        | .error _ => false
      | _, _ => false

def Fixture.runC2 (fixture : Fixture) (ail : TypedProgram) (n : Int) :
    Except String (Int × Int) := do
  let execution : Except C0.Stop (Int × Int) := do
    let program := C2.prepare ail
    let some fn := program.funcs[fixture.member.fn.number]?
      | throw (.unsupported "missing read_value")
    let ref := fixture.view.ref
    let .ok (12, 4) := program.sizeAlign fixture.member.aggregate
      | throw (.unsupported "unexpected C2 slab layout")
    let .ok (4, memberType) := program.member fixture.member.aggregate ⟨.unknown, "value"⟩
      | throw (.unsupported "unexpected C2 member offset")
    unless CompactLayout.matchesSigned memberType .sint do
      throw (.unsupported "unexpected C2 member type")
    let (base, initial) ← fixture.member.c2Seed
    let mem ← C1.store initial.mem (.int 4 true) (base + fixture.view.member.offset) n
    let caller := { initial with mem }
    let args : List C2.Val := [.scalar base]
    let active ← C2.activation program fn args caller
    let (place, _) ← C2.evalL program fuel fn fixture.field active
    let address ← place.addr
    let (observed, _) ← C2.evalE program fuel fn fixture.fieldRead active
    let (.scalar result, final) ← C2.callFn program fuel fixture.member.fn args caller
      | throw (.unsupported "expected C2 scalar result")
    unless c2SeedMatches ref base caller.mem n do
      throw (.unsupported "C2 seed differs from the compact object")
    unless address == base + fixture.view.member.offset do
      throw (.unsupported "C2 loaded from a different offset")
    unless c2SeedMatches ref base final.mem n && final.out.isEmpty do
      throw (.unsupported "C2 call changed the initialized fields or produced output")
    return (observed, result)
  execution.mapError describeStop

private def Fixture.coreSeedMatches (fixture : Fixture) (tags : Mem.Concrete.Tags)
    (mem : Mem.Concrete.State) (n : Int) : Bool := Id.run do
  let id := CompactLayout.coreObjectId
  let some alloc := mem.allocations.lookup id | return false
  let some (.mk [] (.struct tag)) := alloc.objectType | return false
  let ref := fixture.view.ref
  unless id.toNat == ref.object && tag.number == ref.tag && tag.key == fixture.member.tag.key &&
      alloc.base == CompactLayout.coreObjectBase && alloc.size == (ref.shape.size : Int) &&
      alloc.base % ref.shape.align == 0 && !mem.dead.contains id && !alloc.exposed do
    return false
  for field in ref.shape.fields do
    let .ok (location, some expected) := Layout.locateMember (entry ref.tag ref.object n) ref field
      | return false
    let member := location.member
    let .ok (.integer ty value, _) := Mem.Concrete.loadTyped tags mem member.ty.ctype
        (.allocated id (alloc.base + member.offset)) | return false
    unless member.ty.fits expected && ty == member.ty.integerType && value == expected do return false
  return true

/-- Inspect the transitions of the same bounded default schedule used by the Core runner. -/
private def signedLoads (file : Program) : Nat → State → List (Int × Int × Int)
  | 0, _ => []
  | remaining + 1, state =>
    match step file ∅ state with
    | .ended .. => []
    | .step transition =>
      let rest := signedLoads file remaining transition.after
      match state.control, transition.action, transition.after.control with
      | .apply (.memory .load) [.ctype (.mk _ (.basic (.integer (.signed .int)))),
          .object (.pointer (.allocated id address))],
        .memory "Load", .value (.loaded (.specified (.integer value))) => (id, address, value) :: rest
      | _, _, _ => rest

def Fixture.runCore (fixture : Fixture) (core : Codec.FileBindings) (n : Int) :
    Except String (Int × Int × Nat) := do
  let (params, body) := procParts core "read_value"
  let [(param, .object .pointer)] := params | throw "expected one Core pointer parameter"
  let file := core.toFile
  let tags := file.tagDefs
  let .ok layout := Mem.Concrete.typeLayout 64 tags fixture.member.aggregate
    | throw "missing Core aggregate layout"
  expected "unexpected Core slab layout" (layout.size == 12 && layout.align == 4 &&
    layout.members.map (fun (name, ty, offset) =>
      (name.name, offset, CompactLayout.matchesSigned ty (if name.name == "value" then .sint else .schar))) ==
        [("prefix", 0, true), ("value", 4, true), ("tail", 8, true)])
  let .ok seed := fixture.member.coreSeed core | throw "could not seed Core memory"
  let id := CompactLayout.coreObjectId
  let address := CompactLayout.coreObjectBase + fixture.view.member.offset
  let .ok (_, memory) := Mem.Concrete.storeTyped tags seed fixture.view.member.ty.ctype
      (.allocated id address) (.integer (.signed .int) n)
    | throw "could not initialize the Core value field"
  let paramBase := CompactLayout.coreParamBase
  let some paramAlloc := memory.allocations.lookup (0 : Int) | throw "missing parameter allocation"
  let .ok (.pointer (.mk [] (.struct tag)) (.allocated pointedId base), _) :=
    Mem.Concrete.loadTyped tags memory fixture.member.pointer (.allocated 0 paramBase)
    | throw "missing stored Core pointer"
  expected "Core parameter provenance mismatch"
    (!memory.dead.contains 0 && paramAlloc.base == paramBase && paramAlloc.size == 8 &&
      decide (paramAlloc.objectType = some fixture.member.pointer) && pointedId == id && base == CompactLayout.coreObjectBase && tag.key == fixture.member.tag.key)
  expected "Core seed differs from the compact object" (fixture.coreSeedMatches tags memory n)
  let env := extendEnv [(param, .object (.pointer (.allocated 0 paramBase)))] ∅
  let start : State := ⟨.effectExpr body env, [.procedureReturn (Map.ofList (saves body).reverse)], memory⟩
  let [(loadedId, loadedAddress, observed)] := signedLoads file fuel start
    | throw "expected one Core signed-int member load"
  expected "Core loaded from a different object or offset" (loadedId == id && loadedAddress == address)
  let execution := run file ∅ fuel start
  let some (.defined (.loaded (.specified (.integer result)))) := execution.ending
    | throw "expected a specified Core return within fuel"
  expected "Core final object differs from the compact object"
    (fixture.coreSeedMatches tags execution.finalState.memory n)
  return (observed, result, execution.actions.length)

end CompilesToExamples.CompactLayoutScalar
