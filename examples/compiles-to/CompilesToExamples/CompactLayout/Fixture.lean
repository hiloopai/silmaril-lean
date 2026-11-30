module

public import Silmaril.Compiler.C.Compact.Layout.Codec
public import Silmaril.Compiler.C.Sem.C2.Defs
public import Silmaril.Compiler.Native.Layout.Defs
public import Silmaril.Project.CompilesTo.Probe.Defs
public import Silmaril.Cerberus.Core.Outcome.Defs

@[expose] public section
namespace CompilesToExamples.CompactLayout

open Silmaril.Cerberus Silmaril.Cerberus.Ail Silmaril.Cerberus.Core
open Silmaril.Cerberus.Core.Dynamics
open Silmaril.Compile.C.Sem Silmaril.Compiler.C.Compact.Layout
open Silmaril.Project.CompilesTo Silmaril.Project.Shapes.C

def cText : String := include_str "../../compact-layout/member.c"

def plainAnnots (annots : List Annot) : Bool :=
  annots.all fun | .loc _ => true | _ => false

def matchesSigned (ty : Ctype) (expected : SignedType) : Bool :=
  match ty with
  | .mk annots (.basic (.integer integer)) => plainAnnots annots && integer == expected.integerType
  | _ => false

def matchesPointer (ty : Ctype) (tag : Sym) : Bool :=
  match ty with
  | .mk outer (.pointer ⟨false, false, false⟩ (.mk inner (.struct actual))) =>
    plainAnnots outer && plainAnnots inner && actual.key == tag.key
  | _ => false

def matchesField (shape : Slab)
    (entry : Identifier × (Attributes × Option Alignment × Qualifiers × Ctype)) (field : Field) :
    Bool :=
  match entry, shape.member field with
  | (name, .mk [], none, ⟨false, false, false⟩, ty), some member =>
    name.name == field.name && matchesSigned ty member.ty
  | _, _ => false

structure MemberFixture where
  fn : Sym
  tag : Sym
  ref : StructRef
  origin : Loc

def MemberFixture.expr (fixture : MemberFixture) : Expr := .member fixture.ref .value

open Silmaril.Cerberus.Cabs.Wire in
def MemberFixture.originText (fixture : MemberFixture) : String :=
  "" |> open_ "compact-c-layout-origins-v1" |> arg
    (fun out => out |> open_ "origin" |> arg (emitNat 0)
      |> arg (Silmaril.Cerberus.Cabs.Codec.emitLoc fixture.origin) |> close)
    |> close |> (·.push '\n')

/-- Recognize this fixture's single direct member return and use its exact tag
and member-expression location. The object ID is the seed's entry binding. -/
def projectMember (program : TypedProgram) : Except String MemberFixture := do
  let σ := program.2
  let [(tag, _, .mk [], .struct members none)] := σ.tagDefinitions
    | throw "expected a single ordinary complete struct"
  let shape := Slab.padded
  unless members.length == shape.fields.length &&
      (members.zip shape.fields).all (fun (entry, field) => matchesField shape entry field) do
    throw "expected the naturally aligned signed-char/int/signed-char slab"
  let [(fn, definition)] := σ.functionDefinitions | throw "expected a single definition"
  let [(declFn, _, .mk [], .function _ (⟨false, false, false⟩, result)
    [(⟨false, false, false⟩, arg, false)] false false false)] := σ.declarations
    | throw "expected one ordinary function declaration with one parameter"
  unless definition.attrs == .mk [] && fn.key == declFn.key && fn.description == .id "read_value" &&
      matchesSigned result .sint && matchesPointer arg tag &&
      σ.objectDefinitions.isEmpty && σ.staticAssertions.isEmpty do
    throw "expected only read_value with the exact parameter and result types"
  let [parameter] := definition.params | throw "expected one parameter"
  let .mk _ ⟨false, none⟩ (.mk []) (.block [] [
    .mk _ ⟨false, none⟩ (.mk []) (.return_
      (.mk (.rvalue (.basic (.integer (.concrete (.signed .int))))) _ _ (.rvalue
        (.mk (.lvalue ⟨false, false, false⟩ fieldType false) _ loc (.memberofptr
          (.mk (.rvalue (.pointer ⟨false, false, false⟩ (.mk _ (.struct pointee)))) _ _ (.rvalue
            (.mk (.lvalue ⟨false, false, false⟩ parameterType false) _ _ (.ident used)))) field)))))]) :=
    definition.body | throw "expected direct return of a pointer member lvalue"
  unless parameter.key == used.key && pointee.key == tag.key &&
      matchesPointer parameterType tag && matchesSigned fieldType .sint && field.name == "value" do
    throw "unexpected parameter identity or direct member"
  return ⟨fn, tag, ⟨0, tag.number, shape⟩, loc⟩

def seedValue : Field → Int
  | .prefix => -3
  | .value => 37
  | .tail => 9

def MemberFixture.compact (fixture : MemberFixture) : Silmaril.Compiler.C.Compact.Layout.State :=
  { objects := fun id =>
      if id = fixture.ref.object then
        some (.struct fixture.ref.tag fixture.ref.shape (some ∘ seedValue))
      else none }

def MemberFixture.c2Seed (fixture : MemberFixture) : Except C0.Stop (Nat × C1.Env) := do
  let (base, mem) ← ({} : C1.Memory).alloc fixture.ref.shape.size fixture.ref.shape.align
  let mut mem := mem
  for field in fixture.ref.shape.fields do
    let some member := fixture.ref.shape.member field | throw (.unsupported "missing seed field")
    mem ← C1.store mem (.int member.ty.width true) (base + member.offset) (seedValue field)
  return (base, { mem })

def MemberFixture.c2Result (fixture : MemberFixture) (program : TypedProgram) : Option Int := do
  let (base, entry) ← fixture.c2Seed.toOption
  let (.scalar result, _) ← (C2.callFn (C2.prepare program) 80 fixture.fn [.scalar base] entry).toOption
    | none
  return result

def coreObjectId : Int := 7
def coreObjectBase : Int := 8192
def coreParamBase : Int := 12288

def MemberFixture.aggregate (fixture : MemberFixture) : Ctype := .mk [] (.struct fixture.tag)

def MemberFixture.pointer (fixture : MemberFixture) : Ctype :=
  .mk [] (.pointer ⟨false, false, false⟩ fixture.aggregate)

def MemberFixture.coreSeed (fixture : MemberFixture) (core : Codec.FileBindings) :
    Except Mem.Concrete.Failure Mem.Concrete.State := do
  let tags := core.toFile.tagDefs
  let memory : Mem.Concrete.State :=
    { nextId := 8, lastAddress := coreParamBase, allocations := Map.ofList
        [(0, ⟨coreParamBase, 8, false, false, some fixture.pointer, none, .UB064_modifying_const⟩),
         (coreObjectId, ⟨coreObjectBase, fixture.ref.shape.size, false, false, some fixture.aggregate,
           none, .UB064_modifying_const⟩)] }
  let (_, memory) ← Mem.Concrete.storeTyped tags memory fixture.pointer (.allocated 0 coreParamBase)
    (.pointer fixture.aggregate (.allocated coreObjectId coreObjectBase))
  let mut memory := memory
  for field in fixture.ref.shape.fields do
    let some member := fixture.ref.shape.member field | throw (.invalid "missing seed field")
    let (_, updated) ← Mem.Concrete.storeTyped tags memory member.ty.ctype
      (.allocated coreObjectId (coreObjectBase + member.offset))
      (.integer member.ty.integerType (seedValue field))
    memory := updated
  return memory

/-- The same compact object maps to an aligned C2 extent and to live Core
allocation 7. Compare typed, initialized observations at every member path. -/
def MemberFixture.entriesRelated (fixture : MemberFixture) (core : Codec.FileBindings) : Bool := Id.run do
  let .ok (base, c2) := fixture.c2Seed | return false
  let .ok memory := fixture.coreSeed core | return false
  let some alloc := memory.allocations.lookup coreObjectId | return false
  let some paramAlloc := memory.allocations.lookup (0 : Int) | return false
  let some (.mk [] (.struct tag)) := alloc.objectType | return false
  let tags := core.toFile.tagDefs
  let .ok (.pointer (.mk [] (.struct pointerTag)) (.allocated id address), _) :=
    Mem.Concrete.loadTyped tags memory fixture.pointer (.allocated 0 coreParamBase) | return false
  unless id == coreObjectId && address == alloc.base && tag.key == fixture.tag.key &&
      pointerTag.key == fixture.tag.key && alloc.base == coreObjectBase &&
      alloc.size == (fixture.ref.shape.size : Int) && !memory.dead.contains id && !alloc.exposed &&
      paramAlloc.base == coreParamBase && paramAlloc.size == 8 && !memory.dead.contains 0 &&
      base % fixture.ref.shape.align == 0 && c2.mem.valid base fixture.ref.shape.size &&
      alloc.base % fixture.ref.shape.align == 0 do
    return false
  for field in fixture.ref.shape.fields do
    let .ok (location, some expected) := locateMember fixture.compact fixture.ref field | return false
    let member := location.member
    let .ok c2Value := C1.load c2.mem (.int member.ty.width true) (base + member.offset)
      | return false
    let .ok (.integer ty coreValue, _) := Mem.Concrete.loadTyped tags memory member.ty.ctype
        (.allocated id (address + member.offset))
      | return false
    unless member.ty.fits expected && c2Value == expected &&
        ty == member.ty.integerType && coreValue == expected do
      return false
  return true

def MemberFixture.coreResult (fixture : MemberFixture) (core : Codec.FileBindings) :
    Option (Int × Nat) := do
  let [(symbol, .object .pointer)] := (procParts core "read_value").1 | none
  let body := (procParts core "read_value").2
  let memory ← fixture.coreSeed core |>.toOption
  let environment := extendEnv [(symbol, .object (.pointer (.allocated 0 coreParamBase)))] ∅
  let labels := Map.ofList (saves body).reverse
  let execution := run core.toFile ∅ 200 ⟨.effectExpr body environment, [.procedureReturn labels], memory⟩
  let some (.defined (.loaded (.specified (.integer result)))) := execution.ending | none
  return (result, execution.actions.length)

def sizeofC : String := include_str "../../compact-layout/sizeof.c"
def offsetofC : String := include_str "../../compact-layout/offsetof.c"
def offsetC : String := include_str "../../compact-layout/offset.c"

/-- Evaluate the pinned layout operation selected by the exact returned Ail
query node. There is no general Ail evaluator call here. -/
def queryResult (program : TypedProgram) : Option Int := do
  let [(_, definition)] := program.2.functionDefinitions | none
  let .mk _ _ _ (.block [] [.mk _ _ _ (.return_ (.mk _ _ _ node))]) := definition.body | none
  let tags ← (Silmaril.Compiler.Native.Layout.tagsOf program.2).toOption
  match node with
  | .sizeof _ ty => (Mem.Concrete.typeLayout 64 tags ty).toOption.map (·.size)
  | .offsetof (.mk _ (.struct tag)) field => do
    let members ← (Mem.Concrete.memberOffsets 64 tags tag).toOption
    let (_, _, atByte) ← members.find? fun (name, _, _) => name.key == field.key
    return atByte
  | _ => none

end CompilesToExamples.CompactLayout
