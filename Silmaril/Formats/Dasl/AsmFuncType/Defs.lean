module

public import Batteries.Data.List.Basic
public import Silmaril.Formats.Dasl.Encode.Thms
public import Silmaril.Formats.Dasl.Wire.Canonical.Defs

/-! # DASL assembly function types (`silmaril/asm-func-type/v1`)

Separates the abstract value-level signature (`TypeSig`) from concrete machine
storage bindings and calling-convention effects (`AbiBinding`), and separates
both checked facts from optional non-checked metadata (`Annotation`).
Neither symbol names, placement addresses, code bytes, nor proof claims belong
in this type object.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.AsmFuncType

/-- Abstract scalar value types, independent of machine registers or stack slots. -/
inductive ValueType where
  | i8 | i16 | i32 | i64 | bool | ptr
  deriving DecidableEq, Repr

def ValueType.bitWidth : ValueType → Nat
  | .i8 => 8
  | .i16 => 16
  | .i32 => 32
  | .i64 => 64
  | .bool => 1
  | .ptr => 64

/-- Pure abstract value signature: parameter types and return value types. -/
structure TypeSig where
  params : List ValueType
  returns : List ValueType
  deriving DecidableEq, Repr

/-- Versioned calling convention tag. Unknown conventions are rejected on decode. -/
inductive CallingConv where
  | sysv64
  deriving DecidableEq, Repr

/-- Architectural x86-64 general-purpose registers with a fixed canonical order. -/
inductive RegId where
  | rax | rbx | rcx | rdx | rsi | rdi | rbp | rsp
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

def RegId.rank : RegId → Nat
  | .rax => 0 | .rbx => 1 | .rcx => 2 | .rdx => 3
  | .rsi => 4 | .rdi => 5 | .rbp => 6 | .rsp => 7
  | .r8 => 8  | .r9 => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

def regLT (a b : RegId) : Prop := a.rank < b.rank

instance : DecidableRel regLT := fun a b => inferInstanceAs (Decidable (a.rank < b.rank))

/-- Concrete storage binding location for one parameter or return value. -/
inductive BindingLoc where
  | reg (name : RegId) (widthBits : UInt64)
  | stack (offsetBytes : Int64) (widthBits : UInt64)
  deriving DecidableEq, Repr

/-- Supported memory effect summaries for assembly functions. -/
inductive MemoryEffect where
  | none | readOnly | readWrite
  deriving DecidableEq, Repr

/-- Supported stack/frame effect summaries for assembly functions. -/
inductive StackEffect where
  | returnSlotOnly
  | frameBytes (maxBytes : UInt64)
  deriving DecidableEq, Repr

/-- Concrete machine ABI binding: calling convention, parameter/return storage
locations, register clobber/preservation sets, flags, and memory/stack effects. -/
structure AbiBinding where
  conv : CallingConv
  paramLocs : List BindingLoc
  returnLocs : List BindingLoc
  clobbered : List RegId
  preserved : List RegId
  clobbersFlags : Bool
  memoryEffect : MemoryEffect
  stackEffect : StackEffect
  deriving DecidableEq, Repr

/-- Optional, non-checked metadata attached to a type, IR envelope, function
object, or bag manifest. Consumers must not treat annotations as checked facts. -/
structure Annotation where
  key : String
  value : String
  deriving DecidableEq, Repr

/-- Checked assembly function type pairing an abstract `TypeSig`, a concrete
`AbiBinding`, and optional unchecked `annotations`. -/
structure FuncType where
  typeSig : TypeSig
  abi : AbiBinding
  annotations : List Annotation
  deriving DecidableEq, Repr

/-- A storage location's bit width must accommodate the abstract scalar value,
and `rsp` may not be bound as a scalar value register. -/
def BindingLoc.compatible (ty : ValueType) : BindingLoc → Prop
  | .reg r width =>
    r ≠ .rsp ∧ (width = 8 ∨ width = 16 ∨ width = 32 ∨ width = 64) ∧
      ty.bitWidth ≤ width.toNat
  | .stack _ width =>
    (width = 8 ∨ width = 16 ∨ width = 32 ∨ width = 64) ∧
      ty.bitWidth ≤ width.toNat

instance (ty : ValueType) (loc : BindingLoc) : Decidable (loc.compatible ty) := by
  cases loc <;> unfold BindingLoc.compatible <;> infer_instance

def BindingLoc.isReg : BindingLoc → Option RegId
  | .reg r _ => some r
  | .stack _ _ => none

def AnnotationsWF (anns : List Annotation) : Prop :=
  (∀ a ∈ anns, a.key ≠ "") ∧ (anns.map Annotation.key).IsChain (· < ·)

instance (anns : List Annotation) : Decidable (AnnotationsWF anns) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Well-formedness of an assembly function type:
1. Parameter and return storage arities match `typeSig`.
2. Every parameter and return storage location is width-compatible with its type.
3. Parameter locations are distinct, and return locations are distinct.
4. `clobbered` and `preserved` register lists are strictly sorted in canonical
   `RegId.rank` order and mutually disjoint.
5. No return register is simultaneously declared `preserved`.
6. Optional annotation keys are non-empty and strictly sorted. -/
def FuncType.WF (t : FuncType) : Prop :=
  t.abi.paramLocs.length = t.typeSig.params.length ∧
  t.abi.returnLocs.length = t.typeSig.returns.length ∧
  (List.zipWith (fun ty loc => decide (loc.compatible ty)) t.typeSig.params t.abi.paramLocs).all id = true ∧
  (List.zipWith (fun ty loc => decide (loc.compatible ty)) t.typeSig.returns t.abi.returnLocs).all id = true ∧
  t.abi.paramLocs.Nodup ∧
  t.abi.returnLocs.Nodup ∧
  t.abi.clobbered.IsChain regLT ∧
  t.abi.preserved.IsChain regLT ∧
  (∀ r ∈ t.abi.clobbered, r ∉ t.abi.preserved) ∧
  (∀ loc ∈ t.abi.returnLocs, ∀ r w, loc = .reg r w → r ∉ t.abi.preserved) ∧
  AnnotationsWF t.annotations

instance (t : FuncType) : Decidable t.WF := by
  unfold FuncType.WF
  haveI : ∀ loc : BindingLoc, Decidable (∀ r w, loc = .reg r w → r ∉ t.abi.preserved) := fun loc =>
    match loc with
    | .reg r _ => decidable_of_iff (r ∉ t.abi.preserved) ⟨fun h _ _ eq => by cases eq; exact h, fun h => h _ _ rfl⟩
    | .stack _ _ => isTrue fun _ _ eq => by cases eq
  infer_instance

abbrev CheckedFuncType := { t : FuncType // t.WF }

def FuncType.check (t : FuncType) : Bool := decide t.WF

def FuncType.checked? (t : FuncType) : Option CheckedFuncType :=
  if h : t.WF then some ⟨t, h⟩ else none

/-- Versioned schema tag for standalone assembly function types. -/
def version : String := "silmaril/asm-func-type/v1"

namespace Shape

variable {Ref Name : Type}

def valueType : Encode.TotalCodec ValueType (Tree Ref Name) where
  encode
    | .i8 => .string "i8"
    | .i16 => .string "i16"
    | .i32 => .string "i32"
    | .i64 => .string "i64"
    | .bool => .string "bool"
    | .ptr => .string "ptr"
  decode?
    | .string "i8" => some .i8
    | .string "i16" => some .i16
    | .string "i32" => some .i32
    | .string "i64" => some .i64
    | .string "bool" => some .bool
    | .string "ptr" => some .ptr
    | _ => none
  recovers t := by cases t <;> rfl

def typeSig : Encode.TotalCodec TypeSig (Tree Ref Name) where
  encode s := Encode.list.encode
    [(Encode.listOf valueType).encode s.params, (Encode.listOf valueType).encode s.returns]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [ps, rs] =>
      return ⟨← (Encode.listOf valueType).decode? ps, ← (Encode.listOf valueType).decode? rs⟩
    | _ => none
  recovers s := by cases s; simp [Encode.TotalCodec.recovers]

def callingConv : Encode.TotalCodec CallingConv (Tree Ref Name) where
  encode
    | .sysv64 => .string "sysv64"
  decode?
    | .string "sysv64" => some .sysv64
    | _ => none
  recovers c := by cases c; rfl

def regId : Encode.TotalCodec RegId (Tree Ref Name) where
  encode
    | .rax => .string "rax" | .rbx => .string "rbx" | .rcx => .string "rcx" | .rdx => .string "rdx"
    | .rsi => .string "rsi" | .rdi => .string "rdi" | .rbp => .string "rbp" | .rsp => .string "rsp"
    | .r8 => .string "r8"   | .r9 => .string "r9"   | .r10 => .string "r10" | .r11 => .string "r11"
    | .r12 => .string "r12" | .r13 => .string "r13" | .r14 => .string "r14" | .r15 => .string "r15"
  decode?
    | .string "rax" => some .rax | .string "rbx" => some .rbx | .string "rcx" => some .rcx | .string "rdx" => some .rdx
    | .string "rsi" => some .rsi | .string "rdi" => some .rdi | .string "rbp" => some .rbp | .string "rsp" => some .rsp
    | .string "r8" => some .r8   | .string "r9" => some .r9   | .string "r10" => some .r10 | .string "r11" => some .r11
    | .string "r12" => some .r12 | .string "r13" => some .r13 | .string "r14" => some .r14 | .string "r15" => some .r15
    | _ => none
  recovers r := by cases r <;> rfl

def bindingLoc : Encode.TotalCodec BindingLoc (Tree Ref Name) where
  encode
    | .reg r w => Encode.list.encode [.string "reg", regId.encode r, .i64 w]
    | .stack off w => Encode.list.encode [.string "stack", .i64 off.toUInt64, .i64 w]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string "reg", r, .i64 w] => return .reg (← regId.decode? r) w
    | [.string "stack", .i64 off, .i64 w] => return .stack off.toInt64 w
    | _ => none
  recovers loc := by cases loc <;> simp [Encode.TotalCodec.recovers]

def memoryEffect : Encode.TotalCodec MemoryEffect (Tree Ref Name) where
  encode
    | .none => .string "none"
    | .readOnly => .string "read-only"
    | .readWrite => .string "read-write"
  decode?
    | .string "none" => some .none
    | .string "read-only" => some .readOnly
    | .string "read-write" => some .readWrite
    | _ => none
  recovers m := by cases m <;> rfl

def stackEffect : Encode.TotalCodec StackEffect (Tree Ref Name) where
  encode
    | .returnSlotOnly => Encode.list.encode [.string "return-slot-only"]
    | .frameBytes n => Encode.list.encode [.string "frame-bytes", .i64 n]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string "return-slot-only"] => some .returnSlotOnly
    | [.string "frame-bytes", .i64 n] => some (.frameBytes n)
    | _ => none
  recovers s := by cases s <;> rfl

def abiBinding : Encode.TotalCodec AbiBinding (Tree Ref Name) where
  encode a := Encode.list.encode
    [callingConv.encode a.conv,
      (Encode.listOf bindingLoc).encode a.paramLocs,
      (Encode.listOf bindingLoc).encode a.returnLocs,
      (Encode.listOf regId).encode a.clobbered,
      (Encode.listOf regId).encode a.preserved,
      .bool a.clobbersFlags,
      memoryEffect.encode a.memoryEffect,
      stackEffect.encode a.stackEffect]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [conv, params, rets, clob, pres, .bool flags, mem, stk] =>
      return ⟨← callingConv.decode? conv,
        ← (Encode.listOf bindingLoc).decode? params,
        ← (Encode.listOf bindingLoc).decode? rets,
        ← (Encode.listOf regId).decode? clob,
        ← (Encode.listOf regId).decode? pres,
        flags,
        ← memoryEffect.decode? mem,
        ← stackEffect.decode? stk⟩
    | _ => none
  recovers a := by cases a; simp [Encode.TotalCodec.recovers]

def annotation : Encode.TotalCodec Annotation (Tree Ref Name) where
  encode a := Encode.list.encode [.string a.key, .string a.value]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string k, .string v] => some ⟨k, v⟩
    | _ => none
  recovers _ := rfl

/-- Raw untagged body codec `[typeSig, abiBinding, annotations]`, reusable inside
composite objects such as `FunctionObj` and `BagManifest`. -/
def body : Encode.TotalCodec FuncType (Tree Ref Name) where
  encode t := Encode.list.encode
    [typeSig.encode t.typeSig, abiBinding.encode t.abi, (Encode.listOf annotation).encode t.annotations]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [sig, abi, anns] =>
      return ⟨← typeSig.decode? sig, ← abiBinding.decode? abi,
        ← (Encode.listOf annotation).decode? anns⟩
    | _ => none
  recovers t := by cases t; simp [Encode.TotalCodec.recovers]

/-- Versioned standalone envelope `["silmaril/asm-func-type/v1", body]`. -/
def funcType : Encode.TotalCodec FuncType (Tree Ref Name) where
  encode t := Encode.list.encode [.string version, body.encode t]
  decode? tree := do
    let [.string tag, payload] ← Encode.list.decode? tree | none
    if tag ≠ version then none else body.decode? payload
  recovers t := by simp [Encode.TotalCodec.recovers]

end Shape

def toDasl {Ref Name : Type} (t : CheckedFuncType) : Tree Ref Name :=
  Shape.funcType.encode t.val

def fromDasl? {Ref Name : Type} (tree : Tree Ref Name) : Option CheckedFuncType := do
  let t ← Shape.funcType.decode? tree
  t.checked?

def wireEncode? (t : CheckedFuncType) : Option ByteArray :=
  Wire.renderBounded? (toDasl t)

def wireDecode? (bytes : ByteArray) : Option CheckedFuncType :=
  (Wire.parse? bytes).bind fromDasl?

/-! ### Standard SysV AMD64 leaf type helpers -/

/-- Callee-saved GPRs in canonical `RegId.rank` order under System V AMD64. -/
def sysvCalleeSaved : List RegId := [.rbx, .rbp, .rsp, .r12, .r13, .r14, .r15]

/-- Caller-saved (volatile) GPRs in canonical `RegId.rank` order under System V AMD64. -/
def sysvCallerSaved : List RegId := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- Pure leaf returning `i32` in `eax` (`() -> i32`), e.g. `sqlite3_threadsafe` / `returnOne`. -/
def sysvVoidToI32Pure (anns : List Annotation := []) : FuncType where
  typeSig := ⟨[], [.i32]⟩
  abi := ⟨.sysv64, [], [.reg .rax 32], [.rax], [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .rsp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], false, .none, .returnSlotOnly⟩
  annotations := anns

/-- Read-only buffer leaf `(ptr in rdi) -> i32 in eax`, e.g. `sqlite3Get4byte`. -/
def sysvPtrToI32ReadOnly (anns : List Annotation := []) : FuncType where
  typeSig := ⟨[.ptr], [.i32]⟩
  abi := ⟨.sysv64, [.reg .rdi 64], [.reg .rax 32], [.rax], [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .rsp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], false, .readOnly, .returnSlotOnly⟩
  annotations := anns

/-- Pure leaf `(i64 in rdi) -> i32 in eax` clobbering flags, e.g. `validJulianDay`. -/
def sysvI64ToI32Pure (anns : List Annotation := []) : FuncType where
  typeSig := ⟨[.i64], [.i32]⟩
  abi := ⟨.sysv64, [.reg .rdi 64], [.reg .rax 32], [.rax], [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .rsp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], true, .none, .returnSlotOnly⟩
  annotations := anns

/-- General SysV caller/callee `(ptr in rdi) -> void` with read-write memory effect and frame. -/
def sysvPtrToVoidReadWrite (frameMax : UInt64 := 64) (anns : List Annotation := []) : FuncType where
  typeSig := ⟨[.ptr], []⟩
  abi := ⟨.sysv64, [.reg .rdi 64], [], sysvCallerSaved, sysvCalleeSaved, true, .readWrite, .frameBytes frameMax⟩
  annotations := anns

end Silmaril.Formats.Dasl.AsmFuncType
