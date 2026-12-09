module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs

@[expose] public section

/-! # One function returning a memory size or the result of growing a memory

Each grow consumes the preceding result. The memory indices can differ. Only the
referenced memories must agree on address width. There are no imports or exports. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow

open Silmaril.Wasm.Wax.Full

inductive Chain where
  | size (x : Wasm.MemIdx)
  | grow (x : Wasm.MemIdx) (delta : Chain)

def Chain.code : Chain → Wasm.Expr
  | .size x => [.memorySize x]
  | .grow x d => d.code ++ [.memoryGrow x]

/-- The lookup checks both existence and address width at the actual index. -/
def Chain.Typed (ms : List Wasm.MemoryType) (a : Wasm.AddrType) : Chain → Prop
  | .size x => ms[x.toNat]?.map (·.address) = some a
  | .grow x d => ms[x.toNat]?.map (·.address) = some a ∧ d.Typed ms a

def core (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) : Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[], [.num (.int a.intType)]⟩⟩]⟩]
    memories := ms
    funcs := [⟨⟨⟨0, by decide⟩⟩, [], e.code⟩] }

def Chain.wax : Chain → Instr Loc
  | .size x => Convert.method "size" (Convert.mk (.get (Convert.ident (Convert.memName x.toNat)))) []
  | .grow x d => Convert.method "grow" (Convert.mk (.get (Convert.ident (Convert.memName x.toNat)))) [d.wax]

def Chain.text : Chain → String
  | .size x => Convert.memName x.toNat ++ ".size()"
  | .grow x d => Convert.memName x.toNat ++ ".grow(" ++ d.text ++ ")"

def signature (a : Wasm.AddrType) : FuncType :=
  ⟨[], [Convert.numType (.int a.intType)]⟩

def typeDecl (a : Wasm.AddrType) : Located (ModuleField Loc) :=
  Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
    ⟨.func (signature a), none, true, none, none⟩)])

def fnDecl (a : Wasm.AddrType) (e : Chain) : Located (ModuleField Loc) :=
  Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0))) (some (signature a))
    (none, [e.wax]) [])

def ast (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) : Module Loc :=
  [typeDecl a] ++ (ms.zipIdx.map fun (mt, i) => Convert.memField {} i mt) ++ [fnDecl a e]

def source (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) : String :=
  let t := MemPlain.atName (MemPlain.waxAddr a)
  let lines := ms.zipIdx.map fun (mt, i) =>
    MemPlain.memText (Convert.memName i) (MemPlain.waxAddr mt.address)
      (UInt64.ofNat mt.limits.min.val) (mt.limits.max.map fun h => UInt64.ofNat h.val)
  String.join (["type t_0 = fn() -> " ++ t ++ ";\n"] ++ lines ++
    ["fn f_0: t_0() -> " ++ t ++ " {\n    " ++ e.text ++ ";\n}\n"])

/-- Memory names and widths in declaration order, as read by the memory elaborator. -/
def bindings (ms : List Wasm.MemoryType) : List (String × AddrType) :=
  ms.zipIdx.map fun (mt, i) => (Convert.memName i, MemPlain.waxAddr mt.address)

def space (ms : List Wasm.MemoryType) : Resolve.Space :=
  ((bindings ms).map fun b => some b.1).toArray

def symbolic : Chain → List Target.TInstr
  | .size x => [.memorySize (.id (Convert.memName x.toNat))]
  | .grow x d => symbolic d ++ [.memoryGrow (.id (Convert.memName x.toNat))]

def resolved : Chain → List Target.BInstr
  | .size x => [.memorySize x.toNat]
  | .grow x d => resolved d ++ [.memoryGrow x.toNat]

/-- The resolved body in a plain module with one type, one function and no locals. -/
def payload (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (body : List Target.BInstr) :
    Target.Module :=
  let result : Target.BValType := match a with | .i32 => .i32 | .i64 => .i64
  { types := [#[(none, { typ := .func { params := #[], results := #[result] },
                         supertype := none, final := true, descriptor := none, describes := none })]]
    functions := [0]
    memories := ms.map Bridge.toTargetMem
    code := [{ locals := [], body }] }

open Wasm.Binaryen.Exe

def Chain.bytes : Chain → List UInt8
  | .size x => 0x3f :: encIdx x
  | .grow x d => d.bytes ++ 0x40 :: encIdx x

/-- The code section has one entry, zero local groups and a terminating end opcode. -/
def codeBody (e : Chain) : List UInt8 :=
  let entry := 0 :: (e.bytes ++ [0x0b])
  1 :: (encU entry.length ++ entry)

def memoryBody (ms : List Wasm.MemoryType) : List UInt8 :=
  encU ms.length ++ ms.flatMap MemPlain.memBytes

def resultByte : Wasm.AddrType → UInt8
  | .i32 => 0x7f
  | .i64 => 0x7e

/-- The plain module, without custom sections. Typing guarantees at least one memory. -/
def fileBytes (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) : List UInt8 :=
  header ++ [1, 5, 1, 0x60, 0, 1, resultByte a, 3, 2, 1, 0] ++
    [5] ++ encU (memoryBody ms).length ++ memoryBody ms ++
    [10] ++ encU (codeBody e).length ++ codeBody e

/-- Bounds on the actual count and section payloads written as u32 LEB128s. -/
structure Fits (ms : List Wasm.MemoryType) (e : Chain) : Prop where
  count : ms.length < 2 ^ 32
  memories : (memoryBody ms).length < 2 ^ 32
  code : (codeBody e).length < 2 ^ 32

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow
