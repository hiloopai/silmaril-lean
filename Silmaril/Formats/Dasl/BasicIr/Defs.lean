module

public import Silmaril.Formats.Dasl.AsmFuncType.Defs
public import Silmaril.Formats.Dasl.Wire.Profile.Defs

/-! # Extensible DASL basic IR envelope and tiny typed scalar dialects (`silmaril/ir/v1`)

Defines a common versioned IR envelope (`IrEnvelope Name`) over an abstract CAS
name type `Name`, whose dialect payload is an arbitrary canonical DASL tree
(`Shallow Name`). New IR dialects extend the ecosystem by registering a
namespaced dialect tag and payload `TotalCodec` without altering the envelope
format.

Critical extension tags (`criticalExts`) are mandatory: any strict decoder must
reject an envelope carrying an unrecognized critical extension. An explicit
opaque dialect (`silmaril/ir/opaque/v1`) is rejected under `.strict` decoding
and admitted only when the caller opts into `.allowOpaque`.

Two small concrete scalar dialects are included for real leaf and CFG slices:
- `silmaril/ir/scalar-expr/v1`: typed scalar expression trees (supporting
  critical extension `pure-no-mem/v1`).
- `silmaril/ir/scalar-cfg/v1`: typed SSA block-argument CFGs (supporting
  critical extension `acyclic/v1`).
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.BasicIr

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType

/-- Top-level envelope tag shared by all IR dialects. -/
def envelopeVersion : String := "silmaril/ir/v1"

/-- Common versioned IR envelope parameterized by an abstract CAS `Name`.
The signature is purely abstract (`TypeSig`), independent of machine calling
convention, register bindings, or CID format. -/
structure IrEnvelope (Name : Type) where
  dialect : String
  profileVersion : UInt64
  sig : TypeSig
  criticalExts : List String
  payload : Shallow Name
  annotations : List Annotation

def IrEnvelope.WF {Name : Type} (env : IrEnvelope Name) : Prop :=
  env.dialect ≠ "" ∧
  env.profileVersion ≠ 0 ∧
  (∀ e ∈ env.criticalExts, e ≠ "") ∧
  env.criticalExts.IsChain (· < ·) ∧
  AnnotationsWF env.annotations

instance {Name : Type} (env : IrEnvelope Name) : Decidable env.WF :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

namespace Shape

def envelope {Name : Type} : Encode.TotalCodec (IrEnvelope Name) (Shallow Name) where
  encode env := Encode.list.encode
    [.string envelopeVersion,
      Encode.list.encode
        [.string env.dialect,
          .i64 env.profileVersion,
          AsmFuncType.Shape.typeSig.encode env.sig,
          (Encode.listOf Encode.text).encode env.criticalExts,
          env.payload,
          (Encode.listOf AsmFuncType.Shape.annotation).encode env.annotations]]
  decode? tree := do
    let [.string tag, body] ← Encode.list.decode? tree | none
    if tag ≠ envelopeVersion then none else
      match ← Encode.list.decode? body with
      | [.string dialect, .i64 ver, sigTree, extsTree, payload, annsTree] =>
        return ⟨dialect, ver,
          ← AsmFuncType.Shape.typeSig.decode? sigTree,
          ← (Encode.listOf Encode.text).decode? extsTree,
          payload,
          ← (Encode.listOf AsmFuncType.Shape.annotation).decode? annsTree⟩
      | _ => none
  recovers env := by
    cases env
    simp [Encode.TotalCodec.recovers]

end Shape

def IrEnvelope.wireEncode? {Name : Type} (profile : Wire.Profile Name) (env : IrEnvelope Name) :
    Option ByteArray :=
  profile.render? (Shape.envelope.encode env)

def IrEnvelope.wireDecode? {Name : Type} (profile : Wire.Profile Name) (bytes : ByteArray) :
    Option (IrEnvelope Name) :=
  profile.decode? Shape.envelope bytes

/-! ### Generic dialect extensibility interface -/

inductive DialectError where
  | envelopeMalformed
  | unknownDialect (actual : String)
  | wrongDialect (expected actual : String)
  | wrongProfileVersion (expected actual : UInt64)
  | unsupportedCriticalExt (ext : String)
  | opaqueRejected
  | payloadDecodeFailed
  | payloadInvalid
  deriving DecidableEq, Repr

/-- A dialect plugs into `IrEnvelope Name` without changing the envelope schema. -/
structure DialectSpec (Name Body : Type) where
  tag : String
  profileVersion : UInt64
  supportedCritical : List String
  codec : Encode.TotalCodec Body (Shallow Name)
  WF : TypeSig → List String → Body → Prop
  decWF : ∀ sig exts body, Decidable (WF sig exts body)

instance {Name Body : Type} (d : DialectSpec Name Body) (sig : TypeSig) (exts : List String)
    (body : Body) : Decidable (d.WF sig exts body) := d.decWF sig exts body

def DialectSpec.encodeEnvelope {Name Body : Type} (d : DialectSpec Name Body) (sig : TypeSig)
    (criticalExts : List String) (body : Body) (annotations : List Annotation := []) :
    IrEnvelope Name :=
  ⟨d.tag, d.profileVersion, sig, criticalExts, d.codec.encode body, annotations⟩

def firstUnsupportedExt (supported : List String) : List String → Option String
  | [] => none
  | ext :: rest => if ext ∈ supported then firstUnsupportedExt supported rest else some ext

/-- Strict dialect decoding: verifies envelope well-formedness, exact dialect
tag and profile version, rejects any unsupported critical extension, decodes
the dialect payload, and checks dialect well-formedness against `env.sig`. -/
def DialectSpec.decodeEnvelope {Name Body : Type} (d : DialectSpec Name Body)
    (env : IrEnvelope Name) : Except DialectError Body :=
  if !decide env.WF then .error .envelopeMalformed
  else if env.dialect ≠ d.tag then .error (.wrongDialect d.tag env.dialect)
  else if env.profileVersion ≠ d.profileVersion then
    .error (.wrongProfileVersion d.profileVersion env.profileVersion)
  else match firstUnsupportedExt d.supportedCritical env.criticalExts with
    | some ext => .error (.unsupportedCriticalExt ext)
    | none =>
      match d.codec.decode? env.payload with
      | none => .error .payloadDecodeFailed
      | some body =>
        if d.WF env.sig env.criticalExts body then .ok body
        else .error .payloadInvalid

/-! ### Dialect 1: Tiny typed scalar expression IR (`silmaril/ir/scalar-expr/v1`) -/

inductive IntWidth where
  | w32 | w64
  deriving DecidableEq, Repr

def IntWidth.valType : IntWidth → ValueType
  | .w32 => .i32
  | .w64 => .i64

def IntWidth.bits : IntWidth → Nat
  | .w32 => 32
  | .w64 => 64

def intWidthCodec {Ref Name : Type} : Encode.TotalCodec IntWidth (Tree Ref Name) where
  encode
    | .w32 => .string "w32"
    | .w64 => .string "w64"
  decode?
    | .string "w32" => some .w32
    | .string "w64" => some .w64
    | _ => none
  recovers w := by cases w <;> rfl

/-- Small typed scalar expression IR covering straight-line integer leaves and
single-word little-endian buffer loads. -/
inductive ScalarExpr where
  | param (index : UInt64)
  | constI32 (val : UInt32)
  | constI64 (val : UInt64)
  | constBool (val : Bool)
  | add (w : IntWidth) (lhs rhs : ScalarExpr)
  | sub (w : IntWidth) (lhs rhs : ScalarExpr)
  | and (w : IntWidth) (lhs rhs : ScalarExpr)
  | or (w : IntWidth) (lhs rhs : ScalarExpr)
  | shl (w : IntWidth) (lhs : ScalarExpr) (shift : UInt64)
  | bswap32 (arg : ScalarExpr)
  | loadLE32 (ptr : ScalarExpr)
  | slt (w : IntWidth) (lhs rhs : ScalarExpr)
  | ule (w : IntWidth) (lhs rhs : ScalarExpr)
  | select (cond tBranch fBranch : ScalarExpr)
  deriving DecidableEq, Repr

def ScalarExpr.typeOf? (params : List ValueType) : ScalarExpr → Option ValueType
  | .param idx => params[idx.toNat]?
  | .constI32 _ => some .i32
  | .constI64 _ => some .i64
  | .constBool _ => some .bool
  | .add w a b | .sub w a b | .and w a b | .or w a b =>
    if typeOf? params a = some w.valType ∧ typeOf? params b = some w.valType then some w.valType
    else none
  | .shl w a s =>
    if s.toNat < w.bits ∧ typeOf? params a = some w.valType then some w.valType else none
  | .bswap32 a => if typeOf? params a = some .i32 then some .i32 else none
  | .loadLE32 p => if typeOf? params p = some .ptr then some .i32 else none
  | .slt w a b | .ule w a b =>
    if typeOf? params a = some w.valType ∧ typeOf? params b = some w.valType then some .bool
    else none
  | .select c t f =>
    match typeOf? params c, typeOf? params t, typeOf? params f with
    | some .bool, some ty1, some ty2 => if ty1 = ty2 then some ty1 else none
    | _, _, _ => none

def ScalarExpr.isPure : ScalarExpr → Bool
  | .param _ | .constI32 _ | .constI64 _ | .constBool _ => true
  | .add _ a b | .sub _ a b | .and _ a b | .or _ a b | .slt _ a b | .ule _ a b =>
    a.isPure && b.isPure
  | .shl _ a _ | .bswap32 a => a.isPure
  | .loadLE32 _ => false
  | .select c t f => c.isPure && t.isPure && f.isPure

def pureNoMemExt : String := "pure-no-mem/v1"

def ScalarExpr.WF (sig : TypeSig) (exts : List String) (e : ScalarExpr) : Prop :=
  sig.returns.length = 1 ∧
  ScalarExpr.typeOf? sig.params e = sig.returns.head? ∧
  (pureNoMemExt ∈ exts → e.isPure = true)

instance (sig : TypeSig) (exts : List String) (e : ScalarExpr) :
    Decidable (ScalarExpr.WF sig exts e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def ScalarExpr.encode {Ref Name : Type} : ScalarExpr → Tree Ref Name
  | .param idx => Encode.list.encode [.string "param", .i64 idx]
  | .constI32 val => Encode.list.encode [.string "const-i32", .i64 val.toUInt64]
  | .constI64 val => Encode.list.encode [.string "const-i64", .i64 val]
  | .constBool val => Encode.list.encode [.string "const-bool", .bool val]
  | .add w a b => Encode.list.encode [.string "add", intWidthCodec.encode w, a.encode, b.encode]
  | .sub w a b => Encode.list.encode [.string "sub", intWidthCodec.encode w, a.encode, b.encode]
  | .and w a b => Encode.list.encode [.string "and", intWidthCodec.encode w, a.encode, b.encode]
  | .or w a b => Encode.list.encode [.string "or", intWidthCodec.encode w, a.encode, b.encode]
  | .shl w a s => Encode.list.encode [.string "shl", intWidthCodec.encode w, a.encode, .i64 s]
  | .bswap32 a => Encode.list.encode [.string "bswap32", a.encode]
  | .loadLE32 p => Encode.list.encode [.string "load-le32", p.encode]
  | .slt w a b => Encode.list.encode [.string "slt", intWidthCodec.encode w, a.encode, b.encode]
  | .ule w a b => Encode.list.encode [.string "ule", intWidthCodec.encode w, a.encode, b.encode]
  | .select c t f => Encode.list.encode [.string "select", c.encode, t.encode, f.encode]

def ScalarExpr.decode? {Ref Name : Type} : Tree Ref Name → Option ScalarExpr
  | .list 2 vals =>
    match vals 0 with
    | .string "param" =>
      match vals 1 with | .i64 idx => some (.param idx) | _ => none
    | .string "const-i32" =>
      match vals 1 with
      | .i64 val => if val.toNat < 2 ^ 32 then some (.constI32 val.toUInt32) else none
      | _ => none
    | .string "const-i64" =>
      match vals 1 with | .i64 val => some (.constI64 val) | _ => none
    | .string "const-bool" =>
      match vals 1 with | .bool val => some (.constBool val) | _ => none
    | .string "bswap32" => (decode? (vals 1)).map .bswap32
    | .string "load-le32" => (decode? (vals 1)).map .loadLE32
    | _ => none
  | .list 4 vals =>
    match vals 0 with
    | .string "add" => do
      return .add (← intWidthCodec.decode? (vals 1)) (← decode? (vals 2)) (← decode? (vals 3))
    | .string "sub" => do
      return .sub (← intWidthCodec.decode? (vals 1)) (← decode? (vals 2)) (← decode? (vals 3))
    | .string "and" => do
      return .and (← intWidthCodec.decode? (vals 1)) (← decode? (vals 2)) (← decode? (vals 3))
    | .string "or" => do
      return .or (← intWidthCodec.decode? (vals 1)) (← decode? (vals 2)) (← decode? (vals 3))
    | .string "shl" => do
      let w ← intWidthCodec.decode? (vals 1)
      let a ← decode? (vals 2)
      match vals 3 with
      | .i64 s => some (.shl w a s)
      | _ => none
    | .string "slt" => do
      return .slt (← intWidthCodec.decode? (vals 1)) (← decode? (vals 2)) (← decode? (vals 3))
    | .string "ule" => do
      return .ule (← intWidthCodec.decode? (vals 1)) (← decode? (vals 2)) (← decode? (vals 3))
    | .string "select" => do
      return .select (← decode? (vals 1)) (← decode? (vals 2)) (← decode? (vals 3))
    | _ => none
  | _ => none

theorem ScalarExpr.decode_encode {Ref Name : Type} (e : ScalarExpr) :
    ScalarExpr.decode? (ScalarExpr.encode (Ref := Ref) (Name := Name) e) = some e := by
  induction e with
  | param idx => rfl
  | constI32 val =>
    simp [encode, decode?, Encode.list]
    exact val.toBitVec.isLt
  | constI64 val => rfl
  | constBool val => rfl
  | add w a b iha ihb => simp [encode, decode?, Encode.list, intWidthCodec.recovers, iha, ihb]
  | sub w a b iha ihb => simp [encode, decode?, Encode.list, intWidthCodec.recovers, iha, ihb]
  | and w a b iha ihb => simp [encode, decode?, Encode.list, intWidthCodec.recovers, iha, ihb]
  | or w a b iha ihb => simp [encode, decode?, Encode.list, intWidthCodec.recovers, iha, ihb]
  | shl w a s iha => simp [encode, decode?, Encode.list, intWidthCodec.recovers, iha]
  | bswap32 a iha => simp [encode, decode?, Encode.list, iha]
  | loadLE32 p ihp => simp [encode, decode?, Encode.list, ihp]
  | slt w a b iha ihb => simp [encode, decode?, Encode.list, intWidthCodec.recovers, iha, ihb]
  | ule w a b iha ihb => simp [encode, decode?, Encode.list, intWidthCodec.recovers, iha, ihb]
  | select c t f ihc iht ihf => simp [encode, decode?, Encode.list, ihc, iht, ihf]

def ScalarExpr.codec {Ref Name : Type} : Encode.TotalCodec ScalarExpr (Tree Ref Name) :=
  ⟨ScalarExpr.encode, ScalarExpr.decode?, ScalarExpr.decode_encode⟩

def scalarExprDialectTag : String := "silmaril/ir/scalar-expr/v1"

def scalarExprDialect {Name : Type} : DialectSpec Name ScalarExpr where
  tag := scalarExprDialectTag
  profileVersion := 1
  supportedCritical := [pureNoMemExt]
  codec := ScalarExpr.codec
  WF := ScalarExpr.WF
  decWF := inferInstance

/-! ### Dialect 2: Tiny typed scalar SSA/CFG dialect (`silmaril/ir/scalar-cfg/v1`) -/

abbrev ValueId := UInt64
abbrev BlockId := UInt64

structure BlockParam where
  id : ValueId
  ty : ValueType
  deriving DecidableEq, Repr

inductive BlockOp where
  | constI32 (val : UInt32)
  | constI64 (val : UInt64)
  | constBool (val : Bool)
  | add (w : IntWidth) (lhs rhs : ValueId)
  | and (w : IntWidth) (lhs rhs : ValueId)
  | bswap32 (src : ValueId)
  | loadLE32 (ptr : ValueId)
  | slt (w : IntWidth) (lhs rhs : ValueId)
  | ule (w : IntWidth) (lhs rhs : ValueId)
  deriving DecidableEq, Repr

structure Instr where
  dst : ValueId
  ty : ValueType
  op : BlockOp
  deriving DecidableEq, Repr

inductive Terminator where
  | ret (val : Option ValueId)
  | br (target : BlockId) (args : List ValueId)
  | condBr (cond : ValueId) (tTarget : BlockId) (tArgs : List ValueId)
      (fTarget : BlockId) (fArgs : List ValueId)
  deriving DecidableEq, Repr

structure BasicBlock where
  id : BlockId
  params : List BlockParam
  instrs : List Instr
  term : Terminator
  deriving DecidableEq, Repr

structure ScalarCfg where
  blocks : List BasicBlock
  deriving DecidableEq, Repr

def lookupTy (env : List (ValueId × ValueType)) (v : ValueId) : Option ValueType :=
  (env.find? (·.1 == v)).map Prod.snd

def BlockOp.typeOf? (env : List (ValueId × ValueType)) : BlockOp → Option ValueType
  | .constI32 _ => some .i32
  | .constI64 _ => some .i64
  | .constBool _ => some .bool
  | .add w a b | .and w a b =>
    if lookupTy env a = some w.valType ∧ lookupTy env b = some w.valType then some w.valType else none
  | .bswap32 a => if lookupTy env a = some .i32 then some .i32 else none
  | .loadLE32 p => if lookupTy env p = some .ptr then some .i32 else none
  | .slt w a b | .ule w a b =>
    if lookupTy env a = some w.valType ∧ lookupTy env b = some w.valType then some .bool else none

def checkInstrs (env : List (ValueId × ValueType)) : List Instr → Option (List (ValueId × ValueType))
  | [] => some env
  | ins :: rest =>
    if ins.op.typeOf? env = some ins.ty then
      checkInstrs ((ins.dst, ins.ty) :: env) rest
    else none

def findBlock (blocks : List BasicBlock) (id : BlockId) : Option BasicBlock :=
  blocks.find? (·.id == id)

def argsMatchParams (env : List (ValueId × ValueType)) (args : List ValueId)
    (params : List BlockParam) : Bool :=
  decide (args.length = params.length) &&
    (List.zipWith (fun arg param => lookupTy env arg == some param.ty) args params).all id

def checkTerm (blocks : List BasicBlock) (returns : List ValueType)
    (env : List (ValueId × ValueType)) : Terminator → Bool
  | .ret none => returns.isEmpty
  | .ret (some v) =>
    match returns with
    | [ty] => lookupTy env v == some ty
    | _ => false
  | .br tgt args =>
    match findBlock blocks tgt with
    | some b => argsMatchParams env args b.params
    | none => false
  | .condBr cond tTgt tArgs fTgt fArgs =>
    (lookupTy env cond == some .bool) &&
    match findBlock blocks tTgt, findBlock blocks fTgt with
    | some tb, some fb =>
      argsMatchParams env tArgs tb.params && argsMatchParams env fArgs fb.params
    | _, _ => false

def Terminator.targets : Terminator → List BlockId
  | .ret _ => []
  | .br tgt _ => [tgt]
  | .condBr _ tTgt _ fTgt _ => [tTgt, fTgt]

def BasicBlock.definedIds (b : BasicBlock) : List ValueId :=
  b.params.map BlockParam.id ++ b.instrs.map Instr.dst

def BasicBlock.check (blocks : List BasicBlock) (returns : List ValueType) (b : BasicBlock) : Bool :=
  let env0 := b.params.map fun p => (p.id, p.ty)
  match checkInstrs env0 b.instrs with
  | some envFinal => checkTerm blocks returns envFinal b.term
  | none => false

def acyclicExt : String := "acyclic/v1"

/-- Well-formedness of a typed SSA block-argument CFG:
1. Entry block is first with `id = 0` and parameter types equal to `sig.params`.
2. Block IDs are strictly increasing.
3. All SSA `ValueId` definitions across all blocks are globally unique.
4. Every block's instructions and terminator are locally well-typed with valid
   branch target arities/types and return types matching `sig.returns`.
5. When critical extension `"acyclic/v1"` is declared, every branch target has
   a strictly greater block ID than its source block (topologically acyclic). -/
def ScalarCfg.WF (sig : TypeSig) (exts : List String) (cfg : ScalarCfg) : Prop :=
  (match cfg.blocks with
   | entry :: _ => entry.id = 0 ∧ entry.params.map BlockParam.ty = sig.params
   | [] => False) ∧
  (cfg.blocks.map BasicBlock.id).IsChain (· < ·) ∧
  (cfg.blocks.flatMap BasicBlock.definedIds).Nodup ∧
  (∀ b ∈ cfg.blocks, b.check cfg.blocks sig.returns = true) ∧
  (acyclicExt ∈ exts → ∀ b ∈ cfg.blocks, ∀ tgt ∈ b.term.targets, b.id < tgt)

instance (sig : TypeSig) (exts : List String) (cfg : ScalarCfg) :
    Decidable (ScalarCfg.WF sig exts cfg) :=
  match cfg with
  | ⟨[]⟩ => isFalse fun h => h.1
  | ⟨entry :: rest⟩ =>
    letI : ∀ b : BasicBlock, Decidable (∀ tgt ∈ b.term.targets, b.id < tgt) :=
      fun b => List.decidableBAll (fun tgt => b.id < tgt) b.term.targets
    inferInstanceAs (Decidable
      ((entry.id = 0 ∧ entry.params.map BlockParam.ty = sig.params) ∧
       ((entry :: rest).map BasicBlock.id).IsChain (· < ·) ∧
       ((entry :: rest).flatMap BasicBlock.definedIds).Nodup ∧
       (∀ b ∈ entry :: rest, b.check (entry :: rest) sig.returns = true) ∧
       (acyclicExt ∈ exts → ∀ b ∈ entry :: rest, ∀ tgt ∈ b.term.targets, b.id < tgt)))

namespace CfgShape

variable {Ref Name : Type}

def blockParam : Encode.TotalCodec BlockParam (Tree Ref Name) where
  encode p := Encode.list.encode [.i64 p.id, AsmFuncType.Shape.valueType.encode p.ty]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.i64 id, ty] => return ⟨id, ← AsmFuncType.Shape.valueType.decode? ty⟩
    | _ => none
  recovers p := by cases p; simp [Encode.TotalCodec.recovers]

def blockOp : Encode.TotalCodec BlockOp (Tree Ref Name) where
  encode
    | .constI32 v => Encode.list.encode [.string "const-i32", .i64 v.toUInt64]
    | .constI64 v => Encode.list.encode [.string "const-i64", .i64 v]
    | .constBool v => Encode.list.encode [.string "const-bool", .bool v]
    | .add w a b => Encode.list.encode [.string "add", intWidthCodec.encode w, .i64 a, .i64 b]
    | .and w a b => Encode.list.encode [.string "and", intWidthCodec.encode w, .i64 a, .i64 b]
    | .bswap32 a => Encode.list.encode [.string "bswap32", .i64 a]
    | .loadLE32 p => Encode.list.encode [.string "load-le32", .i64 p]
    | .slt w a b => Encode.list.encode [.string "slt", intWidthCodec.encode w, .i64 a, .i64 b]
    | .ule w a b => Encode.list.encode [.string "ule", intWidthCodec.encode w, .i64 a, .i64 b]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string "const-i32", .i64 v] =>
      if v.toNat < 2 ^ 32 then some (.constI32 v.toUInt32) else none
    | [.string "const-i64", .i64 v] => some (.constI64 v)
    | [.string "const-bool", .bool v] => some (.constBool v)
    | [.string "add", w, .i64 a, .i64 b] => return .add (← intWidthCodec.decode? w) a b
    | [.string "and", w, .i64 a, .i64 b] => return .and (← intWidthCodec.decode? w) a b
    | [.string "bswap32", .i64 a] => some (.bswap32 a)
    | [.string "load-le32", .i64 p] => some (.loadLE32 p)
    | [.string "slt", w, .i64 a, .i64 b] => return .slt (← intWidthCodec.decode? w) a b
    | [.string "ule", w, .i64 a, .i64 b] => return .ule (← intWidthCodec.decode? w) a b
    | _ => none
  recovers op := by
    cases op with
    | constI32 v =>
      simp [Encode.TotalCodec.recovers]
      exact v.toBitVec.isLt
    | _ => simp [Encode.TotalCodec.recovers]

def instr : Encode.TotalCodec Instr (Tree Ref Name) where
  encode i := Encode.list.encode
    [.i64 i.dst, AsmFuncType.Shape.valueType.encode i.ty, blockOp.encode i.op]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.i64 dst, ty, op] =>
      return ⟨dst, ← AsmFuncType.Shape.valueType.decode? ty, ← blockOp.decode? op⟩
    | _ => none
  recovers i := by cases i; simp [Encode.TotalCodec.recovers]

def optValueId : Encode.TotalCodec (Option ValueId) (Tree Ref Name) where
  encode
    | none => .null
    | some v => .i64 v
  decode?
    | .null => some none
    | .i64 v => some (some v)
    | _ => none
  recovers o := by cases o <;> rfl

def terminator : Encode.TotalCodec Terminator (Tree Ref Name) where
  encode
    | .ret v => Encode.list.encode [.string "ret", optValueId.encode v]
    | .br tgt args =>
      Encode.list.encode [.string "br", .i64 tgt, (Encode.listOf Encode.bits).encode args]
    | .condBr c tTgt tArgs fTgt fArgs =>
      Encode.list.encode
        [.string "cond-br", .i64 c,
          .i64 tTgt, (Encode.listOf Encode.bits).encode tArgs,
          .i64 fTgt, (Encode.listOf Encode.bits).encode fArgs]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string "ret", v] => return .ret (← optValueId.decode? v)
    | [.string "br", .i64 tgt, args] =>
      return .br tgt (← (Encode.listOf Encode.bits).decode? args)
    | [.string "cond-br", .i64 c, .i64 tTgt, tArgs, .i64 fTgt, fArgs] =>
      return .condBr c tTgt (← (Encode.listOf Encode.bits).decode? tArgs)
        fTgt (← (Encode.listOf Encode.bits).decode? fArgs)
    | _ => none
  recovers t := by cases t <;> simp [Encode.TotalCodec.recovers]

def basicBlock : Encode.TotalCodec BasicBlock (Tree Ref Name) where
  encode b := Encode.list.encode
    [.i64 b.id, (Encode.listOf blockParam).encode b.params,
      (Encode.listOf instr).encode b.instrs, terminator.encode b.term]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.i64 id, ps, ins, term] =>
      return ⟨id, ← (Encode.listOf blockParam).decode? ps,
        ← (Encode.listOf instr).decode? ins, ← terminator.decode? term⟩
    | _ => none
  recovers b := by cases b; simp [Encode.TotalCodec.recovers]

def scalarCfg : Encode.TotalCodec ScalarCfg (Tree Ref Name) where
  encode cfg := (Encode.listOf basicBlock).encode cfg.blocks
  decode? tree := ((Encode.listOf basicBlock).decode? tree).map ScalarCfg.mk
  recovers cfg := by cases cfg; simp [Encode.TotalCodec.recovers]

end CfgShape

def scalarCfgDialectTag : String := "silmaril/ir/scalar-cfg/v1"

def scalarCfgDialect {Name : Type} : DialectSpec Name ScalarCfg where
  tag := scalarCfgDialectTag
  profileVersion := 1
  supportedCritical := [acyclicExt]
  codec := CfgShape.scalarCfg
  WF := ScalarCfg.WF
  decWF := inferInstance

/-! ### Pure scalar value evaluator for memory-free `ScalarCfg` -/

inductive ScalarVal where
  | v32 (bits : BitVec 32)
  | v64 (bits : BitVec 64)
  | vBool (b : Bool)
  deriving DecidableEq, Repr

def lookupVal (env : List (ValueId × ScalarVal)) (id : ValueId) : Option ScalarVal :=
  (env.find? (·.1 == id)).map Prod.snd

def BlockOp.evalPure (env : List (ValueId × ScalarVal)) : BlockOp → Option ScalarVal
  | .constI32 v => some (.v32 v.toBitVec)
  | .constI64 v => some (.v64 v.toBitVec)
  | .constBool v => some (.vBool v)
  | .add .w32 a b => do
    let .v32 x ← lookupVal env a | none
    let .v32 y ← lookupVal env b | none
    some (.v32 (x + y))
  | .add .w64 a b => do
    let .v64 x ← lookupVal env a | none
    let .v64 y ← lookupVal env b | none
    some (.v64 (x + y))
  | .and .w32 a b => do
    let .v32 x ← lookupVal env a | none
    let .v32 y ← lookupVal env b | none
    some (.v32 (x &&& y))
  | .and .w64 a b => do
    let .v64 x ← lookupVal env a | none
    let .v64 y ← lookupVal env b | none
    some (.v64 (x &&& y))
  | .slt .w32 a b => do
    let .v32 x ← lookupVal env a | none
    let .v32 y ← lookupVal env b | none
    some (.vBool (x.slt y))
  | .slt .w64 a b => do
    let .v64 x ← lookupVal env a | none
    let .v64 y ← lookupVal env b | none
    some (.vBool (x.slt y))
  | .ule .w32 a b => do
    let .v32 x ← lookupVal env a | none
    let .v32 y ← lookupVal env b | none
    some (.vBool (x ≤ y))
  | .ule .w64 a b => do
    let .v64 x ← lookupVal env a | none
    let .v64 y ← lookupVal env b | none
    some (.vBool (x ≤ y))
  | .bswap32 _ | .loadLE32 _ => none

def evalInstrsPure (env : List (ValueId × ScalarVal)) :
    List Instr → Option (List (ValueId × ScalarVal))
  | [] => some env
  | ins :: rest => do
    let v ← ins.op.evalPure env
    evalInstrsPure ((ins.dst, v) :: env) rest

def bindBlockArgs (params : List BlockParam) (vals : List ScalarVal) :
    Option (List (ValueId × ScalarVal)) :=
  if params.length = vals.length then
    some (List.zipWith (fun p v => (p.id, v)) params vals)
  else none

def ScalarCfg.evalPureFrom (cfg : ScalarCfg) :
    Nat → BlockId → List ScalarVal → Option (Option ScalarVal)
  | 0, _, _ => none
  | fuel + 1, bid, args => do
    let b ← findBlock cfg.blocks bid
    let env0 ← bindBlockArgs b.params args
    let env ← evalInstrsPure env0 b.instrs
    match b.term with
    | .ret none => some none
    | .ret (some v) => (lookupVal env v).map some
    | .br tgt tArgs => do
      let vals ← tArgs.mapM (lookupVal env)
      cfg.evalPureFrom fuel tgt vals
    | .condBr c tTgt tArgs fTgt fArgs => do
      let .vBool cond ← lookupVal env c | none
      if cond then
        let vals ← tArgs.mapM (lookupVal env)
        cfg.evalPureFrom fuel tTgt vals
      else
        let vals ← fArgs.mapM (lookupVal env)
        cfg.evalPureFrom fuel fTgt vals

def ScalarCfg.evalPure (cfg : ScalarCfg) (fuel : Nat) (args : List ScalarVal) :
    Option (Option ScalarVal) :=
  cfg.evalPureFrom fuel 0 args

/-! ### Explicit opaque/unsupported IR policy (`silmaril/ir/opaque/v1`) -/

def opaqueDialectTag : String := "silmaril/ir/opaque/v1"

structure OpaqueBody where
  reason : String
  sourceDialect : String
  deriving DecidableEq, Repr

def OpaqueBody.codec {Ref Name : Type} : Encode.TotalCodec OpaqueBody (Tree Ref Name) where
  encode o := Encode.list.encode [.string o.reason, .string o.sourceDialect]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string reason, .string src] => some ⟨reason, src⟩
    | _ => none
  recovers _ := rfl

def OpaqueBody.WF (_sig : TypeSig) (_exts : List String) (o : OpaqueBody) : Prop :=
  o.reason ≠ ""

instance (sig : TypeSig) (exts : List String) (o : OpaqueBody) :
    Decidable (OpaqueBody.WF sig exts o) :=
  inferInstanceAs (Decidable (_ ≠ _))

def opaqueDialect {Name : Type} : DialectSpec Name OpaqueBody where
  tag := opaqueDialectTag
  profileVersion := 1
  supportedCritical := []
  codec := OpaqueBody.codec
  WF := OpaqueBody.WF
  decWF := inferInstance

inductive DecodePolicy where
  | strict
  | allowOpaque
  deriving DecidableEq, Repr

inductive DecodedIr where
  | scalarExpr (e : ScalarExpr)
  | scalarCfg (c : ScalarCfg)
  | opaque (o : OpaqueBody)
  deriving DecidableEq, Repr

/-- Dispatch an `IrEnvelope Name` to the registered built-in dialects.
Unknown dialects and unknown critical extensions are always rejected.
Opaque payloads are rejected under `.strict` and admitted only under `.allowOpaque`. -/
def decodeIr {Name : Type} (policy : DecodePolicy) (env : IrEnvelope Name) :
    Except DialectError DecodedIr :=
  if !decide env.WF then .error .envelopeMalformed
  else if env.dialect = scalarExprDialectTag then
    (scalarExprDialect.decodeEnvelope env).map .scalarExpr
  else if env.dialect = scalarCfgDialectTag then
    (scalarCfgDialect.decodeEnvelope env).map .scalarCfg
  else if env.dialect = opaqueDialectTag then
    match policy with
    | .strict => .error .opaqueRejected
    | .allowOpaque => (opaqueDialect.decodeEnvelope env).map .opaque
  else
    .error (.unknownDialect env.dialect)

end Silmaril.Formats.Dasl.BasicIr
